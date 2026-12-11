
(*::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::*)
(* Nicolas Pécheux <info.cpge@cpge.info>                            *)
(* http://cpge.info                                                 *)
(*::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::*)

let char_list_of_string s =
    let n = String.length s in
    let rec loop i l =
        if i<n then loop (i+1) (s.[n-i-1]::l )
        else l
    in
    loop 0 []

let sigma_length = 128 (*Table ASCII*)

type automate_nd = {
  nb_etats : int;
  initial : bool array; (*<- On va avoir besoin d'automates non déterministes*)
  terminaux : bool array;
  transitions : int list array array
}

(* type automate_d = { *)
  (* nb_etats : int; *)
  (* initial : int; *) 
  (* terminaux : bool array; *)
  (* transitions : int list array array *)
(* } *)

type 'a regexp =
  |Epsilon
  |Any
  |Letter of 'a
  |Concat of 'a regexp * 'a regexp
  |Union of 'a regexp * 'a regexp
  |Star of 'a regexp;;


type 'a stack = {
  mutable count : int;
  mutable content : 'a list
}

let pop s = match s.content with
  |[] -> failwith "empty stack :P"
  |x::xs ->s.count <- s.count - 1; s.content <- xs; x;;

let push s e = s.count <- s.count + 1; s.content <- e::(s.content)
  

let regexp_of_raw raw =
  let n = String.length raw in
  let s = {count = 0; content = []} in
  (* push s Epsilon; *)
  for i = 0 to (n-1) do
    let c = raw.[i] in
    if c = '@' then
      let a = pop s in
      let b = pop s in
      push s (Concat (b,a)) else
    if c = '|' then
      let a = pop s in
      let b = pop s in
      push s (Union (b,a)) else
    if c = '*' then
      let a = pop s in
      push s (Star a) else
    if c = '.' then
      push s (Letter c) else
    push s (Letter c);
  done;
  if s.count <> 1 then failwith "somthing went wrong, presumably";
  pop s

let rec hashtbl_to_list t =
  let l = ref [] in
  let add_element x () =
    l := x :: !l
  in
  Hashtbl.iter add_element t;
  !l

let rec product_element_list x l =
  match l with
  | [] -> []
  | y :: ys -> (x,y) :: product_element_list x ys

let rec cartesian_product_list l1 l2 =
  match l1 with
  | [] -> []
  | x :: xs -> (product_element_list x l2) @ (cartesian_product_list xs l2)

let rec contain_epsilon e =
  match e with
  | Epsilon -> true
  | Any -> false (*ici Any ne contient que les lettre, il ne peut pas être rien*)
  | Letter _ -> false
  | Union (e1,e2) -> contain_epsilon e1 || contain_epsilon e2
  | Concat (e1,e2) -> contain_epsilon e1 && contain_epsilon e2
  | Star _ -> true

let char_to_indexes phi c =
  let res = ref [] in
  let n = Array.length phi in
  for i = 0 to n-1 do
    if phi.(i) = c then
      res := i :: !res
  done;
  !res

let char_to_indexes_table phi =
  let ihp = Hashtbl.create (Array.length phi) in
  Array.iteri
    (fun i c ->
      let prev = match Hashtbl.find_opt ihp c with
        |None -> []
        |Some indexes -> indexes
      in
      Hashtbl.replace ihp c (i :: prev)
    )
  phi;
  ihp

let char_indexes ihp c = match Hashtbl.find_opt ihp c with
  |None -> []
  |Some indexes -> indexes

let rec pref_letter e =
  let res = Hashtbl.create sigma_length in(*128 : nb de caractère ASCII*)
  let rec pref_letter_aux e = (*Creer l'ensemble *)
    match e with
    | Epsilon -> ()
    | Any -> 
      for i=0 to sigma_length - 1 do
        Hashtbl.replace res i ()
      done
    | Letter x -> Hashtbl.replace res x ()
    | Concat (e1,e2) -> 
      pref_letter_aux e1;
      if contain_epsilon e1 then pref_letter_aux e2
    | Union (e1,e2) -> 
      pref_letter_aux e1;
      pref_letter_aux e2
    | Star e1 -> pref_letter_aux e1
  in
  pref_letter_aux e;
  res

let rec suf_letter e =
  let res = Hashtbl.create sigma_length in(*128 : nb de caractère ASCII*)
  let rec suf_letter_aux e = (*Creer l'ensemble *)
    match e with
    | Epsilon -> ()
    | Any -> 
      for i=0 to sigma_length -1 do
        Hashtbl.replace res i ()
      done
    | Letter x -> Hashtbl.replace res x ()
    | Concat (e1,e2) -> 
      suf_letter_aux e2;
      if contain_epsilon e2 then suf_letter_aux e1
    | Union (e1,e2) -> 
      suf_letter_aux e1;
      suf_letter_aux e2
    | Star e1 -> suf_letter_aux e1
  in
  suf_letter_aux e;
  res

 let fact_local e = 
  let res = ref [] in
   let rec fact_local_aux e = 
      match e with 
      | Epsilon | Any | Letter _ -> ()
      | Union (e1,e2) -> 
        fact_local_aux e1; 
        fact_local_aux e2
      | Concat (e1,e2) -> 
        let f_e2 = hashtbl_to_list (pref_letter e2) in (*liste*)
        let s_e1 = hashtbl_to_list (suf_letter e1) in (*liste*)
        let l = cartesian_product_list s_e1 f_e2 in (*liste*)
        res := l @ !res;
        fact_local_aux e1; 
        fact_local_aux e2
      | Star e1 -> fact_local_aux (Concat(e1,e1))
    in
    fact_local_aux e;
    !res


let rec nb_letters e = match e with
  |Epsilon | Any-> 0
  |Letter _ -> 1
  |Concat (e1, e2) | Union (e1, e2)-> nb_letters e1 + nb_letters e2
  |Star e1 -> nb_letters e1


let linearise e =
(*Remplace chaque lettre par un int, avec des ints distincts et renvoie la nouvelle regexp et un tableau permettant de retrouver les lettres d'origine*)
  let k = ref 0 in
  let n = nb_letters e in
  (* let n = sigma_length + 1 in *)
  let phi = Array.make (n) ('.') in
  let rec linearise_k e = match e with
    |Epsilon -> Epsilon
    |Any -> Any
    |Letter a -> phi.(!k) <- a;incr k; Letter (!k - 1) 
    |Concat (e1, e2) -> Concat (linearise_k e1, linearise_k e2)
    |Union (e1, e2) -> Union (linearise_k e1, linearise_k e2)
    |Star e1 -> Star (linearise_k e1) in
  let e' = linearise_k e in
  phi, e', n

let translated_automaton a phi = 
  let translated_transitions = Array.make_matrix a.nb_etats a.nb_etats [] in
  for i = 0 to a.nb_etats - 1 do
    for j = 0 to a.nb_etats - 1 do
      translated_transitions.(i).(j) <- match a.transitions.(i).(j) with
        |[] -> []
        |[x] -> phi.(x)
        |_ -> failwith "idk what happened here"
    done;
  done;
  {nb_etats = a.nb_etats; initial = a.initial; terminaux = a.terminaux; transitions = translated_transitions}


let automate_local_standard e = 
  let phi, e_linearise, n = linearise e in
  (* let n = sigma_length in *)
  let p = pref_letter e_linearise in (*(int, unit) Hashtlb.t *)
  let s = suf_letter e_linearise in (*(int, unit) Hashtlb.t *)
  let f = fact_local e_linearise in  (*(int * int) list*)
  let epsilon = n in
  let nb_etats = n + 1 in
  let term = Array.make nb_etats false in
  Hashtbl.iter (fun x y -> term.(x) <- true) s;
  let transi = Array.make_matrix nb_etats nb_etats [] in
  (* transi.(epsilon).(epsilon) <- hashtbl_to_list p; *) (*Je crois que c'était faux*)

  (* let any_indexes = char_to_indexes phi '.' in *)
  (* let add_all_edges i = *)
    (* for j = 0 to nb_etats - 1 do *)
      (* transi.(i).(j) <- j::transi.(i).(j) *)
    (* done *)
  (* in *)
  
  (* List.iter add_all_edges any_indexes; *)
  
  Hashtbl.iter (fun x y -> transi.(epsilon).(x) <- [x]) p;
  let add_to_transi (a,b) =
    transi.(a).(b) <- b :: transi.(a).(b) in
  List.iter add_to_transi f;
  let init = Array.make nb_etats false in
  init.(epsilon) <- true;
  {nb_etats = nb_etats; initial = init; terminaux = term; transitions = transi}, phi

type state_id = S of int

type adj = (char, state_id list) Hashtbl.t

type nfa = {states : (state_id, adj) Hashtbl.t; init_s : state_id list; final_s : state_id list}

let delta a v c =
  a.(v).(c)


let rec has_any_transition (e : int list array) any_indexes = match any_indexes with
  |[] -> false
  |hd::tl -> e.(hd) <> [] || (has_any_transition e tl)
  

let exists_any_transition phi a set =
  let n = Array.length a.transitions in
  let any_indexes = char_to_indexes phi '.' in
  let rec _aux i =
    if i >= n then false else
      (set.(i) && (has_any_transition (a.transitions.(i)) any_indexes)) || _aux (i+1)
  in
  _aux 0

(*Problème connu : s'il y a plusieurs . dans la regexp, on va avoir des problèmes*)

let delta_hat phi (a : automate_nd) (set : bool array) (c : int) =
  let n = Array.length set in
  let result = Array.copy a.initial in (*On copie initial pour faire comme si on avait mis .* au début et à la fin de la regexp*)
  for i = 0 to n-1 do
    if set.(i) then begin
      for j = 0 to Array.length phi - 1 do
        if phi.(j) = '.' && a.transitions.(i).(j) <> []  then
          result.(j) <- true
      done;
        
      (* if exists_any_transition phi a set then begin *)
        (* print_int 0;List.iter (fun k -> List.iter (fun j -> result.(j) <- true) (delta a.transitions i k)) (char_to_indexes phi '.')end; *)
      List.iter (fun j -> result.(j) <- true) (delta a.transitions i c)
    end
  done;
  result

let has_terminal a set =
  let rec _has_terminal_with_i a set i = if i >= a.nb_etats then false else
    (set.(i) && a.terminaux.(i)) || _has_terminal_with_i a set (i+1)
  in
  _has_terminal_with_i a set 0

let merge_result_and_bool_array r b =
  let n = Array.length !r in
  let new_result = Array.copy !r in
  for i = 0 to n-1 do
    if b.(i) then
      new_result.(i) <- true
  done;
  r := new_result

let delta_hat_star phi ihp a set u =
  let result = ref set in
  let rec _delta_hat_star_aux l = match l with
    |[] -> ()
    |x::xs -> if has_terminal a !result then () else begin
      let index_list = char_indexes ihp x in
      let temp = !result in

      (* List.iter (fun i -> if phi.(List.hd transi.(i).(j)) = '.' then !result.(j) <- true; result := !result) index_list; *)
      if index_list = [] then begin
        result := Array.copy a.initial;
        for i = 0 to Array.length a.transitions-1 do
          if temp.(i) then begin
            for j = 0 to Array.length phi - 1 do
              if phi.(j) = '.' && a.transitions.(i).(j) <> []  then
                !result.(j) <- true
            done
          end
      done
      end
      else begin
      (* List.iter (fun k -> merge_result_and_bool_array result (delta_hat phi a temp k)) (char_to_indexes phi '.'); *)
      (* (_delta_hat_star_aux xs) *)
      result := Array.copy a.initial;
      
      List.iter (fun i -> merge_result_and_bool_array result (delta_hat phi a temp i)) index_list; (_delta_hat_star_aux xs)
      end;
      _delta_hat_star_aux xs
    end
  in
  _delta_hat_star_aux (char_list_of_string u);
  !result

(* let delta a s c = (*Fonctions copié/collées depuis le TP 15*) *)
  (* let adj_opt = Hashtbl.find_opt a.states s in *)
  (* match adj_opt with *)
    (* |None -> [] *)
    (* |Some s_adj -> *) 
      (* let s_adj_list_opt = Hashtbl.find_opt s_adj c in *)
      (* match s_adj_list_opt with *)
        (* |None -> [] *)
        (* |Some s_adj_list -> s_adj_list;; *)

(* let delta_hat a (s_set : (state_id , unit) Hashtbl.t)  (c : char) = *)
  (* let result = Hashtbl.create (Hashtbl.length a.states) in *)
  (* let f s () = List.iter (fun data -> Hashtbl.replace result data ()) (delta a s c) in *)
  (* Hashtbl.iter f s_set; *)
  (* result;; *)

(* let delta_hat_star a s_set u = *)
  (* let u_list = *) 

let glushkov_of_raw raw_string =
  automate_local_standard (regexp_of_raw raw_string)
  
(*
1) Elle transforme raw_string (qui est la première entrée à fournir lorsque l'on exécute le fichier ocaml, typiquement "a*b.b*")
en une regexp
2) Elle linéarise cette regexp comme dans le cours (il faudra sûrement générer un tableau phi qui à chaque symbole introduit associe sa lettre d'origine,
c'est-à-dire l'équivalent de l'application phi dans le cours)
3) Elle calcule P, S et F (je ne sais pas encore comment représenter ces ensembles)
4) Elle construit l'AFD local
5) Elle traduit l'automate obtenu grâce au tableau phi
6) Elle déterminise l'automate.
Bref, pour chaque étape, il faudra faire une ou plusieurs fonctions..
*)


let is_recognised phi ihp a u =
  has_terminal a (delta_hat_star phi ihp a (a.initial) u)
  

(* À modifier : ce que l'on fait pour chaque ligne. En l'état, on
   affiche toujours la ligne. *)
let process_line phi ihp (glushkov : automate_nd) (line : string) =
  (*Il faut juste rajouter une fonction qui vérifie si line est reconnu par l'automate regexp_glushkov*)
  if is_recognised phi ihp glushkov line then
    Printf.printf "%s\n%!" line

(* Lecture de l'entrée, ligne par ligne *)
let process phi ihp (glushkov : automate_nd) input =
  try
    while true do
      let line = Stdlib.input_line input in
      process_line phi ihp glushkov line
    done
  with End_of_file -> ()

let main () =
  (* Vérifie que l'expression régulière est bien présente en premier
     argument. Sinon, on affiche un message indiquant comment utiliser
     ce programme et on quitte avec un code d'erreur de `1`. *)
  let argc = Array.length Sys.argv in
  if argc < 2 || argc > 3 then begin
    Printf.printf "usage : %s regex [file]\n%!" Sys.argv.(0);
    exit 1
  end;
  (* S'il y a un deuxième argument c'est qu'il faut lire dans ce
     fichier, sinon, on utilise l'entrée standard. *)
  let input =
    if (argc = 3) then begin
      Stdlib.open_in Sys.argv.(2)
    end else
      Stdlib.stdin
  in
  Printf.printf
    "* Regexp you entered is '%s'\n* Reading from %s\n\n%!"
    Sys.argv.(1)
    (if argc = 3 then Sys.argv.(2) else "stdin");
  let glushkov, phi = (glushkov_of_raw (Sys.argv.(1))) in
  let ihp = char_to_indexes_table phi in
  process phi ihp glushkov input;
  if argc = 3 then Stdlib.close_in input





let () = main () (*Le main ne sert à rien pour l'instant, on est dans OCaml...*)

  
