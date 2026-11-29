let char_list_of_string s =
    let n = String.length s in
    let rec loop i l =
        if i<n then loop (i+1) (s.[n-i-1]::l )
        else l
    in
    loop 0 []

type automate = {
  nb_etats : int;
  initial : int;
  terminaux : bool array;
  transitions : int array array
}
