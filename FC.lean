import P51.Final
import FormalConjectures.Arxiv.«2511.02892».HomogeneousColouring

/-! # The two statements, word for word as in the Formal Conjectures repository -/

namespace P51.FC

theorem five_one : type_of% @Arxiv.«2511.02892».homogeneous_colouring_four := P51.homogeneous_colouring_four

theorem five_two : type_of% @Arxiv.«2511.02892».homogeneous_colouring_bridgeless := P51.homogeneous_colouring_bridgeless

end P51.FC

#check @P51.FC.five_one
#check @P51.FC.five_two
#print axioms P51.FC.five_one
#print axioms P51.FC.five_two
