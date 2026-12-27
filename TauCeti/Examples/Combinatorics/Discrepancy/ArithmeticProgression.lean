/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.ArithmeticProgression

/-!
# The arithmetic progressions in a small interval

The distinct sets of the family `TauCeti.arithProg 3` are the empty set, the three points,
`{0, 1}`, `{1, 2}`, `{0, 2}` and `{0, 1, 2}`: exactly the arithmetic progressions in `{0, 1, 2}`.
The set `{1, 3, 5}` is a set of `TauCeti.arithProg 7` by the characterisation
`TauCeti.mem_range_arithProg_iff_exists_map_valEmbedding`, while `{0, 1, 3}` is not a set of
`TauCeti.arithProg 4`. For `n = 0` the family is indexed by an empty type.
-/

open Finset

public section

namespace TauCeti.ArithProgChecks

example : Set.range (arithProg 3) =
    {∅, {0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, univ} := by
  ext s
  rw [← Set.image_univ, ← coe_univ, ← coe_image, mem_coe, funext (arithProg_def 3)]
  revert s
  decide

-- The set `{1, 3, 5}` is an arithmetic progression in `{0, ..., 6}`, so it is a set of the family.
example : ({1, 3, 5} : Finset (Fin 7)) ∈ Set.range (arithProg 7) :=
  mem_range_arithProg_iff_exists_map_valEmbedding.2 ⟨1, 2, 3, by decide⟩

-- The set `{0, 1, 3}` is not an arithmetic progression, so it is not a set of the family.
example : ({0, 1, 3} : Finset (Fin 4)) ∉ Set.range (arithProg 4) := by
  rw [Set.mem_range, funext (arithProg_def 4)]
  decide

example : IsEmpty (Fin 0 × Fin 0 × Fin (0 + 1)) := inferInstance

end TauCeti.ArithProgChecks

end
