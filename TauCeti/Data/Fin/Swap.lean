/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Logic.Equiv.Basic

/-!
# Transpositions with the last index

Exchanging an index `j : Fin (n + 1)` with the last one and then dropping the last position
removes `j` from the index set. This file records which indices survive.

## Main results

* `Fin.exists_castSucc_eq_swap_last`: the transposition of `j` and the last index carries exactly
  the indices different from `j` into the range of `Fin.castSucc`.
-/

public section

namespace Fin

/-- The transposition of `j` and the last index carries `l` to some `i.castSucc` exactly when
`l ≠ j`. -/
theorem exists_castSucc_eq_swap_last {n : ℕ} {j l : Fin (n + 1)} :
    (∃ i : Fin n, i.castSucc = Equiv.swap j (last n) l) ↔ l ≠ j := by
  rw [exists_castSucc_eq, Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

end Fin
