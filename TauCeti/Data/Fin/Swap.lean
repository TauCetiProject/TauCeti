/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Logic.Equiv.Basic

/-!
# Transpositions of finite ordinals

Exchanging an index `j : Fin (n + 1)` with the last one and then dropping the last position
removes `j` from the index set. This file records which indices survive. It also shows that
exchanging two adjacent indices is not seen by the map which identifies them.

## Main results

* `Fin.exists_castSucc_eq_swap_last`: the transposition of `j` and the last index carries exactly
  the indices different from `j` into the range of `Fin.castSucc`.
* `Fin.predAbove_swap_castSucc_succ`: `p.predAbove`, which identifies `p.castSucc` and `p.succ`, is
  unchanged by their transposition.
-/

public section

namespace Fin

/-- The transposition of `j` and the last index carries `l` to some `i.castSucc` exactly when
`l ≠ j`. -/
theorem exists_castSucc_eq_swap_last {n : ℕ} {j l : Fin (n + 1)} :
    (∃ i : Fin n, i.castSucc = Equiv.swap j (last n) l) ↔ l ≠ j := by
  rw [exists_castSucc_eq, Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

/-- The map `p.predAbove`, which identifies the adjacent indices `p.castSucc` and `p.succ`, is
unchanged by their transposition. -/
@[simp]
theorem predAbove_swap_castSucc_succ {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    p.predAbove (Equiv.swap p.castSucc p.succ i) = p.predAbove i := by
  rw [Equiv.swap_apply_def]
  split_ifs with h h <;> simp [h]

end Fin
