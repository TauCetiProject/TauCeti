/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# Cancellation of a Čech homotopy on the first edge

On a common intersection the Čech faces delete a vertex. Applying an additive
cocycle to the first edge and evaluating a cochain on the remaining vertices
anticommutes with the alternating face sum.
-/

public section

namespace AddMonoidHom

/-- The two alternating sums for an edge correction cancel in all degrees.
The first two faces combine by the cocycle law. The other faces cancel in pairs. -/
theorem sum_succAbove_firstEdge_add_eq_zero {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (H : ι → ι → M →+ N) (h : ∀ i j k, H i j + H j k = H i k)
    {n : ℕ} (x : Fin (n + 3) → ι) (ω : (Fin (n + 1) → ι) → M) :
    (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.val •
      H (x (j.succAbove 0)) (x (j.succAbove 1)) (ω fun a ↦ x (j.succAbove a.succ))) +
    H (x 0) (x 1) (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
      ω (fun a ↦ x (j.succAbove a).succ)) = 0 := by
  simp only [Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 1),
    Fin.val_zero, Fin.val_succ, Fin.succAbove_zero, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.succ_succAbove_one, Fin.succ_zero_eq_one,
    pow_zero, pow_succ, mul_neg_one, neg_smul, one_smul, map_add, map_sum, map_neg,
    map_zsmul, neg_neg, Finset.sum_neg_distrib]
  rw [← h (x 0) (x 1) (x (Fin.succ 1)), add_apply]
  abel

end AddMonoidHom
