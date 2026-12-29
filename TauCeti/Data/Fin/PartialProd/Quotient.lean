/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Quotients of successive entries of a tuple

For a tuple `(g₀, …, gₙ)` in a group, this file collects facts about the tuple
`(g₀ * g₁⁻¹, …, gₙ₋₁ * gₙ⁻¹)` of quotients of successive entries, with the inverses on the right.
Mathlib's `Fin.partialProd_left_inv` treats the quotients `gᵢ⁻¹ * gᵢ₊₁`.

## Main results

* `Fin.partialProd_mul_inv`, `Fin.partialSum_add_neg`: the partial products (sums) of the quotients
  (differences) telescope.
* `Fin.contractNth_mul_inv`, `Fin.contractNth_add_neg`: multiplying (adding) two adjacent quotients
  (differences) removes the entry they share.
-/

public section

namespace Fin

variable {G : Type*} [Group G] {n : ℕ}

/-- The partial products of the quotients `gᵢ * gᵢ₊₁⁻¹` of successive entries of a tuple
telescope. -/
@[to_additive /-- The partial sums of the differences `gᵢ + -gᵢ₊₁` of successive
entries of a tuple telescope. -/]
theorem partialProd_mul_inv (g : Fin (n + 1) → G) (i : Fin (n + 1)) :
    partialProd (fun j : Fin n ↦ g j.castSucc * (g j.succ)⁻¹) i = g 0 * (g i)⁻¹ := by
  simpa [inv_mul_eq_iff_eq_mul] using congrFun (partialProd_left_inv fun j ↦ (g j)⁻¹) i

/-- Multiplying the quotients number `j` and `j + 1` of successive entries of a tuple gives the
quotients of successive entries of the tuple without its entry number `j + 1`. -/
@[to_additive /-- Adding the differences number `j` and `j + 1` of successive
entries of a tuple gives the differences of successive entries of the tuple without its entry number
`j + 1`. -/]
theorem contractNth_mul_inv (g : Fin (n + 2) → G) (j : Fin (n + 1)) (i : Fin n) :
    contractNth j (· * ·) (fun i : Fin (n + 1) ↦ g i.castSucc * (g i.succ)⁻¹) i =
      g (j.succ.succAbove i.castSucc) * (g (j.succ.succAbove i.succ))⁻¹ := by
  rw [← inv_partialProd_mul_eq_contractNth, partialProd_mul_inv, partialProd_mul_inv,
    ← succ_succAbove_succ]
  simp [mul_assoc]

end Fin
