/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# The alternating geometric series of an endomorphism on a vector

Let `f` and `g` be linear maps with `f ∘ (1 + u) = g` for an endomorphism `u`. On a vector `z`, the
map `f` is the finite sum `∑ₗ (-1)ˡ g (uˡ z)` over `l < k` plus the remainder `(-1)ᵏ f (uᵏ z)`. Here
`1 + u` need not be invertible. If it is, this applies to its inverse, with `g = 1`.

## Main results

* `LinearMap.apply_eq_sum_neg_one_pow_smul_add_of_comp_one_add_eq`: if `f ∘ (1 + u) = g`, then
  `f z` is the alternating sum of the `g (uˡ z)` over `l < k` plus `(-1)ᵏ f (uᵏ z)`.
* `LinearMap.apply_eq_sum_neg_one_pow_smul_of_comp_one_add_eq`: the sum without a remainder if
  `f (uᵏ z) = 0`.
* `Module.End.ringInverse_one_add_apply_eq_sum_add`: if `1 + u` is invertible, the value of its
  inverse on `z` as a finite alternating sum plus a remainder.
-/

public section

open Finset

namespace LinearMap

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
  {u : Module.End R M} {f g : M →ₗ[R] N}

/-- Let `f` and `g` be linear maps with `f ∘ (1 + u) = g`. Then `f z` is the alternating sum
`∑ₗ (-1)ˡ g (uˡ z)` over `l < k` plus the remainder `(-1)ᵏ f (uᵏ z)`. -/
theorem apply_eq_sum_neg_one_pow_smul_add_of_comp_one_add_eq (h : f ∘ₗ (1 + u) = g) (z : M)
    (k : ℕ) :
    f z = ∑ l ∈ range k, (-1 : ℤ) ^ l • g ((u ^ l) z) + (-1 : ℤ) ^ k • f ((u ^ k) z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : g ((u ^ k) z) = f ((u ^ k) z) + f ((u ^ (k + 1)) z) := by
      rw [← h, pow_succ', comp_apply, LinearMap.add_apply, one_apply_eq_self,
        map_add, mul_apply_eq_comp]
    rw [ih, sum_range_succ, e, pow_succ (-1 : ℤ), smul_add, mul_neg_one, neg_smul]
    abel

/-- Let `f` and `g` be linear maps with `f ∘ (1 + u) = g`. If `f` kills `uᵏ z`, then `f z` is the
alternating sum `∑ₗ (-1)ˡ g (uˡ z)` over `l < k`. -/
theorem apply_eq_sum_neg_one_pow_smul_of_comp_one_add_eq (h : f ∘ₗ (1 + u) = g) {z : M} {k : ℕ}
    (hz : f ((u ^ k) z) = 0) : f z = ∑ l ∈ range k, (-1 : ℤ) ^ l • g ((u ^ l) z) := by
  rw [apply_eq_sum_neg_one_pow_smul_add_of_comp_one_add_eq h z k, hz, smul_zero, add_zero]

end LinearMap

/-- If `1 + u` is invertible, its inverse sends `z` to the alternating sum `∑ₗ (-1)ˡ uˡ z` over
`l < k` plus the remainder `(-1)ᵏ (1 + u)⁻¹ uᵏ z`. -/
theorem Module.End.ringInverse_one_add_apply_eq_sum_add {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] {u : Module.End R M} (hu : IsUnit (1 + u)) (z : M) (k : ℕ) :
    Ring.inverse (1 + u) z = ∑ l ∈ range k, (-1 : ℤ) ^ l • (u ^ l) z +
      (-1 : ℤ) ^ k • Ring.inverse (1 + u) ((u ^ k) z) := by
  have h : Ring.inverse (1 + u) ∘ₗ (1 + u) = 1 := by
    rw [← Module.End.mul_eq_comp, Ring.inverse_mul_cancel _ hu]
  simpa only [one_apply_eq_self] using
    LinearMap.apply_eq_sum_neg_one_pow_smul_add_of_comp_one_add_eq h z k
