/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Data.Nat.Prime.Defs
import TauCeti.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.CharP.Lemmas

/-!
# The Frobenius congruence in an ultrametric ring

In a commutative ring, `(∑ xᵢ) ^ p - ∑ xᵢ ^ p` is `p` times a combination of monomials of degree `p`
in the `xᵢ`. In an ultrametric ring in which multiplication by the prime `p` scales the norm by at
most `c ≥ 0`, the difference therefore has norm at most `c M ^ p` if all `xᵢ` have norm at most
`M ≥ 0`.

## Main results

* `IsUltrametricDist.norm_add_pow_prime_sub_le`: the bound for the sum of two elements.
* `IsUltrametricDist.norm_sum_pow_prime_sub_sum_pow_le`: the bound for finite sums.
* `IsUltrametricDist.norm_sum_pow_prime_of_forall_le`: if `c < 1` and
  `‖xᵢ‖ ^ p ≤ ‖∑ xⱼ ^ p‖` for all `i`, then `‖(∑ xᵢ) ^ p‖ = ‖∑ xᵢ‖ ^ p`.
-/

public section

namespace IsUltrametricDist

variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] {p : ℕ} {c M : ℝ}

/-- If multiplication by the prime `p` scales the norm by at most `c ≥ 0`, then
`(x + y) ^ p` is within `c M ^ p` of `x ^ p + y ^ p` for all `x` and `y` of norm at most `M`. -/
theorem norm_add_pow_prime_sub_le (hp : p.Prime) (hc : 0 ≤ c)
    (hpc : ∀ x : R, ‖(p : R) * x‖ ≤ c * ‖x‖) {x y : R} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖(x + y) ^ p - (x ^ p + y ^ p)‖ ≤ c * M ^ p := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  rw [add_pow_prime_eq' hp, add_sub_cancel_left]
  refine (hpc _).trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM p) fun k hk ↦ ?_
  obtain ⟨hk0, hkp⟩ := Finset.mem_Ioo.mp hk
  rw [← nsmul_eq_mul']
  calc _ ≤ ‖x ^ k * y ^ (p - k)‖ := norm_nsmul_le _ _
    _ ≤ ‖x‖ ^ k * ‖y‖ ^ (p - k) := by
      grw [norm_mul_le, norm_pow_le' x hk0, norm_pow_le' y (Nat.sub_pos_of_lt hkp)]
    _ ≤ M ^ k * M ^ (p - k) := by gcongr
    _ = M ^ p := by rw [← pow_add, Nat.add_sub_cancel' hkp.le]

/-- **The Frobenius congruence.** If multiplication by the prime `p` scales the norm by at most
`c ≥ 0`, then `(∑ xᵢ) ^ p` is within `c M ^ p` of `∑ xᵢ ^ p` for all `xᵢ` of norm at most `M`, where
`M ≥ 0`. -/
theorem norm_sum_pow_prime_sub_sum_pow_le {ι : Type*} (hp : p.Prime) (hc : 0 ≤ c)
    (hpc : ∀ x : R, ‖(p : R) * x‖ ≤ c * ‖x‖) (s : Finset ι) {x : ι → R} (hM : 0 ≤ M)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ M) : ‖(∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p‖ ≤ c * M ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hp.ne_zero] using by positivity
  | insert i s hi ih =>
    have hs := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← sub_add_sub_cancel _ (x i ^ p + _ ^ p),
      add_sub_add_left_eq_sub]
    exact (norm_add_le_max _ _).trans (max_le (norm_add_pow_prime_sub_le hp hc hpc
      (hx i (Finset.mem_insert_self i s)) (norm_sum_le_of_forall_le_of_nonneg hM hs)) (ih hs))

/-- If multiplication by the prime `p` scales the norm by at most `c < 1`, and no `‖xᵢ‖ ^ p` is
larger than `‖∑ xᵢ ^ p‖`, then the norm of `(∑ xᵢ) ^ p` is the `p`-th power of the norm of
`∑ xᵢ`. -/
theorem norm_sum_pow_prime_of_forall_le {ι : Type*} (hp : p.Prime) (hc1 : c < 1)
    (hpc : ∀ x : R, ‖(p : R) * x‖ ≤ c * ‖x‖) (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, ‖x i‖ ^ p ≤ ‖∑ j ∈ s, x j ^ p‖) :
    ‖(∑ i ∈ s, x i) ^ p‖ = ‖∑ i ∈ s, x i‖ ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [hp.ne_zero]
  -- replacing `c` by `max c 0`, we may assume that `c` is nonnegative
  wlog hc : 0 ≤ c generalizing c
  · exact this (max_lt hc1 one_pos) (fun x ↦ (hpc x).trans (by gcongr; exact le_max_left c 0))
      (le_max_right c 0)
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (‖x ·‖) hs
  have hcong := norm_sum_pow_prime_sub_sum_pow_le hp hc hpc s (norm_nonneg (x i)) hmax
  have hsum : ‖∑ i ∈ s, x i‖ ≤ ‖x i‖ :=
    norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax
  refine (norm_pow_le' _ hp.pos).antisymm ((pow_le_pow_left₀ (norm_nonneg _) hsum p).trans ?_)
  have h : ‖x i‖ ^ p ≤ max ‖(∑ i ∈ s, x i) ^ p‖ (c * ‖x i‖ ^ p) := by
    calc ‖x i‖ ^ p ≤ ‖(∑ i ∈ s, x i) ^ p - ((∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p)‖ := by
          rw [sub_sub_cancel]
          exact hx i hi
      _ ≤ _ := (norm_sub_le_max _ _).trans (max_le_max le_rfl hcong)
  rcases le_max_iff.mp h with h | h
  · exact h
  · have h0 : ‖x i‖ ^ p ≤ 0 := by nlinarith [pow_nonneg (norm_nonneg (x i)) p]
    exact h0.trans (norm_nonneg _)

end IsUltrametricDist
