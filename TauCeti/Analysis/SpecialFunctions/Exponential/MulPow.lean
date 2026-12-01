/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The power series of `e^{uz} (z + c)^k`

Over a complete normed field that is a normed `ℚ`-algebra, such as `ℝ` or `ℂ`, the product of
the exponential series of `e^{uz}` with the finite binomial expansion of `(z + c)^k` is the power
series in `z` with the Cauchy-product coefficients
`∑_{s ≤ min(k, l)} C(k, s) c^{k-s} u^{l-s} / (l - s)!`.

## Main results

* `TauCeti.hasSum_exp_mul_mul_add_pow`: the power series of `e^{uz} (z + c)^k`.

The result is adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/AffineHeisenberg/Miller.lean` (`hasSum_exp_mul_add_pow`).
-/

public section

open scoped Nat

namespace TauCeti

/-- The power series of `e^{uz} (z + c)^k` over a complete normed field: its coefficient of `zˡ`
is `∑_{s ≤ min(k, l)} C(k, s) c^{k-s} u^{l-s} / (l - s)!`. -/
theorem hasSum_exp_mul_mul_add_pow {𝕂 : Type*} [NormedField 𝕂] [NormedAlgebra ℚ 𝕂]
    [CompleteSpace 𝕂] (k : ℕ) (c u z : 𝕂) :
    HasSum (fun l : ℕ ↦
      (∑ j ∈ Finset.range (min k l + 1),
        (k.choose j : 𝕂) * c ^ (k - j) * u ^ (l - j) / (l - j)!) * z ^ l)
      (NormedSpace.exp (u * z) * (z + c) ^ k) := by
  let b (j : ℕ) := (k.choose j : 𝕂) * c ^ (k - j) * z ^ j
  let e (j : ℕ) := (u * z) ^ j / (j ! : 𝕂)
  have hz (j : ℕ) (hj : j ∉ Finset.range (k + 1)) : b j = 0 := by
    have hkj : k < j := by simpa using hj
    simp [b, Nat.choose_eq_zero_of_lt hkj]
  have hb : HasSum b ((z + c) ^ k) := by
    have hb' : HasSum b (∑ j ∈ Finset.range (k + 1), b j) := hasSum_sum_of_ne_finset_zero hz
    rw [add_pow]
    convert hb' using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b]
    ring
  have he : HasSum e (NormedSpace.exp (u * z)) := NormedSpace.expSeries_div_hasSum_exp (u * z)
  have hbn : Summable fun j ↦ ‖b j‖ :=
    summable_of_ne_finset_zero fun j hj ↦ by rw [hz j hj, norm_zero]
  have h := hasSum_sum_range_mul_of_summable_norm hbn
    (NormedSpace.norm_expSeries_div_summable (u * z))
  rw [hb.tsum_eq, he.tsum_eq, mul_comm ((z + c) ^ k)] at h
  refine h.congr_fun fun l ↦ ?_
  rw [Finset.sum_mul]
  have hsubset : Finset.range (min k l + 1) ⊆ Finset.range (l + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))
  rw [← Finset.sum_subset hsubset]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjl : j ≤ l := by have := Finset.mem_range.mp hj; omega
    have hp : z ^ l = z ^ j * z ^ (l - j) := by rw [← pow_add, Nat.add_sub_of_le hjl]
    simp only [b]
    rw [hp, mul_pow]
    ring
  · intro j hj hj'
    have hkj : k < j := by simp only [Finset.mem_range] at hj hj'; omega
    simp [b, Nat.choose_eq_zero_of_lt hkj]

end TauCeti
