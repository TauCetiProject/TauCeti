/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow

/-!
# The covariance of fractional Gaussian noise

For a Hurst index `H`, the *fractional Gaussian noise* is the stationary sequence of increments
`B_{k+1} - B_k` of a fractional Brownian motion `B` with covariance
`E[B_s B_t] = (|s| ^ (2H) + |t| ^ (2H) - |s - t| ^ (2H)) / 2`. Its covariance at lag `v` is the
second difference

  `ρ_H(v) = (|v + 1| ^ (2H) + |v - 1| ^ (2H) - 2 |v| ^ (2H)) / 2`.

This file defines `ρ_H` and proves the properties used for limit theorems of nonlinear functionals
of fractional Gaussian noise (the Breuer–Major theorem and its Hermite variations): `ρ_H` is a
covariance for `0 ≤ H ≤ 1`, it is white noise at `H = 1/2`, and `∑_v |ρ_H(v)| ^ q < ∞` exactly
when `H < 1 - 1/(2q)` or `H = 1/2`. The summability criterion rests on the asymptotics
`ρ_H(v) ~ H (2H - 1) |v| ^ (2H - 2)`, which come from the mean value theorem applied twice to
`x ↦ x ^ (2H)`.

## Main definitions

* `TauCeti.fgnCov H v`: the covariance `ρ_H(v)` of fractional Gaussian noise.

## Main statements

* `TauCeti.fgnCov_zero`, `TauCeti.fgnCov_neg`: `ρ_H(0) = 1` for `H ≠ 0`, and `ρ_H` is even.
* `TauCeti.fgnCov_half`: at `H = 1/2`, `ρ_{1/2}(v)` is `1` at `v = 0` and `0` otherwise.
* `TauCeti.fgnCov_one`: at `H = 1`, `ρ_1 ≡ 1`.
* `TauCeti.fgnCov_posSemidef`: `∑ᵢ ∑ⱼ cᵢ cⱼ ρ_H(tᵢ - tⱼ) ≥ 0` for `0 ≤ H ≤ 1`.
* `TauCeti.exists_fgnCov_eq`: for `v ≥ 2`, `ρ_H(v) = H (2H - 1) ξ ^ (2H - 2)` for some
  `ξ ∈ (v - 1, v + 1)`.
* `TauCeti.summable_abs_fgnCov_pow_iff`: for `H ≤ 1` and `q ≥ 1`,
  `∑_v |ρ_H(v)| ^ q < ∞` if and only if `H < 1 - 1/(2q)` or `H = 1/2`.

## Implementation notes

Positive semidefiniteness is deduced from `Matrix.condNegSemidef_norm_sub_rpow`: the kernel
`|s - t| ^ (2H)` on `ℝ` is conditionally negative semidefinite, and the quadratic form of `ρ_H`
at the points `tᵢ` is `-1/2` times that of `|s - t| ^ (2H)` at the points `tᵢ + 1` and `tᵢ`, with
coefficients `cᵢ` and `-cᵢ`, which sum to zero.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge Tracts in
  Mathematics 192, Cambridge University Press, 2012, (7.4.2), p. 138, and Proposition D.1.3,
  p. 216.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, IMS Textbooks 9, Cambridge
  University Press, 2018, (8.28), p. 146.
-/

public section

open Real Set

namespace TauCeti

/-- The covariance `ρ_H(v) = (|v + 1| ^ (2H) + |v - 1| ^ (2H) - 2 |v| ^ (2H)) / 2` of fractional
Gaussian noise with Hurst index `H` at lag `v`. -/
noncomputable def fgnCov (H : ℝ) (v : ℤ) : ℝ :=
  (|(v : ℝ) + 1| ^ (2 * H) + |(v : ℝ) - 1| ^ (2 * H) - 2 * |(v : ℝ)| ^ (2 * H)) / 2

/-- The defining formula of `fgnCov`. -/
theorem fgnCov_def (H : ℝ) (v : ℤ) :
    fgnCov H v =
      (|(v : ℝ) + 1| ^ (2 * H) + |(v : ℝ) - 1| ^ (2 * H) - 2 * |(v : ℝ)| ^ (2 * H)) / 2 :=
  (rfl)

/-- The covariance of fractional Gaussian noise is even. -/
@[simp]
theorem fgnCov_neg (H : ℝ) (v : ℤ) : fgnCov H (-v) = fgnCov H v := by
  simp only [fgnCov_def, Int.cast_neg]
  rw [show -(v : ℝ) + 1 = -((v : ℝ) - 1) by ring, show -(v : ℝ) - 1 = -((v : ℝ) + 1) by ring,
    abs_neg, abs_neg, abs_neg]
  ring

/-- Fractional Gaussian noise has unit variance. -/
theorem fgnCov_zero {H : ℝ} (hH : H ≠ 0) : fgnCov H 0 = 1 := by
  simp [fgnCov_def, zero_rpow (mul_ne_zero two_ne_zero hH)]

/-- At `H = 1/2` fractional Gaussian noise is white noise: `ρ_{1/2}(v)` is `1` at `v = 0` and
`0` otherwise. -/
theorem fgnCov_half (v : ℤ) : fgnCov (1 / 2) v = if v = 0 then 1 else 0 := by
  rw [fgnCov_def, show 2 * (1 / 2 : ℝ) = 1 by norm_num]
  simp only [rpow_one]
  split_ifs with hv
  · simp [hv]
  rcases lt_or_gt_of_ne hv with hv | hv
  · have hv' : (v : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hv
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- At `H = 1` all the increments of fractional Brownian motion coincide: `ρ_1 ≡ 1`. -/
@[simp]
theorem fgnCov_one (v : ℤ) : fgnCov 1 v = 1 := by
  rw [fgnCov_def, mul_one, rpow_two, rpow_two, rpow_two, sq_abs, sq_abs, sq_abs]
  ring

/-- **Fractional Gaussian noise is a covariance.** For `0 ≤ H ≤ 1`, the function `ρ_H` is positive
semidefinite on `ℤ`: `∑ᵢ ∑ⱼ cᵢ cⱼ ρ_H(tᵢ - tⱼ) ≥ 0` for every finite family of integers `tᵢ`
and real coefficients `cᵢ`. -/
theorem fgnCov_posSemidef {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) {ι : Type*} [Fintype ι]
    (t : ι → ℤ) (c : ι → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * fgnCov H (t i - t j) := by
  -- The quadratic form of `|s - u| ^ (2H)` at the points `tᵢ + 1` and `tᵢ`, with coefficients
  -- `cᵢ` and `-cᵢ`, is `-2` times that of `ρ_H` at the points `tᵢ`.
  have h := (Matrix.condNegSemidef_iff_finite_sum.1 (Matrix.condNegSemidef_norm_sub_rpow
    (fun s : ℝ => s) (by positivity : 0 ≤ 2 * H) (by linarith))).2
    (Sum.elim (fun i => (t i : ℝ) + 1) fun i => (t i : ℝ)) (Sum.elim c (-c))
    (by simp [Fintype.sum_sum_type])
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, star_trivial,
    Real.norm_eq_abs, Pi.neg_apply] at h
  have hterm (i j : ι) : c i * c j * fgnCov H (t i - t j) * 2 =
      -(c i * |(t i : ℝ) + 1 - (t j + 1)| ^ (2 * H) * c j +
          c i * |(t i : ℝ) + 1 - t j| ^ (2 * H) * -c j +
        (-c i * |(t i : ℝ) - (t j + 1)| ^ (2 * H) * c j +
          -c i * |(t i : ℝ) - t j| ^ (2 * H) * -c j)) := by
    rw [fgnCov_def, show (t i : ℝ) + 1 - (t j + 1) = t i - t j by ring,
      show (t i : ℝ) + 1 - t j = t i - t j + 1 by ring,
      show (t i : ℝ) - (t j + 1) = t i - t j - 1 by ring]
    push_cast
    ring
  have hsum : (∑ i, ∑ j, c i * c j * fgnCov H (t i - t j)) * 2 = -(∑ i, ∑ j,
      (c i * |(t i : ℝ) + 1 - (t j + 1)| ^ (2 * H) * c j +
          c i * |(t i : ℝ) + 1 - t j| ^ (2 * H) * -c j +
        (-c i * |(t i : ℝ) - (t j + 1)| ^ (2 * H) * c j +
          -c i * |(t i : ℝ) - t j| ^ (2 * H) * -c j))) := by
    simp only [Finset.sum_mul, hterm, Finset.sum_neg_distrib]
  simp only [Finset.sum_add_distrib] at h hsum
  linarith

/-- **Asymptotics of `ρ_H`.** For `v ≥ 2`, `ρ_H(v) = H (2H - 1) ξ ^ (2H - 2)` for some
`ξ ∈ (v - 1, v + 1)`. This is the mean value form of the asymptotics
`ρ_H(v) ~ H (2H - 1) v ^ (2H - 2)` as `v → ∞`. -/
theorem exists_fgnCov_eq (H : ℝ) {v : ℤ} (hv : 2 ≤ v) :
    ∃ ξ ∈ Ioo ((v : ℝ) - 1) (v + 1), fgnCov H v = H * (2 * H - 1) * ξ ^ (2 * H - 2) := by
  have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
  rw [fgnCov_def, abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith),
    show H * (2 * H - 1) = 2 * H * (2 * H - 1) / 2 by ring]
  generalize 2 * H = a
  have hpow (y : ℝ) (hy : 0 < y) : HasDerivAt (fun y => y ^ a) (a * y ^ (a - 1)) y :=
    hasDerivAt_rpow_const (Or.inl hy.ne')
  -- First mean value theorem: for `y ↦ (y + 1) ^ a - y ^ a` on `[v - 1, v]`.
  have hg (y : ℝ) (hy : 0 < y) : HasDerivAt (fun y => (y + 1) ^ a - y ^ a)
      (a * (y + 1) ^ (a - 1) - a * y ^ (a - 1)) y :=
    ((hpow (y + 1) (by linarith)).comp_add_const y 1).sub (hpow y hy)
  obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun y => (y + 1) ^ a - y ^ a)
    (fun y => a * (y + 1) ^ (a - 1) - a * y ^ (a - 1)) (by linarith : (v : ℝ) - 1 < v)
    (fun y hy => (hg y (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy => hg y (by linarith [hy.1]))
  -- Second mean value theorem: for `y ↦ a y ^ (a - 1)` on `[η, η + 1]`.
  have hk (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun y => a * y ^ (a - 1)) (a * ((a - 1) * y ^ (a - 2))) y := by
    convert (hasDerivAt_rpow_const (p := a - 1) (Or.inl hy.ne')).const_mul a using 1
    ring_nf
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun y => a * y ^ (a - 1))
    (fun y => a * ((a - 1) * y ^ (a - 2))) (by linarith : η < η + 1)
    (fun y hy => (hk y (by linarith [hy.1, hη.1])).continuousAt.continuousWithinAt)
    (fun y hy => hk y (by linarith [hy.1, hη.1]))
  refine ⟨ξ, ⟨by linarith [hη.1, hξ.1], by linarith [hη.2, hξ.2]⟩, ?_⟩
  simp only [sub_sub_cancel, div_one, add_sub_cancel_left] at hηeq hξeq
  rw [show (v : ℝ) - 1 + 1 = v by ring] at hηeq
  linear_combination (-hηeq - hξeq) / 2

/-- Two-sided bounds for `ρ_H` away from `0`: for `H ≤ 1` and `v ≥ 2`, `|ρ_H(v)|` lies between
`|H (2H - 1)| 2 ^ (2H - 2) v ^ (2H - 2)` and `|H (2H - 1)| 2 ^ (2 - 2H) v ^ (2H - 2)`. -/
private theorem abs_fgnCov_mem_Icc {H : ℝ} (hH1 : H ≤ 1) {v : ℤ} (hv : 2 ≤ v) :
    |fgnCov H v| ∈ Icc (|H * (2 * H - 1)| * (2 ^ (2 * H - 2) * (v : ℝ) ^ (2 * H - 2)))
      (|H * (2 * H - 1)| * (2 ^ (2 - 2 * H) * (v : ℝ) ^ (2 * H - 2))) := by
  obtain ⟨ξ, hξ, hρ⟩ := exists_fgnCov_eq H hv
  have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hp : 2 * H - 2 ≤ 0 := by linarith
  have hξ0 : 0 < ξ := by linarith [hξ.1]
  rw [hρ, abs_mul (H * (2 * H - 1)), abs_of_pos (rpow_pos_of_pos hξ0 _)]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (abs_nonneg _),
    mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)⟩
  · rw [← mul_rpow (by norm_num) (by linarith)]
    exact rpow_le_rpow_of_nonpos hξ0 (by linarith [hξ.2]) hp
  · calc ξ ^ (2 * H - 2) ≤ ((v : ℝ) / 2) ^ (2 * H - 2) :=
          rpow_le_rpow_of_nonpos (by linarith) (by linarith [hξ.1]) hp
      _ = 2 ^ (2 - 2 * H) * (v : ℝ) ^ (2 * H - 2) := by
          rw [div_rpow (by linarith) (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num),
            neg_sub, mul_comm]

/-- The bounds of `abs_fgnCov_mem_Icc` at `v = n + 2`, raised to the power `q`. -/
private theorem abs_fgnCov_pow_mem_Icc {H : ℝ} (hH1 : H ≤ 1) (q n : ℕ) :
    |fgnCov H ((n : ℤ) + 2)| ^ q ∈
      Icc ((|H * (2 * H - 1)| * 2 ^ (2 * H - 2)) ^ q * ((n : ℝ) + 2) ^ ((2 * H - 2) * q))
        ((|H * (2 * H - 1)| * 2 ^ (2 - 2 * H)) ^ q * ((n : ℝ) + 2) ^ ((2 * H - 2) * q)) := by
  have h := abs_fgnCov_mem_Icc hH1 (v := (n : ℤ) + 2) (by omega)
  push_cast at h
  rw [rpow_mul (by positivity), rpow_natCast, ← mul_pow, ← mul_pow, mul_assoc, mul_assoc]
  exact ⟨pow_le_pow_left₀ (by positivity) h.1 q, pow_le_pow_left₀ (abs_nonneg _) h.2 q⟩

/-- `ρ_H` is even, so summability over `ℤ` is summability of `n ↦ |ρ_H(n + 2)| ^ q` over `ℕ`. -/
private theorem summable_abs_fgnCov_pow_iff_nat (H : ℝ) (q : ℕ) :
    Summable (fun v : ℤ => |fgnCov H v| ^ q) ↔
      Summable (fun n : ℕ => |fgnCov H ((n : ℤ) + 2)| ^ q) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [fgnCov_neg, and_self]
  rw [← summable_nat_add_iff 2]
  push_cast
  rfl

/-- **Summability of powers of `ρ_H`.** For `H ≤ 1` and `q ≥ 1`, `∑_v |ρ_H(v)| ^ q < ∞` if
and only if `H < 1 - 1/(2q)` or `H = 1/2`. -/
theorem summable_abs_fgnCov_pow_iff {H : ℝ} (hH1 : H ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    Summable (fun v : ℤ => |fgnCov H v| ^ q) ↔ H < 1 - 1 / (2 * q) ∨ H = 1 / 2 := by
  rcases eq_or_ne H (1 / 2) with rfl | hH
  · -- White noise: only the term at `0` is nonzero.
    simp only [or_true, iff_true]
    refine summable_of_ne_finset_zero (s := {0}) fun v hv => ?_
    rw [Finset.mem_singleton] at hv
    rw [fgnCov_half]
    simp [hv, zero_pow (by omega : q ≠ 0)]
  simp only [hH, or_false]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hN : Summable (fun n : ℕ => ((n : ℝ) + 2) ^ ((2 * H - 2) * q)) ↔
      (2 * H - 2) * q < -1 := by
    have h := (summable_nat_add_iff 2 (f := fun n : ℕ => (n : ℝ) ^ ((2 * H - 2) * q))).trans
      summable_nat_rpow
    push_cast at h
    exact h
  have hcrit : (2 * H - 2) * q < -1 ↔ H < 1 - 1 / (2 * q) := by
    rw [show 1 - 1 / (2 * (q : ℝ)) = (2 * q - 1) / (2 * q) by field_simp,
      lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  -- Compare `|ρ_H(n + 2)| ^ q` with `(n + 2) ^ ((2H - 2) q)` on both sides.
  have hbound := abs_fgnCov_pow_mem_Icc hH1 q
  rw [summable_abs_fgnCov_pow_iff_nat, ← hcrit, ← hN]
  constructor
  · intro hs
    rcases le_or_gt H 0 with hH0 | hH0
    · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      exact hN.2 (by nlinarith)
    have hK : 0 < |H * (2 * H - 1)| :=
      abs_pos.2 (mul_ne_zero hH0.ne' fun h => hH (by linarith))
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hs.mul_left ((|H * (2 * H - 1)| * 2 ^ (2 * H - 2)) ^ q)⁻¹)
    rw [le_inv_mul_iff₀ (by positivity)]
    exact (hbound n).1
  · intro hs
    exact Summable.of_nonneg_of_le (fun n => by positivity) (fun n => (hbound n).2)
      (hs.mul_left _)

end TauCeti
