/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Spectral.TrigInterpolation.Basic
import TauCeti.Algebra.Order.Ring.Int.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Lp.WeightedSum
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The error of trigonometric interpolation in `L²`

On the `2N` equispaced nodes of the circle with period `2π`, the symmetric interpolant
`trigInterpolant N u` of a continuous input `u` has squared `L²` error, measured against
normalized Haar measure, at most `C N ^ (-2m) ∑ₖ |k| ^ (2m) |ûₖ|²`, for real `m > 1 / 2` and
`N ≥ 1`. In the interior of the frequency band, only the
noncentral aliases contribute to the coefficient error. At the two endpoint frequencies
the half-weight also leaves a contribution from the corresponding endpoint coefficient.
Every contribution comes from a frequency of absolute value at least `N`.

## References

* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, Theorem 2.3, (2.52)–(2.53), p. 36.
* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, (5.1.16), p. 272, for `m ≥ 1`.
* For the underlying sampling identity, see `TauCeti.hasSum_sampleDFT_and_norm_sub_le`,
  adapted from `fourierCoeffOn_aliasing` in `NASC/DiscreteFourier/SamplingAndTransforms.lean`
  of [lean-NASC](https://github.com/bjbraams/lean-NASC).
-/

public section

open MeasureTheory
open AddCircle (haarAddCircle)
open scoped ENNReal Real

namespace TauCeti

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- For a continuous input with summable Fourier coefficients and a positive grid size, the
error in an interpolant coefficient with `|k| ≤ N` is bounded by the sum of the norms of the
coefficients at frequencies congruent to `k` modulo `2N` with absolute value at least `N`. -/
theorem eNorm_fourierCoeff_trigInterpolant_sub_le {N : ℕ} [NeZero N] {u : AddCircle (2 * π) → ℂ}
    (hu : Continuous u) (hs : Summable (AddCircle.fourierCoeff u))
    {k : ℤ} (hk : |k| ≤ N) :
    ‖AddCircle.fourierCoeff (trigInterpolant N u) k - AddCircle.fourierCoeff u k‖ₑ ≤
      ∑' l : ℤ, if (N : ℤ) ≤ |k + l * (2 * N)| then
        ‖AddCircle.fourierCoeff u (k + l * (2 * N))‖ₑ else 0 := by
  let d : ℂ := if |k| = N then 2 else 1
  have hd : d ≠ 0 := by
    by_cases h : |k| = N <;> simp [d, h]
  have hdiv (z : ℂ) : ‖z / d‖ₑ ≤ ‖z‖ₑ := by
    have hdn : 1 ≤ ‖d‖ := by simp [d, apply_ite]
    rw [← ofReal_norm, ← ofReal_norm, norm_div]
    exact ENNReal.ofReal_le_ofReal (div_le_self (norm_nonneg _) hdn)
  have hsum := ((hasSum_discreteCoeff N hu hs k).sub
    (hasSum_ite_eq (0 : ℤ) (d * AddCircle.fourierCoeff u k))).div_const d
  rw [sub_div, mul_div_cancel_left₀ _ hd] at hsum
  rw [fourierCoeff_trigInterpolant, ite_eq_left hk, ← hsum.tsum_eq]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun l ↦ (hdiv _).trans ?_)
  by_cases hl : l = 0
  · subst l
    simp only [zero_mul, add_zero, ite_true]
    -- The central alias cancels in the interior and leaves a full coefficient at an endpoint.
    by_cases hkN : |k| = N
    · have hsub : AddCircle.fourierCoeff u k - 2 * AddCircle.fourierCoeff u k =
          -AddCircle.fourierCoeff u k := by ring
      simp only [d, ite_eq_left hkN, hkN, le_rfl, hsub, eNorm_neg, ite_true]
    · simp [d, hkN]
  · have hlN : (N : ℤ) ≤ |k + l * (2 * N)| := calc
      _ = (N : ℤ) * 1 := (mul_one _).symm
      _ ≤ (N : ℤ) * |l| := mul_le_mul_of_nonneg_left (Int.one_le_abs hl) (Int.natCast_nonneg N)
      _ ≤ _ := Int.mul_abs_le_abs_add_mul_two_mul hk l
    simp only [ite_eq_right hl, ite_eq_left hlN, sub_zero, le_rfl]

/-- For real `m > 1 / 2`, there is a nonnegative constant `C` depending only on `m` such that, for
a continuous input with summable Fourier coefficients and a positive grid size, the squared
coefficient errors of the interpolant on the band `[-N, N]` sum to at most `C N ^ (-2m)` times
the squared homogeneous Sobolev seminorm of order `m`. -/
theorem exists_sum_Icc_eNorm_fourierCoeff_trigInterpolant_sub_sq_le {m : ℝ}
    (hm : 1 / 2 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : AddCircle (2 * π) → ℂ} {N : ℕ} [NeZero N],
      Continuous u → Summable (AddCircle.fourierCoeff u) →
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ‖AddCircle.fourierCoeff (trigInterpolant N u) k - AddCircle.fourierCoeff u k‖ₑ ^ 2 ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-(2 * m))) *
          ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * ‖AddCircle.fourierCoeff u k‖ₑ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_sq_tsum_ite_abs_ge_add_mul_le hm
  refine ⟨2 * C, by positivity, fun {u N} _ hu hs ↦ ?_⟩
  let w (k : ℤ) := ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * ‖AddCircle.fourierCoeff u k‖ₑ ^ 2
  let D := ENNReal.ofReal (C * (N : ℝ) ^ (-(2 * m)))
  have htop : -(N : ℤ) + ↑(2 * N) = (N : ℤ) := by omega
  have hcount := sum_Icc_tsum_add_mul_le w (-(N : ℤ)) (2 * N)
  rw [htop] at hcount
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hcount
  calc
    _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, D * ∑' l : ℤ, w (k + l * (2 * N)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' := abs_le.2 (Finset.mem_Icc.1 hk)
      exact (pow_le_pow_left₀ zero_le (eNorm_fourierCoeff_trigInterpolant_sub_le hu hs hk') 2).trans
        (hbound (fun j ↦ ‖AddCircle.fourierCoeff u j‖ₑ) (Nat.pos_of_neZero N) k)
    _ ≤ D * (2 * ∑' k, w k) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right hcount D
    _ = _ := by
      rw [← mul_assoc, mul_comm D, mul_assoc (2 : ℝ) C]
      congr 1
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]

private theorem tsum_compl_Icc_eNorm_fourierCoeff_trigInterpolant_sub_sq_le {m : ℝ} (hm : 0 ≤ m)
    {N : ℕ} (hN : 0 < N) (u : AddCircle (2 * π) → ℂ) :
    ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N},
      ‖AddCircle.fourierCoeff (trigInterpolant N u) k - AddCircle.fourierCoeff u k‖ₑ ^ 2 ≤
      ENNReal.ofReal ((N : ℝ) ^ (-(2 * m))) *
        ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * ‖AddCircle.fourierCoeff u k‖ₑ ^ 2 := by
  let D := ENNReal.ofReal ((N : ℝ) ^ (-(2 * m)))
  let w (k : ℤ) := ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * ‖AddCircle.fourierCoeff u k‖ₑ ^ 2
  calc
    _ ≤ ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, D * w k := by
      refine tsum_le_tsum fun k ↦ ?_
      have hk : (N : ℤ) < |(k : ℤ)| := by
        simpa only [Finset.mem_Icc, ← abs_le, not_le] using k.property
      have hk' : (N : ℝ) ≤ |((k : ℤ) : ℝ)| := by exact_mod_cast hk.le
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : 1 ≤ D * ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)) := by
        simp only [D]
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hN'.le, inv_mul_eq_div,
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (Real.rpow_pos_of_pos hN' _)).2
          (by simpa only [one_mul] using Real.rpow_le_rpow hN'.le hk' (by positivity : 0 ≤ 2 * m)))
      simp only [fourierCoeff_trigInterpolant, ite_eq_right hk.not_ge, zero_sub, eNorm_neg,
        w, ← mul_assoc]
      simpa only [one_mul] using mul_le_mul_left h1 (‖AddCircle.fourierCoeff u k‖ₑ ^ 2)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (tsum_comp_le_tsum_of_injective Subtype.val_injective w) D

/-- For real `m > 1 / 2`, there is a nonnegative constant depending only on `m` such that the
squared `L²` error of symmetric trigonometric interpolation on `2N` nodes, for any continuous input
and `N ≥ 1`, is at most `C N ^ (-2m)` times the squared homogeneous Sobolev seminorm of order
`m`. The integral uses normalized Haar measure, and the coefficient sum may be infinite. -/
theorem exists_trigInterpolant_error_le {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : C(AddCircle (2 * π), ℂ)) (N : ℕ), 1 ≤ N →
      ∫⁻ x, ‖trigInterpolant N u x - u x‖ₑ ^ 2 ∂haarAddCircle ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-(2 * m))) *
          ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * ‖AddCircle.fourierCoeff u k‖ₑ ^ 2 := by
  obtain ⟨C, hC, hband⟩ := exists_sum_Icc_eNorm_fourierCoeff_trigInterpolant_sub_sq_le hm
  refine ⟨C + 1, by positivity, fun u N hN ↦ ?_⟩
  have hN' : 0 < N := hN
  have : NeZero N := ⟨hN'.ne'⟩
  let w (k : ℤ) := ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * ‖AddCircle.fourierCoeff u k‖ₑ ^ 2
  have hR : 0 < (N : ℝ) ^ (-(2 * m)) := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN') _
  by_cases hw : (∑' k, w k) = ∞
  · rw [hw, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hs : Summable (AddCircle.fourierCoeff u) :=
    .of_nnNorm (summable_of_tsum_abs_int_rpow_mul_sq_ne_top _ hm hw)
  have hint := (continuous_trigInterpolant N u).integrable_of_hasCompactSupport (μ := haarAddCircle)
    (HasCompactSupport.of_compactSpace _)
  have hu := u.continuous.integrable_of_hasCompactSupport (μ := haarAddCircle)
    (HasCompactSupport.of_compactSpace _)
  have he : MemLp (fun x ↦ trigInterpolant N u x - u x) 2 haarAddCircle :=
    ContinuousMap.memLp haarAddCircle ℂ ⟨_, (continuous_trigInterpolant N u).sub u.continuous⟩
  -- Parseval's identity, with both sides written as sums of squared norms.
  have hcircle := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero he.aestronglyMeasurable
  have hcount := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := Measure.count)
    (f := AddCircle.fourierCoeff fun x ↦ trigInterpolant N u x - u x) two_ne_zero .of_discrete
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two, lintegral_count]
    at hcircle hcount
  rw [← hcircle, ← he.eLpNorm_fourierCoeff_two_eq, hcount]
  simp only [fourierCoeff_sub hint hu]
  rw [← sum_add_tsum_compl (Finset.Icc (-(N : ℤ)) N)]
  have htail :=
    tsum_compl_Icc_eNorm_fourierCoeff_trigInterpolant_sub_sq_le (m := m) (by linarith) hN' u
  refine (add_le_add (hband (N := N) u.continuous hs) htail).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hR.le, add_mul, one_mul]

end TauCeti
