/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Sobolev.Circle.Basic
import TauCeti.Algebra.Ring.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Periodic Sobolev norms through Fourier coefficients

For `u : ℝ → ℂ` with Fourier coefficients `cₖ(u) = (2π)⁻¹ ∫₀^{2π} exp (-i k x) u x dx`
(Mathlib's `AddCircle.fourierCoeffOn` on `[0, 2π]`), the periodic Sobolev seminorm and norm are
`|u|_m = (∑ₖ |k|^{2m} |cₖ(u)|²)^{1/2}` (`TauCeti.fourierSobolevSeminorm`) and
`‖u‖_l = (∑ₖ (1 + |k|^{2l}) |cₖ(u)|²)^{1/2}` (`TauCeti.fourierSobolevNorm`), with values in
`ℝ≥0∞`.

For a `2π`-periodic `u` of class `C^m`, `|u|_m² = (2π)⁻¹ ∫₀^{2π} |u⁽ᵐ⁾|²`: the coefficients of
`u⁽ᵐ⁾` are `(i k)^m cₖ(u)` (`TauCeti.fourierCoeffOn_iteratedDeriv_two_pi`), and Parseval's identity
(`AddCircle.hasSum_sq_fourierCoeffOn`) applies to `u⁽ᵐ⁾`.

The norm `‖u‖_l` is finite exactly when the coefficients form an element `a` of the Sobolev space
`TauCeti.CircleSobolev l ℂ`, whose weights are `(1 + |k|)^l`, and then `‖u‖_l ≤ √2 ‖a‖` and
`‖a‖ ≤ 2^l ‖u‖_l`. The proof compares the weights termwise:
`1 + |k|^{2l} ≤ 2 (1 + |k|)^{2l}` and `(1 + |k|)^{2l} ≤ 2^{2l - 1} (1 + |k|^{2l})`.

## Main results

* `TauCeti.fourierSobolevSeminorm_sq_eq_integral`: the seminorm on the physical side.
* `TauCeti.fourierSobolevNorm_comparable_circleSobolev`: comparison with `CircleSobolev`.

## References

* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, §5.1, (5.1.7), p. 269, and (5.1.9), p. 270.
-/

public section

noncomputable section

open Complex Real Function MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The periodic Sobolev seminorm `|u|_m = (∑ₖ |k|^{2m} |cₖ(u)|²)^{1/2}`, in `ℝ≥0∞`, with the
Fourier coefficients `cₖ(u)` of `u` on `[0, 2π]`. If `u` is not integrable there, all coefficients
are `0` by convention, and so is the value. -/
def fourierSobolevSeminorm (m : ℕ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  (∑' k : ℤ, ((‖(k : ℂ)‖₊ : ℝ≥0∞) ^ (2 * m) *
    (‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖₊ : ℝ≥0∞) ^ 2)) ^ (1 / 2 : ℝ)

/-- The periodic Sobolev norm `‖u‖_l = (∑ₖ (1 + |k|^{2l}) |cₖ(u)|²)^{1/2}`, in `ℝ≥0∞`, with the
Fourier coefficients `cₖ(u)` of `u` on `[0, 2π]`. At `k = 0` the weight is `1 + 0^{2l}`, which is
`2` for `l = 0`. If `u` is not integrable on `[0, 2π]`, all coefficients are `0` by convention, and
so is the value. -/
def fourierSobolevNorm (l : ℕ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  (∑' k : ℤ, ((1 + (‖(k : ℂ)‖₊ : ℝ≥0∞) ^ (2 * l)) *
    (‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖₊ : ℝ≥0∞) ^ 2)) ^ (1 / 2 : ℝ)

/-- The squared periodic Sobolev seminorm as a weighted sum of squared coefficients. -/
theorem fourierSobolevSeminorm_sq (m : ℕ) (u : ℝ → ℂ) :
    fourierSobolevSeminorm m u ^ 2 =
      ∑' k : ℤ, ((‖(k : ℂ)‖₊ : ℝ≥0∞) ^ (2 * m) *
        (‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖₊ : ℝ≥0∞) ^ 2) := by
  unfold fourierSobolevSeminorm
  simpa [one_div] using ENNReal.rpow_inv_natCast_pow two_ne_zero _

/-- The squared periodic Sobolev norm as a weighted sum of squared coefficients. -/
theorem fourierSobolevNorm_sq (l : ℕ) (u : ℝ → ℂ) :
    fourierSobolevNorm l u ^ 2 =
      ∑' k : ℤ, ((1 + (‖(k : ℂ)‖₊ : ℝ≥0∞) ^ (2 * l)) *
        (‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖₊ : ℝ≥0∞) ^ 2) := by
  unfold fourierSobolevNorm
  simpa [one_div] using ENNReal.rpow_inv_natCast_pow two_ne_zero _

/-- The periodic Sobolev seminorm with real summands embedded in `ℝ≥0∞`. -/
theorem fourierSobolevSeminorm_eq_rpow_tsum (m : ℕ) (u : ℝ → ℂ) :
    fourierSobolevSeminorm m u = (∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  unfold fourierSobolevSeminorm
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ← Complex.norm_intCast,
    ofReal_norm, eNorm_eq_nnNorm]

/-- The periodic Sobolev norm with real summands embedded in `ℝ≥0∞`. -/
theorem fourierSobolevNorm_eq_rpow_tsum (l : ℕ) (u : ℝ → ℂ) :
    fourierSobolevNorm l u = (∑' k : ℤ, ENNReal.ofReal ((1 + |(k : ℝ)| ^ (2 * l)) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  unfold fourierSobolevNorm
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_one,
    ENNReal.ofReal_pow, ← Complex.norm_intCast, ofReal_norm, eNorm_eq_nnNorm]

/-- The squared periodic Sobolev seminorm as a sum of real summands embedded in `ℝ≥0∞`. -/
theorem fourierSobolevSeminorm_sq_eq_tsum_ofReal (m : ℕ) (u : ℝ → ℂ) :
    fourierSobolevSeminorm m u ^ 2 = ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2) := by
  rw [fourierSobolevSeminorm_eq_rpow_tsum, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The squared periodic Sobolev norm as a sum of real summands embedded in `ℝ≥0∞`. -/
theorem fourierSobolevNorm_sq_eq_tsum_ofReal (l : ℕ) (u : ℝ → ℂ) :
    fourierSobolevNorm l u ^ 2 = ∑' k : ℤ, ENNReal.ofReal ((1 + |(k : ℝ)| ^ (2 * l)) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2) := by
  rw [fourierSobolevNorm_eq_rpow_tsum, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **The seminorm on the physical side.** For a `2π`-periodic `u` of class `C^m`,
`|u|_m² = (2π)⁻¹ ∫₀^{2π} |u⁽ᵐ⁾|²`. -/
theorem fourierSobolevSeminorm_sq_eq_integral (m : ℕ) (u : ℝ → ℂ) (hu : ContDiff ℝ m u)
    (hper : Periodic u (2 * π)) :
    fourierSobolevSeminorm m u ^ 2 =
      ENNReal.ofReal ((2 * π)⁻¹ * ∫ x in (0 : ℝ)..2 * π, ‖iteratedDeriv m u x‖ ^ 2) := by
  set g := iteratedDeriv m u
  have hg : Continuous g := hu.continuous_iteratedDeriv m le_rfl
  have hL2 : MemLp g 2 (volume.restrict (Ioc 0 (2 * π))) := hg.memLp_restrict_Ioc 2
  have hP := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
  rw [sub_zero, smul_eq_mul] at hP
  rw [fourierSobolevSeminorm_sq, ← hP.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ by positivity) hP.summable]
  refine tsum_congr fun k ↦ ?_
  rw [fourierCoeffOn_iteratedDeriv_two_pi hu hper, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, eNorm_eq_nnNorm]
  simp [mul_pow, ← pow_mul, mul_comm m]

/-- `(1 + |k|^{2l}) |z|² ≤ 2 ((1 + |k|)^l |z|)²`. -/
private theorem fourierTerm_le_circleTerm (l : ℕ) (k : ℤ) (z : ℂ) :
    (1 + |(k : ℝ)| ^ (2 * l)) * ‖z‖ ^ 2 ≤ 2 * (CircleSobolev.weight l k * ‖z‖) ^ 2 := by
  rw [CircleSobolev.weight_natCast, mul_pow, ← pow_mul, mul_comm l, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa only [one_pow] using pow_add_pow_le' (n := 2 * l) zero_le_one (abs_nonneg (k : ℝ))

/-- `((1 + |k|)^l |z|)² ≤ 4^l (1 + |k|^{2l}) |z|²`. -/
private theorem circleTerm_le_fourierTerm (l : ℕ) (k : ℤ) (z : ℂ) :
    (CircleSobolev.weight l k * ‖z‖) ^ 2 ≤ 4 ^ l * ((1 + |(k : ℝ)| ^ (2 * l)) * ‖z‖ ^ 2) := by
  rw [CircleSobolev.weight_natCast, mul_pow, ← pow_mul, mul_comm l, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (add_pow_le zero_le_one (abs_nonneg (k : ℝ)) (2 * l)).trans ?_
  rw [one_pow, four_pow_eq_two_pow_two_mul]
  gcongr
  · norm_num
  · omega

/-- When the squared norm is a convergent real series, `‖u‖_l` is its real square root. -/
private theorem fourierSobolevNorm_eq_ofReal_sqrt (l : ℕ) (u : ℝ → ℂ)
    (hs : Summable fun k : ℤ ↦ (1 + |(k : ℝ)| ^ (2 * l)) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2) :
    fourierSobolevNorm l u = ENNReal.ofReal √(∑' k : ℤ, (1 + |(k : ℝ)| ^ (2 * l)) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos u k‖ ^ 2) := by
  -- Summability lets us take the square root in ℝ before embedding the result.
  rw [fourierSobolevNorm_eq_rpow_tsum, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow]

/-- **Comparison with the Sobolev space on the circle.** The norm `‖u‖_l` is finite exactly when
the Fourier coefficients of `u` form an element `a` of `CircleSobolev l ℂ`, and then
`‖u‖_l ≤ √2 ‖a‖` and `‖a‖ ≤ 2^l ‖u‖_l`. -/
theorem fourierSobolevNorm_comparable_circleSobolev (l : ℕ) (u : ℝ → ℂ) :
    (fourierSobolevNorm l u < ∞ ↔
        ∃ a : CircleSobolev l ℂ, a.coeff = AddCircle.fourierCoeffOn Real.two_pi_pos u) ∧
      ∀ a : CircleSobolev l ℂ, a.coeff = AddCircle.fourierCoeffOn Real.two_pi_pos u →
        fourierSobolevNorm l u ≤ ENNReal.ofReal (Real.sqrt 2 * ‖a‖) ∧
          ENNReal.ofReal ‖a‖ ≤ 2 ^ l * fourierSobolevNorm l u := by
  set c := AddCircle.fourierCoeffOn Real.two_pi_pos u
  set w : ℤ → ℝ := fun k ↦ (1 + |(k : ℝ)| ^ (2 * l)) * ‖c k‖ ^ 2
  set W : ℤ → ℝ := fun k ↦ (CircleSobolev.weight l k * ‖c k‖) ^ 2
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ by positivity
  -- Compare the squared contributions of each frequency before summing.
  have hwW : ∀ k, w k ≤ 2 * W k := fun k ↦ fourierTerm_le_circleTerm l k (c k)
  have hWw : ∀ k, W k ≤ 4 ^ l * w k := fun k ↦ circleTerm_le_fourierTerm l k (c k)
  have hsum : Summable w ↔ Summable W :=
    ⟨fun h ↦ (h.mul_left (4 ^ l)).of_nonneg_of_le (fun k ↦ by positivity) hWw,
      fun h ↦ (h.mul_left 2).of_nonneg_of_le hw0 hwW⟩
  have hnorm : fourierSobolevNorm l u = (∑' k, ENNReal.ofReal (w k)) ^ (1 / 2 : ℝ) :=
    fourierSobolevNorm_eq_rpow_tsum l u
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [CircleSobolev.exists_coeff_eq_iff, CircleSobolev.memℓp_weight_smul_iff, ← hsum, hnorm,
      ENNReal.rpow_lt_top_iff_of_pos (by norm_num), lt_top_iff_ne_top]
    simpa only [Real.eNorm_of_nonneg (hw0 _), Real.norm_of_nonneg (hw0 _)] using
      tsum_eNorm_ne_top_iff_summable_norm (f := w)
  have hWs : HasSum W (‖a‖ ^ 2) := by
    simpa only [W, ha] using CircleSobolev.hasSum_sq_weight_mul_norm_coeff a
  have hws : Summable w := hsum.2 hWs.summable
  have hT := hasSum_le hwW hws.hasSum (hWs.mul_left 2)
  have hT' := hasSum_le hWw hWs (hws.hasSum.mul_left (4 ^ l))
  -- Take square roots of the two bounds on the real sums.
  rw [fourierSobolevNorm_eq_ofReal_sqrt l u hws]
  constructor
  · refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hT).trans_eq ?_)
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)]
  · -- Bring the factor 2^l inside ofReal to compare real quantities.
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖a‖ = √(‖a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(4 ^ l * ∑' k, w k) := Real.sqrt_le_sqrt hT'
      _ = 2 ^ l * √(∑' k, w k) := by
        rw [Real.sqrt_mul (by positivity), four_pow_eq_two_pow_two_mul, pow_mul',
          Real.sqrt_sq (by positivity)]

end TauCeti
