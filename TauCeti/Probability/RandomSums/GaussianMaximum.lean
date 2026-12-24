/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.StopLoss
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Maxima of squared standard Gaussian moduli

Let `ν` be a standard Gaussian law over `𝕜 = ℝ` or `ℂ`
(`MeasureTheory.Measure.IsStandardGaussianLaw`). Its squared modulus is a gamma law whose shape
and rate both equal `(1 + ‖I‖) / 2`: the
chi-squared law with one degree of freedom over `ℝ` and the exponential law of rate one over `ℂ`.
Both have shape at most one and rate at least `1 / 2`, so the expected excess of `‖g‖²` over a
level `s ≥ 0` is at most `exp (-s / 2)`.

Summing these excesses over `N` variables at the level `s = 2 log N` bounds the expected maximum:
`E maxᵢ ‖gᵢ‖² ≤ 2 log N + 1`, whatever the joint law of the `gᵢ`. In the sup-normed space
`ι → 𝕜`, a copy of `ℓ∞` of dimension `N`, the coordinate vectors therefore have Gaussian random
norm at most `√(2 log N + 1)` at moment two, which is at most `√(2 log (2N))`. This is the upper
estimate against which a uniform bound for Gaussian random sums is tested on finite `ℓ∞` blocks.

## Main results

* `MeasureTheory.Measure.IsStandardGaussianLaw.map_norm_sq`: the law of `‖g‖²`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_le`:
  `E (‖g‖² - s)⁺ ≤ exp (-s / 2)` for `s ≥ 0`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_sup'_norm_sq_le`:
  `E maxᵢ ‖gᵢ‖² ≤ 2 log N + 1`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_two_pi_single_le`: the coordinate vectors
  of `ι → 𝕜` have Gaussian random norm at most `√(2 log N + 1)` at moment two.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

/-- **The squared modulus of a standard Gaussian law** is the gamma law whose shape and rate both
equal `(1 + ‖I‖) / 2`: the chi-squared law with one degree of freedom over `ℝ`, and the
exponential law of rate one over `ℂ`. -/
theorem IsStandardGaussianLaw.map_norm_sq (hν : IsStandardGaussianLaw ν) :
    ν.map (fun z ↦ ‖z‖ ^ 2) =
      gammaMeasure ((1 + ‖(RCLike.I : 𝕜)‖) / 2) ((1 + ‖(RCLike.I : 𝕜)‖) / 2) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
  · -- Over a real field the real part carries `ν` to the standard normal law.
    have hre : ν.map RCLike.re = gaussianReal 0 1 := by
      refine isStandardGaussianLaw_iff_eq_gaussianReal.1 (isStandardGaussianLaw_iff.2 fun b ↦ ?_)
      have hb : Measurable fun w : ℝ ↦ RCLike.re (b * w) :=
        (RCLike.continuous_re.comp (continuous_const.mul continuous_id)).measurable
      rw [Measure.map_map hb RCLike.continuous_re.measurable]
      simpa [Function.comp_def, h, RCLike.re_ofReal_mul] using isStandardGaussianLaw_iff.1 hν b
    have hnorm : (fun z : 𝕜 ↦ ‖z‖ ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ RCLike.re := by
      funext z
      rw [Function.comp_apply, RCLike.norm_sq_eq_def, RCLike.im_eq_zero h]
      ring
    rw [hnorm, ← Measure.map_map (by fun_prop) (by fun_prop), hre, gaussianReal_map_sq,
      chiSquaredMeasure_eq_gammaMeasure one_pos, h]
    norm_num
  · -- Over a complex field the identification with `ℂ` carries `ν` to the circular law.
    have hI : (RCLike.I : 𝕜) ≠ 0 := fun h0 ↦ by simp [h0] at h
    let e := RCLike.complexLinearIsometryEquiv h
    have hmul (x y : 𝕜) : e (x * y) = e x * e y := (RCLike.complexRingEquiv h).map_mul x y
    have hre (x : 𝕜) : (e x).re = RCLike.re x := by simp [e]
    have he : Measurable e := e.continuous.measurable
    have hc : ν.map e = properComplexGaussianScalar := by
      refine isStandardGaussianLaw_iff_eq_properComplexGaussianScalar.1
        (isStandardGaussianLaw_iff.2 fun b ↦ ?_)
      have hb : Measurable fun w : ℂ ↦ RCLike.re (b * w) :=
        (RCLike.continuous_re.comp (continuous_const.mul continuous_id)).measurable
      rw [Measure.map_map hb he]
      have hproj : (fun w : ℂ ↦ RCLike.re (b * w)) ∘ e = fun z ↦ RCLike.re (e.symm b * z) := by
        funext z
        rw [Function.comp_apply, ← e.apply_symm_apply b, ← hmul, RCLike.re_to_complex, hre,
          e.symm_apply_apply]
      have hInn : ‖(RCLike.I : 𝕜)‖₊ = 1 := NNReal.eq (RCLike.norm_I_of_ne_zero hI)
      rw [hproj, isStandardGaussianLaw_iff.1 hν, LinearIsometryEquiv.nnNorm_map, hInn]
      simp
    have hnorm : (fun z : 𝕜 ↦ ‖z‖ ^ 2) = (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ e := by
      funext z
      simp
    rw [hnorm, ← Measure.map_map (by fun_prop) he, hc, map_norm_sq_properComplexGaussianScalar,
      expMeasure, RCLike.norm_I_of_ne_zero hI]
    norm_num

/-- **Excess of a squared standard Gaussian modulus.** For `s ≥ 0`, the expected excess of
`‖g‖²` over `s` is at most `exp (-s / 2)`. -/
theorem IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_le (hν : IsStandardGaussianLaw ν)
    {s : ℝ} (hs : 0 ≤ s) : ∫ z, max (‖z‖ ^ 2 - s) 0 ∂ν ≤ exp (-(s / 2)) := by
  set c : ℝ := (1 + ‖(RCLike.I : 𝕜)‖) / 2 with hc_def
  have hc : 1 / 2 ≤ c ∧ c ≤ 1 := by
    rw [hc_def, RCLike.norm_I]
    split_ifs <;> norm_num
  rw [← integral_map (φ := fun z : 𝕜 ↦ ‖z‖ ^ 2) (f := fun x : ℝ ↦ max (x - s) 0)
    (by fun_prop) (by fun_prop), hν.map_norm_sq]
  calc ∫ x, max (x - s) 0 ∂gammaMeasure c c
      ≤ exp (-(c * s)) * (c / c) :=
        integral_max_sub_zero_gammaMeasure_le (by linarith) hc.2 (by linarith) hs
    _ ≤ exp (-(s / 2)) := by
        rw [div_self (by linarith), mul_one]
        gcongr
        nlinarith

/-- **Expected maximum of squared standard Gaussian moduli.** If each of `g₁, …, g_N` has a
standard Gaussian law over `𝕜`, then `E maxᵢ ‖gᵢ‖² ≤ 2 log N + 1`. No independence is
assumed. -/
theorem IsStandardGaussianLaw.integral_sup'_norm_sq_le {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [Nonempty ι] (hν : IsStandardGaussianLaw ν) {g : ι → Ω → 𝕜}
    (hg : ∀ i, HasLaw (g i) ν P) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i ω‖ ^ 2) ∂P ≤
      2 * log (Fintype.card ι) + 1 := by
  have := hν.isProbabilityMeasure
  have := (hg (Classical.arbitrary ι)).isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hint (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun ω ↦ ‖g i ω‖ ^ 2) P :=
    (hg i).integrable_comp (f := fun z : 𝕜 ↦ ‖z‖ ^ 2)
      (hν.memLp_id ENNReal.ofNat_ne_top).norm.integrable_sq
  -- Each excess over `2 log N` contributes at most `exp (-log N) = 1 / N`.
  have hexcess (i : ι) :
      ∫ ω, max (‖g i ω‖ ^ 2 - 2 * log (Fintype.card ι)) 0 ∂P ≤ (Fintype.card ι : ℝ)⁻¹ := by
    have h := (hg i).integral_comp (f := fun z : 𝕜 ↦ max (‖z‖ ^ 2 - 2 * log (Fintype.card ι)) 0)
      (by fun_prop)
    simp only [Function.comp_def] at h
    rw [h]
    refine (hν.integral_max_norm_sq_sub_zero_le (by positivity)).trans_eq ?_
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_neg, Real.exp_log hN]
  refine (integral_sup'_le_add_sum_integral_max_sub_zero Finset.univ_nonempty hint
    (2 * log (Fintype.card ι))).trans ?_
  gcongr
  calc ∑ i, ∫ ω, max (‖g i ω‖ ^ 2 - 2 * log (Fintype.card ι)) 0 ∂P
      ≤ ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ := Finset.sum_le_sum fun i _ ↦ hexcess i
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']

/-- **Gaussian random norm of the `ℓ∞` coordinate vectors.** In the sup-normed space `ι → 𝕜`, the
coordinate vectors have Gaussian random norm at most `√(2 log N + 1)` at moment two, where
`N` is the number of coordinates. -/
theorem IsStandardGaussianLaw.lawNorm_two_pi_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hν : IsStandardGaussianLaw ν) :
    ν.lawNorm 2 (fun i : ι ↦ (Pi.single i (1 : 𝕜) : ι → 𝕜)) ≤
      ENNReal.ofReal √(2 * log (Fintype.card ι) + 1) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  have := hν.isProbabilityMeasure
  set x : ι → ι → 𝕜 := fun i ↦ Pi.single i 1
  have hsum (z : ι → 𝕜) : ∑ i, z i • x i = z := by
    ext j
    simp [x, Pi.single_apply]
  have hmem := (hν.memLp_id (p := 2) ENNReal.ofNat_ne_top).sum_smul_pi x
  -- The squared sup norm is the maximum of the squared coordinates.
  have hle (z : ι → 𝕜) :
      ‖∑ i, z i • x i‖ ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖z i‖ ^ 2) := by
    rw [hsum]
    refine (pow_le_pow_left₀ (norm_nonneg z) ?_ 2).trans_eq (Real.sq_sqrt ?_)
    · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
      exact Real.le_sqrt_of_sq_le (Finset.le_sup' (fun i ↦ ‖z i‖ ^ 2) (Finset.mem_univ i))
    · exact (sq_nonneg _).trans
        (Finset.le_sup' (fun i ↦ ‖z i‖ ^ 2) (Finset.mem_univ (Classical.arbitrary ι)))
  have hmax := hν.integral_sup'_norm_sq_le (P := Measure.pi fun _ : ι ↦ ν) (g := fun i z ↦ z i)
    fun i ↦ (measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw
  have hint : ∫ z, ‖∑ i, z i • x i‖ ^ 2 ∂Measure.pi (fun _ : ι ↦ ν) ≤
      2 * log (Fintype.card ι) + 1 :=
    (integral_mono hmem.norm.integrable_sq
      (integrable_finset_sup' Finset.univ_nonempty fun i _ ↦
        ((measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw.integrable_comp
          (f := fun w : 𝕜 ↦ ‖w‖ ^ 2) (hν.memLp_id ENNReal.ofNat_ne_top).norm.integrable_sq))
      hle).trans hmax
  rw [lawNorm_def, hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [Real.sqrt_eq_rpow, ← one_div]
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hint (by norm_num)

end MeasureTheory.Measure
