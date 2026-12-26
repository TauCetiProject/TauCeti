/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Moments.Determinacy

/-!
# Exponential tilting of Gaussian variables

If `(X, Y)` is jointly Gaussian, then weighting the probability measure by `exp Y / E[exp Y]`
shifts the mean of `X` by the covariance of `X` and `Y` and leaves its variance unchanged
(`ProbabilityTheory.HasGaussianLaw.hasLaw_tilted`). No nondegeneracy is assumed. This is the
one-dimensional case of the Cameron–Martin formula.

For a centred pair, weighting by `exp (-X² / (2v))` instead leaves `Y` centred Gaussian and lowers
its variance to `Var Y - cov(X, Y)² / (v + Var X)`
(`ProbabilityTheory.HasGaussianLaw.hasLaw_tilted_neg_sq`). This gives a closed form for the mean of
`|Y|` weighted by a Gaussian density of `X`
(`ProbabilityTheory.HasGaussianLaw.lintegral_abs_mul_gaussianPDF`), the integrand of the Kac–Rice
formula for the zeros of a Gaussian function on the line.

## References

* S. Janson, *Gaussian Hilbert Spaces*, Cambridge Tracts in Mathematics 129, Cambridge University
  Press, 1997, Chapter XIV (the Cameron–Martin shift).
-/

public section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory.HasGaussianLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}

/-- The exponential moment of a real Gaussian variable: `E[exp X] = exp (E X + Var X / 2)`. -/
theorem integral_exp (hX : HasGaussianLaw X P) :
    ∫ ω, exp (X ω) ∂P = exp (P[X] + Var[X; P] / 2) := by
  have h := mgf_gaussianReal hX.hasLaw_gaussianReal 1
  simpa [mgf, coe_toNNReal _ (variance_nonneg X P)] using h

/-- **Exponential tilting shifts Gaussian means.** If `(X, Y)` is jointly Gaussian under `P`, then
under the probability measure with density `exp Y / E[exp Y]` the variable `X` is Gaussian with
mean `E X + cov(X, Y)` and the same variance. -/
theorem hasLaw_tilted (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    HasLaw X (gaussianReal (P[X] + cov[X, Y; P]) Var[X; P].toNNReal) (P.tilted Y) := by
  have := hXY.isProbabilityMeasure
  have hXm : AEMeasurable X (P.tilted Y) :=
    hXY.fst.aemeasurable.mono_ac (tilted_absolutelyContinuous P Y)
  refine ⟨hXm, (TauCeti.Measure.ext_of_mgf (by simp) <| .of_forall fun t ↦ ?_).symm⟩
  -- The moment-generating function of `X` under the tilted measure is a ratio of exponential
  -- moments of Gaussian variables under `P`.
  have ht : HasGaussianLaw (fun ω ↦ Y ω + t * X ω) P := by
    simpa using hXY.map_fun (ContinuousLinearMap.snd ℝ ℝ ℝ + t • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hmean : ∫ ω, Y ω + t * X ω ∂P = P[Y] + t * P[X] := by
    rw [integral_add hXY.snd.integrable (hXY.fst.integrable.const_mul t), integral_const_mul]
  have hvar : Var[fun ω ↦ Y ω + t * X ω; P] =
      Var[Y; P] + 2 * (t * cov[X, Y; P]) + t ^ 2 * Var[X; P] := by
    rw [variance_fun_add hXY.snd.memLp_two (hXY.fst.memLp_two.const_mul t),
      covariance_const_mul_right, variance_const_mul, covariance_comm]
  rw [mgf_id_map hXm, mgf_id_gaussianReal, mgf, integral_exp_tilted]
  simp only [Pi.add_apply]
  rw [ht.integral_exp, hXY.snd.integral_exp, hmean, hvar, ← exp_sub,
    coe_toNNReal _ (variance_nonneg X P)]
  congr 1
  ring

/-- The residual variance `Var Y - cov(X, Y)² / (v + Var X)` of `Y` after regression on `X` plus an
independent noise of variance `v > 0` is nonnegative. -/
private theorem sub_sq_covariance_div_nonneg (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) {v : ℝ}
    (hv : 0 < v) : 0 ≤ Var[Y; P] - cov[X, Y; P] ^ 2 / (v + Var[X; P]) := by
  have := h.isProbabilityMeasure
  have _ := variance_nonneg X P
  set w := v + Var[X; P] with hw
  have hw0 : 0 < w := by positivity
  -- The variance of `Y - (cov(X, Y) / w) X` is nonnegative.
  have hvar := variance_nonneg (fun ω ↦ Y ω + -(cov[X, Y; P] / w) * X ω) P
  rw [variance_fun_add h.snd.memLp_two (h.fst.memLp_two.const_mul _), covariance_const_mul_right,
    variance_const_mul, covariance_comm Y X] at hvar
  have hA : Var[X; P] = w - v := by rw [hw]; ring
  have key : Var[Y; P] - cov[X, Y; P] ^ 2 / w = Var[Y; P] +
      2 * (-(cov[X, Y; P] / w) * cov[X, Y; P]) + (-(cov[X, Y; P] / w)) ^ 2 * Var[X; P] +
        (cov[X, Y; P] / w) ^ 2 * v := by
    rw [hA]
    field_simp
    ring
  rw [key]
  exact add_nonneg hvar (by positivity)

/-- **Joint Gaussian exponential moments with a square.** If `(X, Y)` is a centred jointly Gaussian
pair and `v > 0`, then `E[exp (-X² / (2v) + s Y)] = (1 + Var X / v)^(-1/2) exp (τ s² / 2)` with
`τ = Var Y - cov(X, Y)² / (v + Var X)`. -/
theorem integral_exp_neg_sq_add_mul (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : P[X] = 0) (hY : P[Y] = 0) {v : ℝ} (hv : 0 < v) (s : ℝ) :
    ∫ ω, exp (-X ω ^ 2 / (2 * v) + s * Y ω) ∂P =
      (1 + Var[X; P] / v) ^ (-1 / 2 : ℝ) *
        exp ((Var[Y; P] - cov[X, Y; P] ^ 2 / (v + Var[X; P])) * s ^ 2 / 2) := by
  have := h.isProbabilityMeasure
  have hV := variance_nonneg X P
  have hsY : HasGaussianLaw (fun ω ↦ (X ω, s * Y ω)) P := by
    simpa using h.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (s • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have h1 := hsY.hasLaw_tilted.integral_exp_mul_sq_gaussianReal_noncentral (-1 / (2 * v))
  rw [integral_exp_tilted, hsY.snd.integral_exp, integral_const_mul, hY, variance_const_mul,
    covariance_const_mul_right, hX, coe_toNNReal _ hV, div_eq_iff (exp_pos _).ne'] at h1
  have hb : 1 - 2 * (-1 / (2 * v)) * Var[X; P] = 1 + Var[X; P] / v := by field_simp; ring
  rw [hb] at h1
  calc
    _ = ∫ ω, exp (((fun ω ↦ s * Y ω) + (fun ω ↦ -1 / (2 * v) * X ω ^ 2) : Ω → ℝ) ω) ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [Pi.add_apply]
      congr 1
      ring
    _ = _ := by
      rw [h1, mul_assoc, ← exp_add]
      congr 2
      have : v + Var[X; P] ≠ 0 := by positivity
      field_simp
      ring

/-- **Tilting by a negative square.** If `(X, Y)` is a centred jointly Gaussian pair and `v > 0`,
then under the probability measure with density proportional to `exp (-X² / (2v))` the variable `Y`
is centred Gaussian with variance `Var Y - cov(X, Y)² / (v + Var X)`. This is the conditional law of
`Y` given `X + η = 0`, for an independent `η` of law `N(0, v)`. -/
theorem hasLaw_tilted_neg_sq (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : P[X] = 0) (hY : P[Y] = 0) {v : ℝ} (hv : 0 < v) :
    HasLaw Y (gaussianReal 0 (Var[Y; P] - cov[X, Y; P] ^ 2 / (v + Var[X; P])).toNNReal)
      (P.tilted fun ω ↦ -X ω ^ 2 / (2 * v)) := by
  have := h.isProbabilityMeasure
  have _ := variance_nonneg X P
  have hYm : AEMeasurable Y (P.tilted fun ω ↦ -X ω ^ 2 / (2 * v)) :=
    h.snd.aemeasurable.mono_ac (tilted_absolutelyContinuous P _)
  have hτ := h.sub_sq_covariance_div_nonneg hv
  refine ⟨hYm, (TauCeti.Measure.ext_of_mgf (by simp) <| .of_forall fun s ↦ ?_).symm⟩
  have h0 := h.integral_exp_neg_sq_add_mul hX hY hv 0
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, exp_zero, mul_one] at h0
  rw [mgf_id_map hYm, mgf_id_gaussianReal, mgf, integral_exp_tilted]
  simp only [Pi.add_apply]
  rw [h.integral_exp_neg_sq_add_mul hX hY hv s, h0, coe_toNNReal _ hτ,
    mul_div_cancel_left₀ _ (by positivity), zero_mul, zero_add]

/-- **The mean of `|Y|` weighted by a Gaussian density of `X`.** If `(X, Y)` is a centred jointly
Gaussian pair, `v ≠ 0` and `p` is the density of `N(0, v)`, then
`E[|Y| p(X)] = ((v + Var X) Var Y - cov(X, Y)²)^(1/2) / (π (v + Var X))`. For an independent `η` of
law `N(0, v)`, the left side is the density of `X + η` at `0` times the conditional mean of `|Y|`
given `X + η = 0`. -/
theorem lintegral_abs_mul_gaussianPDF (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : P[X] = 0) (hY : P[Y] = 0) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ ω, ENNReal.ofReal |Y ω| * gaussianPDF 0 v (X ω) ∂P =
      ENNReal.ofReal (√((v + Var[X; P]) * Var[Y; P] - cov[X, Y; P] ^ 2) /
        (π * (v + Var[X; P]))) := by
  have := h.isProbabilityMeasure
  have _ := variance_nonneg X P
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  set τ := Var[Y; P] - cov[X, Y; P] ^ 2 / (v + Var[X; P]) with hτdef
  have hτ : 0 ≤ τ := h.sub_sq_covariance_div_nonneg hv'
  have hc : ∫ ω, exp (-X ω ^ 2 / (2 * v)) ∂P = (1 + Var[X; P] / v) ^ (-1 / 2 : ℝ) := by
    simpa using h.integral_exp_neg_sq_add_mul hX hY hv' 0
  have hint : Integrable (fun ω ↦ |Y ω| * gaussianPDFReal 0 v (X ω)) P := by
    refine h.snd.integrable.abs.mul_bdd (c := (√(2 * π * v))⁻¹)
      ((measurable_gaussianPDFReal 0 v).comp_aemeasurable h.fst.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact TauCeti.Probability.gaussianPDFReal_le 0 v (X ω)
  have hL := (h.hasLaw_tilted_neg_sq hX hY hv').integral_comp (f := fun y ↦ |y|) (by fun_prop)
  rw [TauCeti.Probability.integral_abs_gaussianReal, integral_tilted, hc] at hL
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun ω ↦ mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg _ _ _))]
  congr 1
  have _ : 0 < v + Var[X; P] := by positivity
  have hpow : (1 + Var[X; P] / v) ^ (-1 / 2 : ℝ) = √(v / (v + Var[X; P])) := by
    rw [neg_div, rpow_neg (by positivity), ← sqrt_eq_rpow, ← sqrt_inv]
    congr 1
    field_simp
  have hgram : (v + Var[X; P]) * Var[Y; P] - cov[X, Y; P] ^ 2 = (v + Var[X; P]) * τ := by
    rw [hτdef]
    field_simp
  calc
    _ = (√(2 * π * v))⁻¹ * (√(v / (v + Var[X; P])) * √(2 * τ / π)) := by
      rw [← hpow, ← coe_toNNReal τ hτ, ← hL, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have : (1 + Var[X; P] / v) ^ (-1 / 2 : ℝ) ≠ 0 := by positivity
      simp only [gaussianPDFReal, sub_zero, smul_eq_mul, Function.comp_apply]
      field_simp
    _ = _ := by
      rw [hgram, eq_div_iff (by positivity), ← sqrt_inv, ← sqrt_mul (by positivity),
        ← sqrt_mul (by positivity), ← sqrt_sq (by positivity : 0 ≤ π * (v + Var[X; P])),
        ← sqrt_mul (by positivity)]
      congr 1
      field_simp

end ProbabilityTheory.HasGaussianLaw
