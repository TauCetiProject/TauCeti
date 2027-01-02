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
import Mathlib.Probability.IdentDistrib
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Moments.Covariance.Sum
import TauCeti.Probability.Moments.Determinacy

/-!
# Exponential tilting of Gaussian variables

If `(X, Y)` is jointly Gaussian, then weighting the probability measure by `exp Y / E[exp Y]`
shifts the mean of `X` by the covariance of `X` and `Y` and leaves its variance unchanged
(`ProbabilityTheory.HasGaussianLaw.hasLaw_tilted`). No nondegeneracy is assumed. This is the
one-dimensional case of the Cameron–Martin formula.

More generally, if `(X, ψ)` is jointly Gaussian with `X` in a normed space, then `X` is Gaussian
under the tilt by `ψ`; if the space is separable, then the law of `X` under the tilt is the law of
`X + τ` for the covariance `τ` of `X` and `ψ`. For real `X` and `Y` jointly Gaussian with `ψ`, the
tilt shifts the mean of `X` by `cov(X, ψ)` and leaves the variances and the covariance unchanged.

For a centred pair, weighting by `exp (-X² / (2v))` instead leaves `Y` centred Gaussian and lowers
its variance to `Var Y - cov(X, Y)² / (v + Var X)`
(`ProbabilityTheory.HasGaussianLaw.hasLaw_tilted_neg_sq`). This gives a closed form for the mean of
`|Y|` weighted by a Gaussian density of `X`
(`ProbabilityTheory.HasGaussianLaw.lintegral_abs_mul_gaussianPDF`), the integrand of the Kac–Rice
formula for the zeros of a Gaussian function on the line.

## Main results

* `ProbabilityTheory.HasGaussianLaw.integral_exp`: `E[exp X] = exp (E X + Var X / 2)`.
* `ProbabilityTheory.HasGaussianLaw.hasLaw_tilted`: the law of `X` under the tilt by `Y`.
* `ProbabilityTheory.HasGaussianLaw.hasLaw_tilted_neg_sq`: the law of `Y` under the tilt by
  `-X² / (2v)`.
* `ProbabilityTheory.HasGaussianLaw.lintegral_abs_mul_gaussianPDF`: the mean of `|Y|` weighted by a
  Gaussian density of `X`.
* `ProbabilityTheory.HasGaussianLaw.lintegral_ofReal_mul_gaussianPDF`: the same for the positive
  part of `Y`.
* `ProbabilityTheory.HasGaussianLaw.tilted`: a Gaussian vector remains Gaussian under the tilt by
  a jointly Gaussian real variable.
* `ProbabilityTheory.HasGaussianLaw.map_tilted_eq_map_add_const`: the law of a Gaussian vector `X`
  under such a tilt by `ψ` is the law of `X + cov(X, ψ)`.
* `ProbabilityTheory.HasGaussianLaw.integral_tilted`,
  `ProbabilityTheory.HasGaussianLaw.variance_tilted`,
  `ProbabilityTheory.HasGaussianLaw.covariance_tilted`: the mean, the variance and the covariance of
  real Gaussian variables under such a tilt.
* `ProbabilityTheory.HasGaussianLaw.tilted_eq_withDensity`: the density of the tilt by a real
  Gaussian variable.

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
is centred Gaussian with variance `Var Y - cov(X, Y)² / (v + Var X)`, which is nonnegative by
`TauCeti.variance_sub_sq_covariance_div_nonneg`. This is the conditional law of `Y` given
`X + η = 0`, for an independent `η` of law `N(0, v)`. -/
theorem hasLaw_tilted_neg_sq (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : P[X] = 0) (hY : P[Y] = 0) {v : ℝ} (hv : 0 < v) :
    HasLaw Y (gaussianReal 0 (Var[Y; P] - cov[X, Y; P] ^ 2 / (v + Var[X; P])).toNNReal)
      (P.tilted fun ω ↦ -X ω ^ 2 / (2 * v)) := by
  have := h.isProbabilityMeasure
  have _ := variance_nonneg X P
  have hYm : AEMeasurable Y (P.tilted fun ω ↦ -X ω ^ 2 / (2 * v)) :=
    h.snd.aemeasurable.mono_ac (tilted_absolutelyContinuous P _)
  have hτ := TauCeti.variance_sub_sq_covariance_div_nonneg h.fst.memLp_two
    h.snd.memLp_two hv.le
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
  have hτ : 0 ≤ τ := TauCeti.variance_sub_sq_covariance_div_nonneg h.fst.memLp_two
    h.snd.memLp_two hv'.le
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

/-- **The mean of the positive part of `Y` weighted by a Gaussian density of `X`.** If `(X, Y)` is
a centred jointly Gaussian pair, `v ≠ 0` and `p` is the density of `N(0, v)`, then `E[Y⁺ p(X)]` is
half of `E[|Y| p(X)]`, that is,
`E[Y⁺ p(X)] = ((v + Var X) Var Y - cov(X, Y)²)^(1/2) / (2 π (v + Var X))`. -/
theorem lintegral_ofReal_mul_gaussianPDF (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX : P[X] = 0) (hY : P[Y] = 0) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ ω, ENNReal.ofReal (Y ω) * gaussianPDF 0 v (X ω) ∂P =
      ENNReal.ofReal (√((v + Var[X; P]) * Var[Y; P] - cov[X, Y; P] ^ 2) /
        (2 * π * (v + Var[X; P]))) := by
  have := h.isGaussian_map
  have hmean : ∫ z, z ∂P.map (fun ω ↦ (X ω, Y ω)) = 0 := by
    rw [integral_map h.aemeasurable (by fun_prop), integral_pair h.fst.integrable h.snd.integrable,
      hX, hY, Prod.mk_zero_zero]
  have hW : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal z.2 * gaussianPDF 0 v z.1 := by fun_prop
  -- `(X, Y)` and `(-X, -Y)` have the same law, and `p` is even.
  have hd : IdentDistrib (fun ω ↦ -(X ω, Y ω)) (fun ω ↦ (X ω, Y ω)) P P := by
    refine ⟨h.fun_neg.aemeasurable, h.aemeasurable, ?_⟩
    rw [← IsGaussian.map_neg_eq_self _ hmean,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable, Function.comp_def]
  have hsymm : ∫⁻ ω, ENNReal.ofReal (-Y ω) * gaussianPDF 0 v (X ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Y ω) * gaussianPDF 0 v (X ω) ∂P := by
    simpa [Function.comp_def, gaussianPDF, TauCeti.Probability.gaussianPDFReal_zero_neg] using
      (hd.comp hW).lintegral_eq
  have habs (y : ℝ) : ENNReal.ofReal |y| = ENNReal.ofReal y + ENNReal.ofReal (-y) := by
    rcases le_total 0 y with hy | hy
    · simp [abs_of_nonneg hy, ENNReal.ofReal_of_nonpos (neg_nonpos.2 hy)]
    · simp [abs_of_nonpos hy, ENNReal.ofReal_of_nonpos hy]
  have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (Y ω) * gaussianPDF 0 v (X ω)) P :=
    hW.comp_aemeasurable h.aemeasurable
  have htwo := h.lintegral_abs_mul_gaussianPDF hX hY hv
  simp only [habs, add_mul (ENNReal.ofReal _)] at htwo
  rw [lintegral_add_left' hm, hsymm, ← mul_two] at htwo
  rw [mul_assoc 2 π, div_mul_eq_div_div_swap, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_ofNat]
  exact (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2 ((mul_comm _ _).trans htwo)

end ProbabilityTheory.HasGaussianLaw

namespace ProbabilityTheory.HasGaussianLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Exponential tilting preserves Gaussian vectors.** If `(X, ψ)` is jointly Gaussian under `P`,
then `X` is Gaussian under the probability measure with density `exp ψ / E[exp ψ]`. -/
theorem tilted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {X : Ω → E} {ψ : Ω → ℝ} (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) :
    HasGaussianLaw X (P.tilted ψ) := by
  have hX : AEMeasurable X (P.tilted ψ) :=
    h.fst.aemeasurable.mono_ac (tilted_absolutelyContinuous P ψ)
  refine ⟨hX, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  -- Every continuous linear form of `X` is jointly Gaussian with `ψ`.
  have hL : HasGaussianLaw (L ∘ X) (P.tilted ψ) :=
    (h.map_fun (L.prodMap (ContinuousLinearMap.id ℝ ℝ))).hasLaw_tilted.hasGaussianLaw
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX]
  exact hL.isGaussian_map

/-- **Exponential tilting translates Gaussian vectors.** Let `(X, ψ)` be jointly Gaussian under `P`,
with `X` in a separable normed space, and let `τ` be the covariance of `X` and `ψ`:
`cov(L X, ψ) = L τ` for every continuous linear form `L`. Then the law of `X` under the probability
measure with density `exp ψ / E[exp ψ]` is the law of `X + τ` under `P`. -/
theorem map_tilted_eq_map_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : Ω → E} {ψ : Ω → ℝ}
    (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) {τ : E}
    (hτ : ∀ L : StrongDual ℝ E, cov[fun ω ↦ L (X ω), ψ; P] = L τ) :
    (P.tilted ψ).map X = P.map fun ω ↦ X ω + τ := by
  have := h.isProbabilityMeasure
  have hX := h.fst.aemeasurable
  have := (h.tilted).isGaussian_map
  refine Measure.ext_of_map_dual fun L ↦ ?_
  have hL : HasGaussianLaw (fun ω ↦ (L (X ω), ψ ω)) P :=
    h.map_fun (L.prodMap (ContinuousLinearMap.id ℝ ℝ))
  have hadd : L ∘ (fun ω ↦ X ω + τ) = (· + L τ) ∘ fun ω ↦ L (X ω) := by
    ext ω
    simp
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.tilted.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.add_const τ), hadd,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hL.fst.aemeasurable,
    hL.fst.map_eq_gaussianReal, gaussianReal_map_add_const, ← hτ L]
  exact hL.hasLaw_tilted.map_eq

variable {X Y ψ : Ω → ℝ}

/-- If `(X, ψ)` is jointly Gaussian under `P`, then `X` has mean `E X + cov(X, ψ)` under the
probability measure with density `exp ψ / E[exp ψ]`. -/
theorem integral_tilted (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) :
    (P.tilted ψ)[X] = P[X] + cov[X, ψ; P] :=
  h.hasLaw_tilted.integral_gaussianReal

/-- If `(X, ψ)` is jointly Gaussian under `P`, then `X` has the same variance under `P` and under
the probability measure with density `exp ψ / E[exp ψ]`. -/
theorem variance_tilted (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) :
    Var[X; P.tilted ψ] = Var[X; P] := by
  rw [h.hasLaw_tilted.variance_gaussianReal, coe_toNNReal _ (variance_nonneg X P)]

/-- If `((X, Y), ψ)` is jointly Gaussian under `P`, then `X` and `Y` have the same covariance under
`P` and under the probability measure with density `exp ψ / E[exp ψ]`. -/
theorem covariance_tilted (h : HasGaussianLaw (fun ω ↦ ((X ω, Y ω), ψ ω)) P) :
    cov[X, Y; P.tilted ψ] = cov[X, Y; P] := by
  have := h.isProbabilityMeasure
  have := h.tilted.isProbabilityMeasure
  have hL (L : ℝ × ℝ →L[ℝ] ℝ) : HasGaussianLaw (fun ω ↦ (L (X ω, Y ω), ψ ω)) P :=
    h.map_fun (L.prodMap (ContinuousLinearMap.id ℝ ℝ))
  have hX : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P := hL (.fst ℝ ℝ ℝ)
  have hY : HasGaussianLaw (fun ω ↦ (Y ω, ψ ω)) P := hL (.snd ℝ ℝ ℝ)
  have hXY : HasGaussianLaw (fun ω ↦ ((X + Y) ω, ψ ω)) P := hL (.fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ)
  -- The covariance is a combination of the variances of `X`, `Y` and `X + Y`.
  have h₁ := variance_add hX.tilted.memLp_two hY.tilted.memLp_two
  have h₂ := variance_add hX.fst.memLp_two hY.fst.memLp_two
  rw [hXY.variance_tilted, hX.variance_tilted, hY.variance_tilted] at h₁
  linarith

/-- For a real Gaussian variable `ψ`, the tilt of `P` by `ψ` has density
`exp ψ / exp (E ψ + Var ψ / 2)` with respect to `P`. -/
theorem tilted_eq_withDensity (h : HasGaussianLaw ψ P) :
    P.tilted ψ = P.withDensity fun ω ↦
      ENNReal.ofReal (exp (ψ ω) / exp (P[ψ] + Var[ψ; P] / 2)) := by
  rw [Measure.tilted, h.integral_exp]

end ProbabilityTheory.HasGaussianLaw
