/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Affine
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Fisher information of a density

For a function `p : F → ℝ` on a real inner product space `F` with a reference measure `volume`,
the *location Fisher information* is

`J(p) = ∫⁻ y, ‖∇p(y)‖² / p(y)`,

valued in `[0, ∞]`. For a positive differentiable probability density `p`, it is the second
moment `∫ ‖∇ log p‖² p` of the score `∇ log p` of the law with density `p`; on the line it is the
Fisher information at `θ = 0` of the location family `p(· - θ)`. This is a different object from
`TauCeti.fisherInformation`, the Fisher information of a real-parameter family of laws.

The definition is meant for positive differentiable densities. On other functions the junk values
of `gradient` and of division make it meaningless: the indicator function of `[0, 1]` gets the
value `0`, although the uniform law on `[0, 1]` has infinite Fisher information in the sense of
absolutely continuous densities.

The Fisher information is the derivative of the differential entropy along the heat flow
(de Bruijn's identity), and Stam's inequality for it is the core of Stam's proof of the entropy
power inequality.

## Main definitions

* `TauCeti.locationFisherInformation p`: the Fisher information `∫⁻ ‖∇p‖² / p` of `p`.

## Main results

* `TauCeti.locationFisherInformation_const_mul`: `J(k p) = k J(p)` for `k ≥ 0`.
* `TauCeti.locationFisherInformation_comp_smul`: `J(p(a • ·)) = a² |a|⁻ⁿ J(p)` on a space of
  dimension `n` with an additive Haar measure.
* `TauCeti.integrable_gradient_of_locationFisherInformation_ne_top` and
  `TauCeti.integral_gradient_eq_zero_of_locationFisherInformation_ne_top`: for a positive
  integrable `p` with `J(p) < ∞`, the gradient `∇p` is integrable, and if `p` is differentiable
  then `∫ ∇p = 0`, that is, the score has mean zero.
* `TauCeti.lintegral_norm_smul_add_smul_gradient_sq_div`: `∫⁻ ‖p a + t ∇p‖² / p =
  ‖a‖² ∫⁻ p + t² J(p)`, the second moment `𝔼‖a + t ∇ log p‖²` of a shifted, scaled score.

## References

* A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Information and Control **2** (1959), 101–112.
* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory **57** (2011), 33–55, arXiv:0704.1751v2, equations (13) and (14), p. 8.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasureSpace F]

/-- The **location Fisher information** `J(p) = ∫⁻ ‖∇p(y)‖² / p(y) dy` of a function `p`, in
`[0, ∞]`. It is meant for positive differentiable densities, for which it is the second moment of
the score `∇ log p` (`TauCeti.locationFisherInformation_eq_lintegral_gradient_log` in
`TauCeti.InformationTheory.FisherInformation.Relative`); on other
functions the junk values of `gradient` and of division make it meaningless. -/
def locationFisherInformation (p : F → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (‖∇ p y‖ ^ 2 / p y)

/-- The defining formula of the location Fisher information. -/
theorem locationFisherInformation_def (p : F → ℝ) :
    locationFisherInformation p = ∫⁻ y, ENNReal.ofReal (‖∇ p y‖ ^ 2 / p y) :=
  (rfl)

/-- **Homogeneity of the Fisher information:** `J(k p) = k J(p)` for `k ≥ 0`. -/
theorem locationFisherInformation_const_mul {k : ℝ} (hk : 0 ≤ k) (p : F → ℝ) :
    locationFisherInformation (fun y ↦ k * p y) =
      ENNReal.ofReal k * locationFisherInformation p := by
  have hkp : (fun y ↦ k * p y) = k • p := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul]
  have hg (y : F) : ∇ (fun y ↦ k * p y) y = k • ∇ p y := by
    simp only [hkp, gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  have hint (y : F) : ENNReal.ofReal (‖∇ (fun y ↦ k * p y) y‖ ^ 2 / (k * p y)) =
      ENNReal.ofReal k * ENNReal.ofReal (‖∇ p y‖ ^ 2 / p y) := by
    rw [hg, ← ENNReal.ofReal_mul hk, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · congr 1
      field_simp
  simp_rw [locationFisherInformation_def, hint]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Dilation of the Fisher information.** On a space of dimension `n` with an additive Haar
measure, `J(p(a • ·)) = a² |a|⁻ⁿ J(p)`. For `a = 0` both sides vanish. -/
theorem locationFisherInformation_comp_smul [BorelSpace F] [FiniteDimensional ℝ F]
    [(volume : Measure F).IsAddHaarMeasure] (p : F → ℝ) (a : ℝ) :
    locationFisherInformation (fun y ↦ p (a • y)) =
      ENNReal.ofReal (a ^ 2 * |(a ^ finrank ℝ F)⁻¹|) * locationFisherInformation p := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [locationFisherInformation_def]
  have hint (y : F) : ENNReal.ofReal (‖∇ (fun y ↦ p (a • y)) y‖ ^ 2 / p (a • y)) =
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (‖∇ p (a • y)‖ ^ 2 / p (a • y)) := by
    rw [gradient_comp_smul, conj_trivial, ← ENNReal.ofReal_mul (sq_nonneg a), norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, mul_div_assoc]
  simp_rw [locationFisherInformation_def, hint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_smul volume (fun y ↦ ENNReal.ofReal (‖∇ p y‖ ^ 2 / p y)) ha,
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg a)]

/-- A finite Fisher information makes `‖∇p‖² / p` integrable. -/
theorem integrable_norm_gradient_sq_div_of_locationFisherInformation_ne_top
    [SecondCountableTopology F] [BorelSpace F] {p : F → ℝ} (hp : ∀ y, 0 < p y) (hpi : Integrable p)
    (hJ : locationFisherInformation p ≠ ∞) : Integrable fun y ↦ ‖∇ p y‖ ^ 2 / p y :=
  ⟨(((measurable_gradient p).aestronglyMeasurable.norm.pow 2).aemeasurable.div
      hpi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ by have := hp y; positivity)).2
      (lt_top_iff_ne_top.2 hJ)⟩

/-- The arithmetic–geometric mean bound `g ≤ (a + g² / a) / 2` for `a > 0`, applied below with
`a = p` and `g = ‖∇p‖`. -/
private theorem norm_le_add_sq_div_two {a g : ℝ} (ha : 0 < a) : g ≤ (a + g ^ 2 / a) / 2 := by
  have h : (a + g ^ 2 / a) / 2 = g + (a - g) ^ 2 / (2 * a) := by field_simp; ring
  rw [h]
  have : 0 ≤ (a - g) ^ 2 / (2 * a) := by positivity
  linarith

/-- **A finite Fisher information makes the gradient integrable.** If `p` is positive and
integrable and `J(p) = ∫⁻ ‖∇p‖² / p` is finite, then `∇p` is integrable, since
`‖∇p‖ ≤ (p + ‖∇p‖² / p) / 2`. -/
theorem integrable_gradient_of_locationFisherInformation_ne_top [SecondCountableTopology F]
    [BorelSpace F] {p : F → ℝ} (hp : ∀ y, 0 < p y) (hpi : Integrable p)
    (hJ : locationFisherInformation p ≠ ∞) : Integrable (∇ p) := by
  refine ((hpi.add (integrable_norm_gradient_sq_div_of_locationFisherInformation_ne_top hp hpi
    hJ)).div_const 2).mono' (measurable_gradient p).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  exact norm_le_add_sq_div_two (hp y)

/-- **The score has mean zero.** If `p` is positive, differentiable and integrable on a
finite-dimensional space with an additive Haar measure, and its Fisher information is finite,
then `∫ ∇p = 0`. Equivalently, the score `∇ log p` of the law with density `p` has mean zero. -/
theorem integral_gradient_eq_zero_of_locationFisherInformation_ne_top [FiniteDimensional ℝ F]
    [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] {p : F → ℝ} (hd : Differentiable ℝ p)
    (hp : ∀ y, 0 < p y) (hpi : Integrable p) (hJ : locationFisherInformation p ≠ ∞) :
    ∫ y, ∇ p y = 0 := by
  have hg := integrable_gradient_of_locationFisherInformation_ne_top hp hpi hJ
  refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hg fun v ↦ ?_
  -- `⟪v, ∇p y⟫ = Dp(y) v`, whose integral vanishes by integration by parts against `1`.
  have hfd (y : F) : ⟪v, ∇ p y⟫ = fderiv ℝ p y v := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
  simp only [hfd]
  exact integral_fderiv_apply_eq_zero_of_integrable hd hpi
    (by simpa only [hfd] using hg.const_inner (𝕜 := ℝ) v)

/-- Expanding `‖c b + t v‖² / c` for `c > 0`. -/
private theorem norm_smul_add_smul_sq_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 < c) (b v : E) (t : ℝ) :
    ‖c • b + t • v‖ ^ 2 / c = c * ‖b‖ ^ 2 + 2 * t * ⟪b, v⟫ + t ^ 2 * (‖v‖ ^ 2 / c) := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc, conj_trivial]
  simp only [mul_pow, sq_abs]
  field_simp

/-- If `J(p) = ∞` and `t ≠ 0`, then `∫⁻ ‖p a + t ∇p‖² / p = ∞`, since pointwise
`t² ‖∇p‖² / p ≤ 2 ‖p a + t ∇p‖² / p + 2 p ‖a‖²` and `∫ p < ∞`. -/
private theorem lintegral_norm_smul_add_smul_gradient_sq_div_eq_top {p : F → ℝ}
    (hp : ∀ y, 0 < p y) (hpi : Integrable p) (hJ : locationFisherInformation p = ∞) (a : F)
    {t : ℝ} (ht : t ≠ 0) : ∫⁻ y, ENNReal.ofReal (‖p y • a + t • ∇ p y‖ ^ 2 / p y) = ∞ := by
  by_contra hne
  have hle : ∫⁻ y, ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (‖∇ p y‖ ^ 2 / p y) ≤
      ∫⁻ y, (2 * ENNReal.ofReal (‖p y • a + t • ∇ p y‖ ^ 2 / p y) +
        2 * ENNReal.ofReal (‖a‖ ^ 2 * p y)) := by
    refine lintegral_mono fun y ↦ ?_
    have h2 := norm_smul_add_smul_sq_div (hp y) ((2 : ℝ) • a) (∇ p y) t
    have hnn : 0 ≤ ‖p y • (2 : ℝ) • a + t • ∇ p y‖ ^ 2 / p y := by have := hp y; positivity
    simp only [norm_smul, inner_smul_left, Real.norm_ofNat, conj_trivial, mul_pow] at h2
    rw [← ENNReal.ofReal_mul (sq_nonneg t), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by have := hp y; positivity) (by have := hp y; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_smul_add_smul_sq_div (hp y)]
    nlinarith
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)] at hle
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← locationFisherInformation_def, hJ,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne',
    lintegral_add_right' _ ((hpi.aemeasurable.ennreal_ofReal.const_mul _).const_mul 2),
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
  have hp1 : ∫⁻ y, ENNReal.ofReal (p y) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ (hp y).le)).1 hpi.2).ne
  exact (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hne,
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp1)⟩)
    (top_le_iff.1 hle)

/-- **Second moment of a shifted score.** For a positive, differentiable, integrable `p` on a
finite-dimensional space, `∫⁻ ‖p a + t ∇p‖² / p = ‖a‖² ∫⁻ p + t² J(p)`. For a probability
density `p` this says `𝔼‖a + t ∇ log p‖² = ‖a‖² + t² J(p)`, because the score has mean zero
(`integral_gradient_eq_zero_of_locationFisherInformation_ne_top`). -/
theorem lintegral_norm_smul_add_smul_gradient_sq_div [FiniteDimensional ℝ F] [BorelSpace F]
    [(volume : Measure F).IsAddHaarMeasure] {p : F → ℝ} (hd : Differentiable ℝ p)
    (hp : ∀ y, 0 < p y) (hpi : Integrable p) (a : F) (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal (‖p y • a + t • ∇ p y‖ ^ 2 / p y) =
      ENNReal.ofReal (‖a‖ ^ 2) * (∫⁻ y, ENNReal.ofReal (p y)) +
        ENNReal.ofReal (t ^ 2) * locationFisherInformation p := by
  have hpa : ∫⁻ y, ENNReal.ofReal (p y * ‖a‖ ^ 2) =
      ENNReal.ofReal (‖a‖ ^ 2) * ∫⁻ y, ENNReal.ofReal (p y) := by
    simp_rw [mul_comm (p _), ENNReal.ofReal_mul (sq_nonneg _)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hJt : ∫⁻ y, ENNReal.ofReal (t ^ 2 * (‖∇ p y‖ ^ 2 / p y)) =
      ENNReal.ofReal (t ^ 2) * locationFisherInformation p := by
    simp_rw [ENNReal.ofReal_mul (sq_nonneg t)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  by_cases hJ : locationFisherInformation p = ∞
  · rcases eq_or_ne t 0 with rfl | ht
    · simp only [zero_smul, add_zero, ENNReal.ofReal_zero, zero_pow two_ne_zero, zero_mul, ← hpa]
      refine lintegral_congr fun y ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp y), mul_pow, sq, mul_assoc,
        mul_div_cancel_left₀ _ (hp y).ne']
    rw [lintegral_norm_smul_add_smul_gradient_sq_div_eq_top hp hpi hJ a ht, hJ,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', add_top]
  -- With `J(p) < ∞` all terms are integrable, and the cross term `2 t ⟪a, ∫ ∇p⟫` vanishes.
  have hg := integrable_gradient_of_locationFisherInformation_ne_top hp hpi hJ
  have hgi := integrable_norm_gradient_sq_div_of_locationFisherInformation_ne_top hp hpi hJ
  have hI1 : Integrable fun y ↦ p y * ‖a‖ ^ 2 + t ^ 2 * (‖∇ p y‖ ^ 2 / p y) :=
    (hpi.mul_const _).add (hgi.const_mul _)
  have hI2 : Integrable fun y ↦ 2 * t * ⟪a, ∇ p y⟫ := (hg.const_inner (𝕜 := ℝ) a).const_mul _
  have hsplit (y : F) : ‖p y • a + t • ∇ p y‖ ^ 2 / p y =
      (p y * ‖a‖ ^ 2 + t ^ 2 * (‖∇ p y‖ ^ 2 / p y)) + 2 * t * ⟪a, ∇ p y⟫ := by
    rw [norm_smul_add_smul_sq_div (hp y)]; ring
  have hsum : (∫⁻ y, ENNReal.ofReal (p y * ‖a‖ ^ 2)) +
      ∫⁻ y, ENNReal.ofReal (t ^ 2 * (‖∇ p y‖ ^ 2 / p y)) =
        ENNReal.ofReal (∫ y, (p y * ‖a‖ ^ 2 + t ^ 2 * (‖∇ p y‖ ^ 2 / p y))) := by
    rw [← lintegral_add_left (hd.continuous.measurable.mul_const _).ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hI1 (.of_forall fun y ↦ by have := hp y; positivity)]
    refine lintegral_congr fun y ↦ (ENNReal.ofReal_add ?_ ?_).symm <;> have := hp y <;>
      positivity
  have hI : Integrable fun y ↦ ‖p y • a + t • ∇ p y‖ ^ 2 / p y := by
    simp_rw [hsplit]; exact hI1.add hI2
  rw [← hpa, ← hJt, hsum, ← ofReal_integral_eq_lintegral_ofReal hI
    (.of_forall fun y ↦ by have := hp y; positivity)]
  simp_rw [hsplit]
  rw [integral_add hI1 hI2, integral_const_mul, integral_inner hg,
    integral_gradient_eq_zero_of_locationFisherInformation_ne_top hd hp hpi hJ, inner_zero_right,
    mul_zero, add_zero]

end TauCeti
