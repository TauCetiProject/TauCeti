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
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Module.Basic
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

The definition is meant for nonnegative differentiable densities. A zero of such a density is a
minimum, where the gradient vanishes, so the integrand is `0` there. On non-differentiable or
signed functions the junk values of `gradient` and of division make it meaningless: the indicator
function of `[0, 1]` gets the value `0`, although the uniform law on `[0, 1]` has infinite Fisher
information in the sense of absolutely continuous densities.

The Fisher information is the derivative of the differential entropy along the heat flow
(de Bruijn's identity), and Stam's inequality for it is the core of Stam's proof of the entropy
power inequality.

## Main definitions

* `TauCeti.locationFisherInformation p`: the Fisher information `∫⁻ ‖∇p‖² / p` of `p`.

## Main results

* `TauCeti.locationFisherInformation_const_mul`: `J(k p) = k J(p)` for `k ≥ 0`.
* `TauCeti.locationFisherInformation_comp_smul`: `J(p(a • ·)) = a² |a|⁻ⁿ J(p)` on a space of
  dimension `n` with an additive Haar measure.
* `TauCeti.integrable_gradient_of_locationFisherInformation_ne_top`: for a nonnegative integrable
  `p` with `J(p) < ∞`, the gradient `∇p` is integrable. With
  `Differentiable.integral_gradient_eq_zero_of_integrable`, the score of a positive differentiable
  density with `J(p) < ∞` on a finite-dimensional real inner product space, with an additive Haar
  reference measure, therefore has mean zero.
* `Differentiable.lintegral_norm_smul_add_smul_gradient_sq_div`: on a finite-dimensional space
  with an additive Haar measure, `∫⁻ ‖p a + t ∇p‖² / p = ‖a‖² ∫⁻ p + t² J(p)` for a nonnegative,
  differentiable, integrable `p`; when `p` is a positive probability density with `J(p) < ∞` this
  is the second moment `𝔼‖a + t ∇ log p‖²` of a shifted, scaled score, and when `J(p) = ∞` both
  sides are infinite unless `t = 0`.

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
`[0, ∞]`. It is meant for nonnegative differentiable densities: at a zero of such a density, a
minimum, the gradient vanishes and the integrand is `0`. For positive differentiable densities it
is the second moment of the score `∇ log p`
(`TauCeti.locationFisherInformation_eq_lintegral_gradient_log` in
`TauCeti.InformationTheory.FisherInformation.Relative`). On non-differentiable or signed functions
the junk values of `gradient` and of division make it meaningless. -/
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

/-- A finite Fisher information makes `‖∇p‖² / p` integrable, for an almost everywhere
nonnegative, almost everywhere measurable `p`. -/
theorem integrable_norm_gradient_sq_div_of_locationFisherInformation_ne_top
    [SecondCountableTopology F] [BorelSpace F] {p : F → ℝ} (hp : 0 ≤ᵐ[volume] p)
    (hpm : AEMeasurable p volume) (hJ : locationFisherInformation p ≠ ∞) :
    Integrable fun y ↦ ‖∇ p y‖ ^ 2 / p y :=
  ⟨(((measurable_gradient p).aestronglyMeasurable.norm.pow 2).aemeasurable.div
      hpm).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (hp.mono fun y hy ↦ by have : 0 ≤ p y := hy; positivity)).2
      (lt_top_iff_ne_top.2 hJ)⟩

/-- **A finite Fisher information makes the gradient integrable.** If `p` is nonnegative and
integrable and `J(p) = ∫⁻ ‖∇p‖² / p` is finite, then `∇p` is integrable, since
`‖∇p‖ ≤ (p + ‖∇p‖² / p) / 2`: where `p > 0` this is the AM–GM inequality, and at a zero of `p`,
a minimum, the gradient vanishes. -/
theorem integrable_gradient_of_locationFisherInformation_ne_top [SecondCountableTopology F]
    [BorelSpace F] {p : F → ℝ} (hp : ∀ y, 0 ≤ p y) (hpi : Integrable p)
    (hJ : locationFisherInformation p ≠ ∞) : Integrable (∇ p) := by
  refine ((hpi.add (integrable_norm_gradient_sq_div_of_locationFisherInformation_ne_top
    (.of_forall hp) hpi.aemeasurable hJ)).div_const 2).mono'
    (measurable_gradient p).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rcases (hp y).eq_or_lt with hy | hy
  -- At a zero of `p`, a minimum, the gradient vanishes.
  · simp [← hy, IsLocalMin.gradient_eq_zero (.of_forall fun z ↦ hy ▸ hp z)]
  -- `2 ‖∇p‖ ≤ p + p⁻¹ ‖∇p‖²`, the weighted AM–GM inequality with weight `p`.
  have h := two_mul_le_add_mul_sq (a := 1) (b := ‖∇ p y‖) hy
  rw [Pi.add_apply, le_div_iff₀ zero_lt_two, div_eq_inv_mul]
  linarith

omit [MeasureSpace F] in
/-- For a nonnegative `p`, pointwise
`‖p a + t ∇p‖² / p = p ‖a‖² + 2 t ⟪a, ∇p⟫ + t² ‖∇p‖² / p`. At a zero of `p` both sides vanish,
because the gradient vanishes there. -/
private theorem norm_smul_add_smul_gradient_sq_div {p : F → ℝ} (hp : ∀ y, 0 ≤ p y) (a : F)
    (t : ℝ) (y : F) : ‖p y • a + t • ∇ p y‖ ^ 2 / p y =
      p y * ‖a‖ ^ 2 + 2 * t * ⟪a, ∇ p y⟫ + t ^ 2 * (‖∇ p y‖ ^ 2 / p y) := by
  rcases (hp y).eq_or_lt with h | h
  · simp [← h, IsLocalMin.gradient_eq_zero (.of_forall fun z ↦ h ▸ hp z)]
  · exact norm_smul_add_smul_sq_div h.ne' a _ t

/-- If `J(p) = ∞` and `t ≠ 0`, then `∫⁻ ‖p a + t ∇p‖² / p = ∞`, since pointwise
`t² ‖∇p‖² / p ≤ 2 ‖p a + t ∇p‖² / p + 2 p ‖a‖²` and `∫ p < ∞`. -/
private theorem lintegral_norm_smul_add_smul_gradient_sq_div_eq_top [SecondCountableTopology F]
    [BorelSpace F] {p : F → ℝ} (hp : ∀ y, 0 ≤ p y) (hpi : Integrable p)
    (hJ : locationFisherInformation p = ∞) (a : F) {t : ℝ} (ht : t ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (‖p y • a + t • ∇ p y‖ ^ 2 / p y) = ∞ := by
  by_contra hne
  have hm : AEMeasurable p := hpi.aemeasurable
  have hgm : AEMeasurable fun y ↦ ‖∇ p y‖ ^ 2 / p y :=
    ((measurable_gradient p).aemeasurable.norm.pow_const 2).div hm
  have hf : Integrable fun y ↦ ‖p y • a + t • ∇ p y‖ ^ 2 / p y :=
    ⟨((((hm.smul_const a).add ((measurable_gradient p).aemeasurable.const_smul t)).norm.pow_const
      2).div hm).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ by have := hp y; positivity)).2
        (lt_top_iff_ne_top.2 hne)⟩
  -- `t² ‖∇p‖² / p ≤ 2 ‖p a + t ∇p‖² / p + 2 ‖a‖² p` makes `t² ‖∇p‖² / p` integrable.
  have ht2 : Integrable fun y ↦ t ^ 2 * (‖∇ p y‖ ^ 2 / p y) := by
    refine ((hf.const_mul 2).add (hpi.const_mul (2 * ‖a‖ ^ 2))).mono'
      (hgm.const_mul _).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    have := hp y
    rw [Real.norm_of_nonneg (by positivity)]
    calc t ^ 2 * (‖∇ p y‖ ^ 2 / p y) = ‖t • ∇ p y‖ ^ 2 / p y := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]
      _ ≤ 2 * (‖p y • a + t • ∇ p y‖ ^ 2 + ‖p y • a‖ ^ 2) / p y :=
          div_le_div_of_nonneg_right (by
            simpa only [add_sub_cancel_left, sub_zero] using
              norm_sub_sq_le_two_mul (p y • a + t • ∇ p y) (p y • a) 0) this
      _ = 2 * (‖p y • a + t • ∇ p y‖ ^ 2 / p y) + 2 * ‖a‖ ^ 2 * p y := by
          simp only [add_div, mul_div_assoc, norm_smul_sq_div]
          ring
  have hg := (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (pow_ne_zero 2 ht)) _).1 ht2
  exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ by have := hp y; positivity)).1
    hg.2).ne hJ

/-- **Second moment of a shifted score.** For a nonnegative, differentiable, integrable `p` on a
finite-dimensional space with an additive Haar measure,
`∫⁻ ‖p a + t ∇p‖² / p = ‖a‖² ∫⁻ p + t² J(p)`. For a positive probability density `p` with
`J(p) < ∞` this says `𝔼‖a + t ∇ log p‖² = ‖a‖² + t² J(p)`, because the score is then integrable
with mean zero (`Differentiable.integral_gradient_eq_zero_of_integrable`). If `J(p) = ∞`, both
sides are infinite unless `t = 0`. -/
theorem _root_.Differentiable.lintegral_norm_smul_add_smul_gradient_sq_div [FiniteDimensional ℝ F]
    [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] {p : F → ℝ} (hd : Differentiable ℝ p)
    (hp : ∀ y, 0 ≤ p y) (hpi : Integrable p) (a : F) (t : ℝ) :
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
    · simp only [zero_smul, add_zero, ENNReal.ofReal_zero, zero_pow two_ne_zero, zero_mul, ← hpa,
        norm_smul_sq_div]
    rw [lintegral_norm_smul_add_smul_gradient_sq_div_eq_top hp hpi hJ a ht, hJ,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', add_top]
  -- With `J(p) < ∞` all terms are integrable, and the cross term `2 t ⟪a, ∫ ∇p⟫` vanishes.
  have hg := integrable_gradient_of_locationFisherInformation_ne_top hp hpi hJ
  have hgi := integrable_norm_gradient_sq_div_of_locationFisherInformation_ne_top
    (.of_forall hp) hpi.aemeasurable hJ
  have hI1 : Integrable fun y ↦ p y * ‖a‖ ^ 2 + t ^ 2 * (‖∇ p y‖ ^ 2 / p y) :=
    (hpi.mul_const _).add (hgi.const_mul _)
  have hI2 : Integrable fun y ↦ 2 * t * ⟪a, ∇ p y⟫ := (hg.const_inner (𝕜 := ℝ) a).const_mul _
  have hsplit (y : F) : ‖p y • a + t • ∇ p y‖ ^ 2 / p y =
      (p y * ‖a‖ ^ 2 + t ^ 2 * (‖∇ p y‖ ^ 2 / p y)) + 2 * t * ⟪a, ∇ p y⟫ := by
    rw [norm_smul_add_smul_gradient_sq_div hp]; ring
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
    hd.integral_gradient_eq_zero_of_integrable hpi hg, inner_zero_right,
    mul_zero, add_zero]

end TauCeti
