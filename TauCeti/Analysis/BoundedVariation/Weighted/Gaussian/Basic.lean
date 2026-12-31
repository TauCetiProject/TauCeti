/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The measure of the Gaussian weight

The measure `e^{−W} · volume` of the Gaussian weight `W = TauCeti.gaussianWeight E` is the standard
Gaussian measure `ProbabilityTheory.stdGaussian E`
(`TauCeti.withDensity_exp_neg_gaussianWeight`), so the Gaussian perimeter
`TauCeti.gaussianPerimeter` is the weighted perimeter of this measure. The density comes from
`TauCeti.Probability.stdGaussian_eq_withDensity_norm`.

Consequences: a set integral against `stdGaussian E` is one against `e^{−W} · volume`
(`TauCeti.setIntegral_stdGaussian_eq`); the Gaussian density `e^{−W}` is Lebesgue integrable
(`TauCeti.integrable_exp_neg_gaussianWeight`), and so is `⟪x, w⟫ e^{−W(x)}`
(`TauCeti.integrable_inner_mul_exp_neg_gaussianWeight`); the Gaussian measure of a translate `v + A`
is `∫_A e^{−⟨y, v⟩ − ‖v‖² / 2} e^{−W(y)} dy` (`TauCeti.measureReal_stdGaussian_vadd`).

The Gaussian divergence `div_γ X x = tr (DX x) − ⟪x, X x⟫` (`TauCeti.gaussianDivergence`) is the
weighted divergence of the Gaussian weight written against `stdGaussian E`
(`TauCeti.integral_gaussianDivergence_mul_eq`); it is additive in differentiable fields
(`TauCeti.gaussianDivergence_add`) and homogeneous (`TauCeti.gaussianDivergence_const_smul`).
Gaussian integration by parts: a `C¹` vector field with compact support has `∫ div_γ X dγ = 0`
(`TauCeti.integral_gaussianDivergence_eq_zero`).

On the line, `e^{−W}` is the standard normal density `φ`
(`TauCeti.Real.exp_neg_gaussianWeight`).
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The measure of the Gaussian weight is the standard Gaussian measure. -/
theorem withDensity_exp_neg_gaussianWeight :
    (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-gaussianWeight E x))) =
      ProbabilityTheory.stdGaussian E := by
  rw [Probability.stdGaussian_eq_withDensity_norm]
  congr 1 with x
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, gaussianWeight_def]
  congr 2
  ring

/-- A set integral against the standard Gaussian measure, as an integral against the density
`e^{−W}` and Lebesgue measure. The set need not be measurable. -/
theorem setIntegral_stdGaussian_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set E) (f : E → F) :
    ∫ x in s, f x ∂ProbabilityTheory.stdGaussian E =
      ∫ x in s, Real.exp (-gaussianWeight E x) • f x := by
  rw [← withDensity_exp_neg_gaussianWeight, restrict_withDensity' s,
    MeasureTheory.integral_withDensity_ofReal
      continuous_exp_neg_gaussianWeight.aemeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)]

/-- On the line, the Gaussian density `e^{−W}` is the standard normal density `φ`. -/
theorem Real.exp_neg_gaussianWeight (x : ℝ) :
    Real.exp (-gaussianWeight ℝ x) = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  rw [exp_neg_gaussianWeight_of_norm_eq (Real.norm_eq_abs x), Probability.gaussianPDFReal_zero_one]
  simp [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), neg_div]

/-- The Gaussian density `e^{−W}` is Lebesgue integrable. -/
theorem integrable_exp_neg_gaussianWeight :
    Integrable fun x : E => Real.exp (-gaussianWeight E x) :=
  MeasureTheory.integrable_of_eq_withDensity withDensity_exp_neg_gaussianWeight.symm
    continuous_exp_neg_gaussianWeight.aemeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)

/-- For every `w`, the function `x ↦ ⟪x, w⟫ e^{−W(x)}` is Lebesgue integrable: the linear form
`⟪·, w⟫` is integrable against the standard Gaussian measure. -/
theorem integrable_inner_mul_exp_neg_gaussianWeight (w : E) :
    Integrable fun x : E => ⟪x, w⟫ * Real.exp (-gaussianWeight E x) := by
  have h := ProbabilityTheory.IsGaussian.integrable_dual (ProbabilityTheory.stdGaussian E)
    (innerSL ℝ w)
  rw [← withDensity_exp_neg_gaussianWeight, MeasureTheory.integrable_withDensity_ofReal_iff
    continuous_exp_neg_gaussianWeight.aemeasurable
    (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [real_inner_comm, mul_comm]

/-- The Gaussian measure of a translate `v + A`, as an integral over `A`. -/
theorem measureReal_stdGaussian_vadd (v : E) {A : Set E} (hA : NullMeasurableSet A) :
    (ProbabilityTheory.stdGaussian E).real (v +ᵥ A) =
      ∫ y in A, Real.exp (-(⟪y, v⟫ + ‖v‖ ^ 2 / 2)) * Real.exp (-gaussianWeight E y) := by
  rw [← withDensity_exp_neg_gaussianWeight, MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ fun _ => (Real.exp_pos _).le) (hA.vadd v)
    continuous_exp_neg_gaussianWeight.aemeasurable]
  have hpre : (fun y : E => y + v) ⁻¹' (v +ᵥ A) = A := by
    ext y
    simp [Set.mem_vadd_set, add_comm]
  rw [← (measurePreserving_add_right volume v).setIntegral_preimage_emb
    (MeasurableEquiv.addRight v).measurableEmbedding, hpre]
  exact integral_congr_ae (ae_of_all _ fun y => exp_neg_gaussianWeight_add y v)

/-! ### The Gaussian divergence -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Gaussian divergence `div_γ X x = tr (DX x) − ⟪x, X x⟫` of a vector field `X`: its
divergence with respect to the standard Gaussian measure. -/
noncomputable def gaussianDivergence (X : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) - ⟪x, X x⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussianDivergence_def (X : E → E) (x : E) :
    gaussianDivergence X x = LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) - ⟪x, X x⟫ :=
  (rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Gaussian divergence of the zero field vanishes. -/
@[simp]
theorem gaussianDivergence_zero : gaussianDivergence (0 : E → E) = 0 := by
  funext x
  simp [gaussianDivergence]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Gaussian divergence of `X + Y` is the sum of those of `X` and `Y`. -/
theorem gaussianDivergence_add {X Y : E → E} {x : E} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) :
    gaussianDivergence (X + Y) x = gaussianDivergence X x + gaussianDivergence Y x := by
  simp only [gaussianDivergence, fderiv_add hX hY, ContinuousLinearMap.toLinearMap_add, map_add,
    Pi.add_apply, inner_add_right]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Gaussian divergence of `c • X` is `c` times that of `X`. -/
theorem gaussianDivergence_const_smul (X : E → E) (x : E) (c : ℝ) :
    gaussianDivergence (c • X) x = c * gaussianDivergence X x := by
  simp [gaussianDivergence, fderiv_const_smul_field, real_inner_smul_right, mul_sub]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Gaussian divergence of a `C¹` vector field is continuous. -/
theorem continuous_gaussianDivergence {X : E → E} (hX : ContDiff ℝ 1 X) :
    Continuous (gaussianDivergence X) := by
  have hT : Continuous fun x => traceCLM ℝ E (fderiv ℝ X x) :=
    (traceCLM ℝ E).continuous.comp (hX.continuous_fderiv one_ne_zero)
  simp only [traceCLM_apply] at hT
  exact hT.sub (continuous_id.inner hX.continuous)

/-- The integral of `div_γ X · u` against the standard Gaussian measure is the Lebesgue integral
of the weighted divergence `(tr DX − DW X) e^{−W}` of the Gaussian weight `W` times `u`. -/
theorem integral_gaussianDivergence_mul_eq (X : E → E) (u : E → ℝ) :
    ∫ x, gaussianDivergence X x * u x ∂ProbabilityTheory.stdGaussian E =
      ∫ x, (LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) -
        fderiv ℝ (gaussianWeight E) x (X x)) * Real.exp (-gaussianWeight E x) * u x := by
  rw [← setIntegral_univ, setIntegral_stdGaussian_eq, setIntegral_univ]
  simp only [gaussianDivergence, fderiv_gaussianWeight, innerSL_apply_apply, smul_eq_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

/-- **Gaussian integration by parts.** A `C¹` vector field `X` with compact support has
`∫ div_γ X dγ = 0`. -/
theorem integral_gaussianDivergence_eq_zero {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) :
    ∫ x, gaussianDivergence X x ∂ProbabilityTheory.stdGaussian E = 0 := by
  have h := integral_gaussianDivergence_mul_eq X 1
  simp only [Pi.one_apply, mul_one] at h
  rw [h, integral_trace_fderiv_sub_fderiv_mul_exp_neg_eq_zero contDiff_gaussianWeight hX hXc]

end TauCeti
