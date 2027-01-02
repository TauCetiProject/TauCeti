/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Sectional
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd.Sectional
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Strong
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.WarpedProd

/-!
# The sectional curvature of `C²` Lorentzian metrics on the plane

For a nowhere vanishing function `a` of class `C²` on the line, the metrics `-dt² + a(t)² dx²` and
`dx² - a(x)² dt²` on the plane are of class `C²`, and their Levi-Civita connections are
of class `C¹`. Their sectional curvatures are `a'' / a` and `-a'' / a`. The opposite
signs come from the sign of the metric on the line on which `a` is defined, so these computations
check the sign conventions for sectional curvature in indefinite signature, and they check that the
curvature is defined for connections of class `C¹`.
-/

public section

open CovariantDerivative Manifold TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold

namespace TauCeti.Examples

/-- The metric `c dt²` on the line, for a nonzero constant `c`. -/
noncomputable def lineMetric (c : ℝ) (hc : c ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ)) (M := ℝ) 2 :=
  .const (c • ContinuousLinearMap.mul ℝ ℝ) ⟨fun v w ↦ by simp [mul_comm v w]⟩
    ⟨fun v hv ↦ by simpa [hc] using hv 1, fun v hv ↦ by simpa [hc] using hv 1⟩

/-- The bilinear form of the metric `c dt²` is `c` times the multiplication of `ℝ`. -/
private theorem lineMetric_apply_eq {c : ℝ} (hc : c ≠ 0) (t : ℝ) (v w : TangentSpace 𝓘(ℝ) t) :
    lineMetric c hc t v w = (c • ContinuousLinearMap.mul ℝ ℝ) v w :=
  const_apply ..

/-- The metric `c dt²` pairs two tangent vectors to `c` times their product. -/
@[simp]
theorem lineMetric_apply {c : ℝ} (hc : c ≠ 0) (t : ℝ) (v w : TangentSpace 𝓘(ℝ) t) :
    lineMetric c hc t v w =
      c * (NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t w) := by
  rw [lineMetric_apply_eq]
  -- Read the tangent vectors in the model `ℝ` through `NormedSpace.fromTangentSpace t`. This
  -- backwards use of the `rfl` lemma `fromTangentSpace_apply` crosses the definitional equality
  -- `TangentSpace 𝓘(ℝ) t = ℝ`, since `mul_apply'` is stated for elements of `ℝ`.
  conv_lhs =>
    rw [← NormedSpace.fromTangentSpace_apply t v, ← NormedSpace.fromTangentSpace_apply t w]
  rw [smul_apply, smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]

/-- The gradient of `a` for `c dt²` is `a' / c`. -/
private theorem gradient_lineMetric {c : ℝ} (hc : c ≠ 0) (a : ℝ → ℝ) :
    (lineMetric c hc).gradient a =
      fun t ↦ (NormedSpace.fromTangentSpace t).symm (c⁻¹ * deriv a t) := by
  funext t
  refine (((lineMetric c hc).eq_gradient_iff).2 fun w ↦ ?_).symm
  -- The derivative of `a` is taken along `w` read in `ℝ`, by the definitional equality
  -- `TangentSpace 𝓘(ℝ) t = ℝ`.
  have h : fderiv ℝ a t w = NormedSpace.fromTangentSpace t w • deriv a t :=
    fderiv_eq_smul_deriv (NormedSpace.fromTangentSpace t w)
  rw [lineMetric_apply, ContinuousLinearEquiv.apply_symm_apply, mvfderiv_eq_fderiv_apply, h,
    smul_eq_mul]
  field_simp

/-- The Hessian of `a` for `c dt²`: the covariant derivative of its gradient is `a'' / c`. -/
private theorem cov_gradient_lineMetric {c : ℝ} (hc : c ≠ 0) {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    {D : CovariantDerivative 𝓘(ℝ) ℝ (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t)}
    (hD : (lineMetric c hc).IsLeviCivitaConnection D) (t : ℝ) (u : TangentSpace 𝓘(ℝ) t) :
    D ((lineMetric c hc).gradient a) t u = (c⁻¹ * deriv (deriv a) t) • u := by
  have ha' : DifferentiableAt ℝ (deriv a) t := ha.differentiable_deriv_two t
  rw [gradient_lineMetric]
  -- `D` is the Fréchet derivative of the gradient, read as a function `ℝ → ℝ` through the
  -- definitional equality `TangentSpace 𝓘(ℝ) s = ℝ`.
  have h : D (fun s ↦ (NormedSpace.fromTangentSpace s).symm (c⁻¹ * deriv a s)) t u =
      (NormedSpace.fromTangentSpace t).symm
        (fderiv ℝ (fun s ↦ c⁻¹ * deriv a s) t (NormedSpace.fromTangentSpace t u)) :=
    hD.isMetricCompatible.eq_fderiv_of_forall_apply_eq hD.isTorsionFree (lineMetric_apply_eq hc)
      (ha'.const_mul c⁻¹) u
  apply (NormedSpace.fromTangentSpace t).injective
  rw [h, ContinuousLinearEquiv.apply_symm_apply, fderiv_eq_smul_deriv, deriv_const_mul _ ha',
    map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- For `a` of class `C²` and nonzero constants `c` and `d`, every Levi-Civita connection of class
`C¹` of the metric `c ds² + a(s)² d dy²` has sectional curvature `-a'' / (c a)`. -/
theorem sectionalCurvature_warpedLine {a : ℝ → ℝ} {ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 a}
    {ha₀ : ∀ s, a s ≠ 0} {c d : ℝ} {hc : c ≠ 0} {hd : d ≠ 0}
    {cov : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
      (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p)} [ContMDiffCovariantDerivative cov 1]
    (h : ((lineMetric c hc).warpedProdTangentSpace a ha ha₀
      (lineMetric d hd)).IsLeviCivitaConnection cov)
    (p : ℝ × ℝ) {u : TangentSpace 𝓘(ℝ) p.1} {v : TangentSpace 𝓘(ℝ) p.2} (hu : u ≠ 0) (hv : v ≠ 0) :
    ((lineMetric c hc).warpedProdTangentSpace a ha ha₀ (lineMetric d hd)).sectionalCurvature cov p
      ((tangentSpaceProdEquiv p).symm (u, 0)) ((tangentSpaceProdEquiv p).symm (0, v)) =
        -deriv (deriv a) p.1 / (c * a p.1) := by
  obtain ⟨D₁, _, h₁⟩ :=
    (lineMetric c hc).exists_isLeviCivitaConnection (by simp) one_add_one_eq_two.le
  have hu' : NormedSpace.fromTangentSpace p.1 u ≠ 0 := by simpa using hu
  have hv' : NormedSpace.fromTangentSpace p.2 v ≠ 0 := by simpa using hv
  rw [h.sectionalCurvature_warpedProdTangentSpace_horizontal_vertical h₁ le_rfl p u
    (by simp [hd, hv']), cov_gradient_lineMetric hc ha.contDiff h₁]
  have hp := ha₀ p.1
  simp only [map_smul, smul_apply, lineMetric_apply, smul_eq_mul]
  field_simp

/-- For `a` of class `C²`, the metric `c ds² + a(s)² d dy²` has a Levi-Civita connection of class
`C¹`, to which `sectionalCurvature_warpedLine` applies. -/
example {a : ℝ → ℝ} (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 a) (ha₀ : ∀ s, a s ≠ 0) {c d : ℝ} (hc : c ≠ 0)
    (hd : d ≠ 0) :
    ∃ cov : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p),
      ContMDiffCovariantDerivative cov 1 ∧ ((lineMetric c hc).warpedProdTangentSpace a ha ha₀
        (lineMetric d hd)).IsLeviCivitaConnection cov :=
  exists_isLeviCivitaConnection _ (by simp) one_add_one_eq_two.le

/-- The metric `-dt² + a(t)² dx²`, for `a` of class `C²`, has sectional curvature `a'' / a`. -/
example {a : ℝ → ℝ} (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 a) (ha₀ : ∀ t, a t ≠ 0)
    {cov : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
      (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p)} [ContMDiffCovariantDerivative cov 1] :
    letI g := (lineMetric (-1) (by simp)).warpedProdTangentSpace a ha ha₀ (lineMetric 1 one_ne_zero)
    g.IsLeviCivitaConnection cov → ∀ (p : ℝ × ℝ) (u : TangentSpace 𝓘(ℝ) p.1)
      (v : TangentSpace 𝓘(ℝ) p.2), u ≠ 0 → v ≠ 0 →
        g.sectionalCurvature cov p ((tangentSpaceProdEquiv p).symm (u, 0))
          ((tangentSpaceProdEquiv p).symm (0, v)) = deriv (deriv a) p.1 / a p.1 :=
  fun h p _ _ hu hv ↦ by
    rw [sectionalCurvature_warpedLine h p hu hv, neg_one_mul, neg_div_neg_eq]

/-- The metric `dx² - f(x)² dt²`, for `f` of class `C²`, has sectional curvature `-f'' / f`. -/
example {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 f) (hf₀ : ∀ x, f x ≠ 0)
    {cov : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
      (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p)} [ContMDiffCovariantDerivative cov 1] :
    letI g := (lineMetric 1 one_ne_zero).warpedProdTangentSpace f hf hf₀ (lineMetric (-1) (by simp))
    g.IsLeviCivitaConnection cov → ∀ (p : ℝ × ℝ) (u : TangentSpace 𝓘(ℝ) p.1)
      (v : TangentSpace 𝓘(ℝ) p.2), u ≠ 0 → v ≠ 0 →
        g.sectionalCurvature cov p ((tangentSpaceProdEquiv p).symm (u, 0))
          ((tangentSpaceProdEquiv p).symm (0, v)) = -deriv (deriv f) p.1 / f p.1 :=
  fun h p _ _ hu hv ↦ by rw [sectionalCurvature_warpedLine h p hu hv, one_mul]

end TauCeti.Examples
