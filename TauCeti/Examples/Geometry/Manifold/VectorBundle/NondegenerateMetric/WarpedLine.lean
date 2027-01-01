/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Sectional
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.WarpedProd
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

/-- The metric `c dt²` pairs two tangent vectors to `c` times their product. -/
theorem lineMetric_apply {c : ℝ} (hc : c ≠ 0) (t : ℝ) (v w : TangentSpace 𝓘(ℝ) t) :
    lineMetric c hc t v w = (c • ContinuousLinearMap.mul ℝ ℝ) v w :=
  const_apply ..

private theorem lineMetric_apply_self_ne_zero {c : ℝ} (hc : c ≠ 0) (t : ℝ)
    {v : TangentSpace 𝓘(ℝ) t} (hv : v ≠ 0) : lineMetric c hc t v v ≠ 0 := by
  have hv' : (v : ℝ) ≠ 0 := hv
  rw [lineMetric_apply]
  exact mul_ne_zero hc (mul_ne_zero hv' hv')

/-- The gradient of `a` for `c dt²` is `a' / c`. -/
private theorem gradient_lineMetric {c : ℝ} (hc : c ≠ 0) (a : ℝ → ℝ) :
    (lineMetric c hc).gradient a = fun t ↦ c⁻¹ * deriv a t := by
  funext t
  refine (((lineMetric c hc).eq_gradient_iff).2 fun w ↦ ?_).symm
  refine (lineMetric_apply hc t _ w).trans (Eq.trans ?_ (mvfderiv_eq_fderiv_apply a t w).symm)
  refine Eq.trans ?_ (fderiv_eq_smul_deriv (f := a) (x := t) w).symm
  have key (x y : ℝ) : (c • ContinuousLinearMap.mul ℝ ℝ) (c⁻¹ * y) x = x • y := by
    simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
    field_simp
  exact key w (deriv a t)

/-- The Hessian of `a` for `c dt²`: the covariant derivative of its gradient is `a'' / c`. -/
private theorem cov_gradient_lineMetric {c : ℝ} (hc : c ≠ 0) {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    {D : CovariantDerivative 𝓘(ℝ) ℝ (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t)}
    (hD : (lineMetric c hc).IsLeviCivitaConnection D) (t : ℝ) (u : TangentSpace 𝓘(ℝ) t) :
    D ((lineMetric c hc).gradient a) t u = (c⁻¹ * deriv (deriv a) t) • u := by
  have ha' : DifferentiableAt ℝ (deriv a) t :=
    (contDiff_succ_iff_deriv.1 (one_add_one_eq_two (R := ℕ∞ω) ▸ ha)).2.2.differentiable
      one_ne_zero t
  rw [gradient_lineMetric]
  refine (hD.isMetricCompatible.eq_fderiv_of_forall_apply_eq hD.isTorsionFree (lineMetric_apply hc)
    (ha'.const_mul c⁻¹) u).trans ?_
  refine (fderiv_eq_smul_deriv (f := fun s ↦ c⁻¹ * deriv a s) (x := t) u).trans ?_
  rw [deriv_const_mul _ ha']
  exact mul_comm _ _

/-- For `a` of class `C²` and nonzero constants `c` and `d`, the metric `c ds² + a(s)² d dy²` has a
Levi-Civita connection of class `C¹`, and its sectional curvature is `-a'' / (c a)`. -/
theorem exists_sectionalCurvature_warpedLine {a : ℝ → ℝ} (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 a)
    (ha₀ : ∀ s, a s ≠ 0) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    letI g := (lineMetric c hc).warpedProdTangentSpace a ha ha₀ (lineMetric d hd)
    ∃ (cov : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p))
      (_ : ContMDiffCovariantDerivative cov 1), g.IsLeviCivitaConnection cov ∧
        ∀ (p : ℝ × ℝ) (u : TangentSpace 𝓘(ℝ) p.1) (v : TangentSpace 𝓘(ℝ) p.2), u ≠ 0 → v ≠ 0 →
          g.sectionalCurvature cov p ((tangentSpaceProdEquiv p).symm (u, 0))
            ((tangentSpaceProdEquiv p).symm (0, v)) = -deriv (deriv a) p.1 / (c * a p.1) := by
  have hex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
      [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
      (g : ContMDiffNondegenerateMetric (I := I) (M := M) 2) :
      ∃ cov, ContMDiffCovariantDerivative cov 1 ∧ g.IsLeviCivitaConnection cov := by
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    obtain ⟨cov, hcov, hm, ht⟩ := g.exists_leviCivitaConnection (l := 1) (by simp)
      one_add_one_eq_two.le g.isStrong
    exact ⟨cov, hcov, isLeviCivitaConnection_iff_isMetricCompatible_and_isTorsionFree.2 ⟨hm, ht⟩⟩
  obtain ⟨cov, hcov, h⟩ :=
    hex ((lineMetric c hc).warpedProdTangentSpace a ha ha₀ (lineMetric d hd))
  obtain ⟨D₁, hD₁, h₁⟩ := hex (lineMetric c hc)
  obtain ⟨D₂, hD₂, h₂⟩ := hex (lineMetric d hd)
  refine ⟨cov, hcov, h, fun p u v hu hv ↦ ?_⟩
  have hu' := lineMetric_apply_self_ne_zero hc p.1 hu
  have hv' := lineMetric_apply_self_ne_zero hd p.2 hv
  have hp := ha₀ p.1
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_apply]
  simp only [warpedProdTangentSpace_apply, ContinuousLinearEquiv.apply_symm_apply,
    h.tangentSpaceProdEquiv_curvatureTensor_warpedProdTangentSpace_horizontal_vertical_vertical
      h₁ h₂ le_rfl, cov_gradient_lineMetric hc ha.contDiff h₁, map_zero, map_smul, zero_apply,
    smul_apply, smul_eq_mul, mul_zero, add_zero, zero_add]
  field_simp
  ring

/-- The metric `-dt² + a(t)² dx²`, for `a` of class `C²`, has sectional curvature `a'' / a`. -/
example {a : ℝ → ℝ} (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 a) (ha₀ : ∀ t, a t ≠ 0) :
    letI g := (lineMetric (-1) (by simp)).warpedProdTangentSpace a ha ha₀ (lineMetric 1 one_ne_zero)
    ∃ (cov : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p))
      (_ : ContMDiffCovariantDerivative cov 1), g.IsLeviCivitaConnection cov ∧
        ∀ (p : ℝ × ℝ) (u : TangentSpace 𝓘(ℝ) p.1) (v : TangentSpace 𝓘(ℝ) p.2), u ≠ 0 → v ≠ 0 →
          g.sectionalCurvature cov p ((tangentSpaceProdEquiv p).symm (u, 0))
            ((tangentSpaceProdEquiv p).symm (0, v)) = deriv (deriv a) p.1 / a p.1 := by
  simpa only [neg_one_mul, neg_div_neg_eq] using
    exists_sectionalCurvature_warpedLine ha ha₀ (c := -1) (by simp) one_ne_zero

/-- The metric `dx² - f(x)² dt²`, for `f` of class `C²`, has sectional curvature `-f'' / f`. -/
example {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 f) (hf₀ : ∀ x, f x ≠ 0) :
    letI g := (lineMetric 1 one_ne_zero).warpedProdTangentSpace f hf hf₀ (lineMetric (-1) (by simp))
    ∃ (cov : CovariantDerivative (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p))
      (_ : ContMDiffCovariantDerivative cov 1), g.IsLeviCivitaConnection cov ∧
        ∀ (p : ℝ × ℝ) (u : TangentSpace 𝓘(ℝ) p.1) (v : TangentSpace 𝓘(ℝ) p.2), u ≠ 0 → v ≠ 0 →
          g.sectionalCurvature cov p ((tangentSpaceProdEquiv p).symm (u, 0))
            ((tangentSpaceProdEquiv p).symm (0, v)) = -deriv (deriv f) p.1 / f p.1 := by
  simpa only [one_mul] using
    exists_sectionalCurvature_warpedLine hf hf₀ one_ne_zero (d := -1) (by simp)

end TauCeti.Examples
