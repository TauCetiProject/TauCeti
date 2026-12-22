/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.RicciEvolution
public import TauCeti.Geometry.RicciFlow.Scalar.Evolution
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Bilinear

/-!
# Traceless Ricci evolution with spatially constant metric forcing

For the velocity `-2 Ric + a g`, the scalar trace subtraction cancels the forcing term in
the fixed-input equation for the covariant traceless Ricci tensor. The heat operator is the
negative of the positive rough Laplacian.

## References

* P. Topping, *Lectures on the Ricci Flow*, CUP (2006), §2.5.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [∀ s, ContMDiffCovariantDerivative (cov s) ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The topology on the tangent dual makes addition continuous. -/
local instance (y : M) : ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := inferInstance

/-- For the metric equation `∂ₜ g = -2 Ric + a g` with spatially constant `a`, the
fixed-input covariant traceless Ricci tensor evolves by the negative rough Laplacian
and the displayed curvature and Ricci contractions. This includes volume normalization
when `a` is twice the average scalar curvature divided by dimension. -/
theorem hasDerivAt_tracelessRicciTensor_of_ricciFlow_add_metric
    (a : ℝ) (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ᶠ s in 𝓝 t, g.metric s = (r s).toNondegenerateMetric)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v -
      (r s).scalarCurvature x / Module.finrank ℝ E * g (s, x) u v)
      (-((cov t).bilinear.roughLaplacian (cov t)
          ((fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) -
            (fun y ↦ (r t).scalarCurvature y / Module.finrank ℝ E) •
              (fun y ↦ g.metric t y)) x) u v +
        2 * LinearMap.trace ℝ (TangentSpace I x)
          (((cov t).ricciEndomorphism (g.metric t) x).toLinearMap ∘ₗ
            TauCeti.bilinFormToEnd ((cov t).riemannCurvatureTensorMiddleSlice x u v)) -
        2 * ⟪(((cov t).ricciEndomorphism (g.metric t) x).toLinearMap ^ 2) u, v⟫ +
        2 * ((r t).scalarCurvature x / Module.finrank ℝ E) * (cov t).ricciTensor x u v -
        2 * (TauCeti.traceCLM ℝ E ((cov t).ricciEndomorphism (g.metric t) x ∘L
            (cov t).ricciEndomorphism (g.metric t) x) / Module.finrank ℝ E) * g (t, x) u v) t := by
  let d : ℝ := Module.finrank ℝ E
  let f := fun y ↦ (r t).scalarCurvature y / d
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := (r t).contMDiff_scalarCurvature.div_const d
  have hL := ContMDiffNondegenerateMetric.roughLaplacian_bilinear_sub_smul_metric
    hcov.self_of_nhds (g.metric_apply_eq_inner_of_apply_eq_inner hg)
    (cov t).contMDiff_ricciTensor hf x
  have hR := g.hasDerivAt_ricciTensor_of_ricciFlow_add_metric a hcov hg hflow x u v
  have hS := g.hasDerivAt_scalarCurvature_of_ricciFlow_add_metric
    a r hr hcov.self_of_nhds hg hflow x
  have hd := hR.sub ((hS.div_const d).mul (hflow x u v))
  have hLap := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B u v) hL
  simp only [add_apply, smul_apply, smul_eq_mul] at hLap
  refine hd.congr_deriv ?_
  rw [hLap]
  have hΔ : laplaceBeltrami I f x = laplaceBeltrami I (r t).scalarCurvature x / d := by
    have hf' : f = d⁻¹ • (r t).scalarCurvature := by
      funext y
      simp only [f, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
    rw [hf', laplaceBeltrami_smul I d⁻¹ ((r t).contMDiff_scalarCurvature.of_le (by simp))]
    exact (div_eq_inv_mul _ _).symm
  rw [hΔ]
  simp only [ricciEndomorphism_def, g.metric_apply, d]
  let L := ((cov t).bilinear.roughLaplacian (cov t)
    (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x) u v
  let A : TangentSpace I x →L[ℝ] TangentSpace I x :=
    (g (t, x)).inverse ∘L ((cov t).ricciTensor x).toContinuousBilinearMap
  let C := LinearMap.trace ℝ (TangentSpace I x)
    (A.toLinearMap ∘ₗ TauCeti.bilinFormToEnd ((cov t).riemannCurvatureTensorMiddleSlice x u v))
  let Q := ⟪(A.toLinearMap ^ 2) u, v⟫
  let A₀ : E →L[ℝ] E := A
  let T := TauCeti.traceCLM ℝ E (A₀ ∘L A₀)
  let S := (r t).scalarCurvature x
  let ΔS := laplaceBeltrami I (r t).scalarCurvature x
  let G := g (t, x) u v
  let R := (cov t).ricciTensor x u v
  -- The trace uses A₀ on E, which is definitionally the fibre TangentSpace I x of A.
  change -L + 2 * C - 2 * Q - ((ΔS + 2 * T - a * S) / d * G + S / d * (-2 * R + a * G)) =
    -(L + ΔS / d * G) + 2 * C - 2 * Q + 2 * (S / d) * R - 2 * (T / d) * G
  ring

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
