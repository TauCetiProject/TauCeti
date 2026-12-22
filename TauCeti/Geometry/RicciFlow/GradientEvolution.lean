/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.RicciFlow.ConnectionVariation
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Gradient-energy evolution under Ricci flow

When the metric velocity is minus twice the Ricci tensor, the squared gradient norm evolves
by twice the differential of the time derivative on the gradient plus twice Ricci on the
gradient pair.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 9.33.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞] {f : ℝ → M → ℝ} {t : ℝ}

/-- The Ricci-flow equation at `(t, x)` gives the derivative of the squared gradient norm.
The two metric families need only agree for times near `t`. -/
theorem hasDerivAt_gradientNormSq_of_ricciFlow (x : M)
    (hr : ∀ᶠ s in 𝓝 t, g.metric s = (r s).toNondegenerateMetric)
    (hflow : ∀ (u v : TangentSpace I x),
      HasDerivAt (fun s ↦ g (s, x) u v) (-2 * cov.ricciTensor x u v) t)
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry f) (t, x)) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    let v := mgradient I (f t) x
    HasDerivAt (fun s ↦ (r s).gradientNormSq (f s) x)
      (2 * mvfderiv I (fun y ↦ deriv (fun s ↦ f s y) t) x v +
        2 * cov.ricciTensor x v v) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  let v := mgradient I (f t) x
  let RicForm : LinearMap.BilinForm ℝ E := cov.ricciTensor x
  let Ric : E →L[ℝ] E →L[ℝ] ℝ := RicForm.toContinuousBilinearMap
  have hRic (u w : E) : ((-2 : ℝ) • Ric) u w = -2 * RicForm u w := by
    simp only [Ric, _root_.smul_apply, LinearMap.toContinuousBilinearMap_apply, smul_eq_mul]
  have hn := hasDerivAt_gradientNormSq (g := r)
    (h := (-2 : ℝ) • Ric) (x := x) (t := t)
    (fun u w ↦ by
      refine (g.hasDerivAt_metric_apply_apply_of_ricciFlow x u w (hflow u w)).congr_of_eventuallyEq
        (hr.mono fun s hs ↦ ?_)
      -- Evaluate the metric curves before identifying their slices.
      change (r s).inner x u w = g.metric s x u w
      rw [hs, ContMDiffRiemannianMetric.toNondegenerateMetric_apply]) hf
  refine hn.congr_deriv ?_
  -- The tangent vector is also a vector of the model space.
  let v₀ : E := v
  change 2 * mvfderiv I _ x v - ((-2 : ℝ) • Ric) v₀ v₀ = _
  have hEval : ((-2 : ℝ) • Ric) v₀ v₀ = -2 * cov.ricciTensor x v v := hRic v₀ v₀
  rw [hEval]
  ring

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
