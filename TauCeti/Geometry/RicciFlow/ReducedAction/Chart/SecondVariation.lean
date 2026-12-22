/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.Action
public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.SecondVariation

/-!
# Coordinate second variation of the reduced action

For a family of curves lying in a single chart, with coordinate velocities lifting
almost everywhere to their actual curve velocities, differentiation of the
square-time reduced action is given by the expanded quadratic second variation.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- The actual square-time reduced action of a family through a curve in a single chart has
second derivative equal to the expanded coordinate second-variation integral. The local
joint regularity assumptions are on the chart coefficients evaluated along the family. -/
theorem hasDerivAt_deriv_regularizedReducedAction_chart {a b T r : ℝ} (hab : a ≤ b)
    (x : M) {γ : ℝ × ℝ → M} {w : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsub : {r} ×ˢ uIcc a b ⊆ U)
    (hγ : MapsTo γ U (extChartAt I x).source)
    (hw : ContDiffOn ℝ 2 w U)
    (hG : ContDiffOn ℝ 2 (fun p ↦
      (g (T - p.2 ^ 2)).toNondegenerateMetric.chartMetric x (extChartAt I x (γ p))) U)
    (hV : ContDiffOn ℝ 2 (fun p ↦ 2 * p.2 ^ 2 *
      (g (T - p.2 ^ 2)).scalarCurvature ((extChartAt I x).symm (extChartAt I x (γ p)))) U)
    (hv : ∀ᶠ s in 𝓝 r, ∀ᵐ t ∂volume.restrict (Icc a b),
      (trivializationAt E (TangentSpace I) x).symm (γ (s, t)) (w (s, t)) =
        curveVelocity I (fun t ↦ γ (s, t)) t) :
    HasDerivAt (deriv fun s ↦ regularizedReducedAction I g T (fun t ↦ γ (s, t)) a b)
      (∫ t in a..b, quadraticSecondVariationDensity
        (fun s ↦ (g (T - t ^ 2)).toNondegenerateMetric.chartMetric x (extChartAt I x (γ (s, t))))
        (fun s ↦ w (s, t))
        (fun s ↦ 2 * t ^ 2 *
          (g (T - t ^ 2)).scalarCurvature ((extChartAt I x).symm (extChartAt I x (γ (s, t))))) r)
      r := by
  let G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    (g (T - p.1 ^ 2)).toNondegenerateMetric.chartMetric x p.2
  let V : ℝ × E → ℝ := fun p ↦ 2 * p.1 ^ 2 *
    (g (T - p.1 ^ 2)).scalarCurvature ((extChartAt I x).symm p.2)
  let q : ℝ × ℝ → E := fun p ↦ extChartAt I x (γ p)
  have hsym : ∀ p ∈ U, ∀ u v, G (p.2, q p) u v = G (p.2, q p) v u := by
    intro p hp u v
    dsimp only [G, q]
    rw [ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ (hγ hp),
      ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ (hγ hp)]
    exact ContMDiffNondegenerateMetric.apply_comm _ _ _ _
  have hd := (hasDerivAt_deriv_quadraticAction_of_symmetric hU hsub
    (G := G) (V := V) (q := q) hG hw hV hsym).2
  obtain ⟨u, v, huo, _, hu, hv', huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hU hsub
  have heq : (fun s ↦ regularizedReducedAction I g T (fun t ↦ γ (s, t)) a b) =ᶠ[𝓝 r]
      fun s ↦ quadraticAction G V (fun t ↦ q (s, t)) (fun t ↦ w (s, t)) a b := by
    filter_upwards [huo.mem_nhds (hu (mem_singleton r)), hv] with s hs hvs
    refine (quadraticAction_eq_regularizedReducedAction g hab x ?_ hvs).symm
    intro t ht
    exact hγ (huv ⟨hs, hv' (by simpa only [uIcc_of_le hab] using ht)⟩)
  exact hd.congr_of_eventuallyEq heq.deriv

end TauCeti.Manifold
