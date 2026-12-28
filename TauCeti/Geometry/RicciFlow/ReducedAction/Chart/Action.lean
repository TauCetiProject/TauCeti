/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ReducedPhase.SquareTime
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.ChartAction
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# The chart expression for the reduced action

On an ordered interval the quadratic chart action agrees with the intrinsic square-time
reduced action when the path lies in the chart source and the coordinate velocity lifts
almost everywhere to the curve velocity. An integral path in the chart target gives the
same identity using its interval-integrable coordinate velocity.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 7.2.
* The reduced-action developments in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- On an ordered interval `a ≤ b` and for a path in the chart source, the chart action
agrees with the intrinsic square-time reduced action if the coordinate velocity lifts
almost everywhere to the curve velocity. -/
theorem quadraticAction_eq_regularizedReducedAction {a b T : ℝ} (hab : a ≤ b)
    (x : M) {γ : ℝ → M} (hγ : MapsTo γ (Icc a b) (extChartAt I x).source)
    {v : ℝ → E}
    (hv : ∀ᵐ s ∂volume.restrict (Icc a b),
      (trivializationAt E (TangentSpace I) x).symm (γ s) (v s) = curveVelocity I γ s) :
    quadraticAction
      (fun p ↦ (g (T - p.1 ^ 2)).toNondegenerateMetric.chartMetric x p.2)
      (fun p ↦ 2 * p.1 ^ 2 * (g (T - p.1 ^ 2)).scalarCurvature ((extChartAt I x).symm p.2))
      (extChartAt I x ∘ γ) v a b =
      regularizedReducedAction I g T γ a b := by
  rw [regularizedReducedAction_eq_movingMetricAction]
  exact quadraticAction_chartMetric_eq_movingMetricAction_of_ae_lift
    (g := fun s ↦ g (T - s ^ 2)) hab x (fun s y ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature y)
    hγ v hv

/-- Near a parameter whose interval slice lies in `U`, the actual reduced action agrees
with its chart quadratic action if the coordinate velocities lift almost everywhere. -/
theorem eventuallyEq_regularizedReducedAction_quadraticAction {a b T r : ℝ} (hab : a ≤ b)
    (x : M) {γ : ℝ × ℝ → M} {w : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsub : {r} ×ˢ uIcc a b ⊆ U)
    (hγ : MapsTo γ U (extChartAt I x).source)
    (hv : ∀ᶠ s in 𝓝 r, ∀ᵐ t ∂volume.restrict (Icc a b),
      (trivializationAt E (TangentSpace I) x).symm (γ (s, t)) (w (s, t)) =
        curveVelocity I (fun t ↦ γ (s, t)) t) :
    (fun s ↦ regularizedReducedAction I g T (fun t ↦ γ (s, t)) a b) =ᶠ[𝓝 r]
      fun s ↦ quadraticAction (squareTimeChartMetric g T x)
        (fun p ↦ 2 * p.1 ^ 2 * squareTimeChartScalar g T x p)
        (fun t ↦ extChartAt I x (γ (s, t))) (fun t ↦ w (s, t)) a b := by
  have hnear : ∀ᶠ s in 𝓝 r, ∀ t ∈ uIcc a b, (s, t) ∈ U :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht ↦
      hU.mem_nhds (hsub ⟨mem_singleton r, ht⟩)
  filter_upwards [hnear, hv] with s hs hvs
  rw [show squareTimeChartMetric g T x = _ from funext (squareTimeChartMetric_apply g T x)]
  simp only [squareTimeChartScalar_apply]
  refine (quadraticAction_eq_regularizedReducedAction g hab x ?_ hvs).symm
  intro t ht
  exact hγ (hs t (uIcc_of_le hab ▸ ht))

/-- The square-time reduced action of a family in one chart is differentiable near the central
slice when its chart coefficients and velocity are jointly `C¹` and the velocity lifts to the
curve velocity almost everywhere on nearby slices. -/
theorem eventually_differentiableAt_regularizedReducedAction_chart
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b T r : ℝ} {F : ℝ × ℝ → M} {w : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (x : M) (hb : a ≤ b)
    (hU : IsOpen U) (hsub : {r} ×ˢ uIcc a b ⊆ U)
    (hchart : MapsTo F U (extChartAt I x).source)
    (hG : ContDiffOn ℝ 1 (fun z ↦ squareTimeChartMetric g T x (z.2, extChartAt I x (F z))) U)
    (hV : ContDiffOn ℝ 1 (fun z ↦
      2 * z.2 ^ 2 * squareTimeChartScalar g T x (z.2, extChartAt I x (F z))) U)
    (hw : ContDiffOn ℝ 1 w U)
    (hvel : ∀ᶠ u in 𝓝 r, ∀ᵐ t ∂volume.restrict (Icc a b),
      (trivializationAt E (TangentSpace I) x).symm (F (u, t)) (w (u, t)) =
        curveVelocity I (fun t ↦ F (u, t)) t) :
    ∀ᶠ u in 𝓝 r,
      DifferentiableAt ℝ (fun v ↦ regularizedReducedAction I g T (fun t ↦ F (v, t)) a b) u := by
  have hD := (((hG.clm_apply hw).clm_apply hw).div_const (2 : ℝ)).add hV
  have hnear : ∀ᶠ u in 𝓝 r, ∀ t ∈ uIcc a b, (u, t) ∈ U :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht ↦
      hU.mem_nhds (hsub ⟨mem_singleton r, ht⟩)
  have heq := eventuallyEq_regularizedReducedAction_quadraticAction g (T := T)
    hb x hU hsub hchart hvel
  filter_upwards [hnear, eventually_eventually_nhds.2 heq] with u hu heu
  have hsub' : {u} ×ˢ uIcc a b ⊆ U := by
    rintro ⟨v, t⟩ ⟨rfl, ht⟩
    exact hu t ht
  have hd := hasDerivAt_intervalIntegral_of_contDiffOn hU hD hsub'
  apply hd.2.differentiableAt.congr_of_eventuallyEq
  filter_upwards [heu] with v hv
  simpa only [quadraticAction_def] using hv

variable {g} [I.Boundaryless]

/-- For an integral path with interval-integrable velocity in one chart, the
quadratic action of its coordinates agrees with its intrinsic square-time reduced action. -/
theorem quadraticAction_eq_regularizedReducedAction_of_integral
    {a b T : ℝ} (hab : a ≤ b) (x₀ : M) {u w : ℝ → E}
    (hu : MapsTo u (Icc a b) (extChartAt I x₀).target)
    (hw : IntervalIntegrable w volume a b)
    (hprim : ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, w s) :
    quadraticAction
      (fun z ↦ (g (T - z.1 ^ 2)).toNondegenerateMetric.chartMetric x₀ z.2)
      (fun z ↦ 2 * z.1 ^ 2 * (g (T - z.1 ^ 2)).scalarCurvature ((extChartAt I x₀).symm z.2))
      u w a b =
      regularizedReducedAction I g T ((extChartAt I x₀).symm ∘ u) a b := by
  let e := extChartAt I x₀
  let γ := e.symm ∘ u
  have hsrc : MapsTo γ (Icc a b) e.source := fun t ht ↦ e.map_target (hu ht)
  have heq : EqOn (e ∘ γ) u (Icc a b) := fun t ht ↦ e.right_inv (hu ht)
  have hcomp (t : ℝ) (ht : t ∈ Icc a b) : (e ∘ γ) t = (e ∘ γ) a + ∫ s in a..t, w s := by
    rw [heq ht, heq (left_mem_Icc.mpr hab), hprim t ht]
  rw [regularizedReducedAction_eq_movingMetricAction]
  have heq' : EqOn (e ∘ γ) u (uIcc a b) := by simpa only [uIcc_of_le hab] using heq
  exact (quadraticAction_congr_position heq').symm.trans
    (quadraticAction_chartMetric_eq_movingMetricAction
      (g := fun s ↦ g (T - s ^ 2)) hab x₀ (fun s y ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature y)
      hsrc w hw hcomp)

end TauCeti.Manifold
