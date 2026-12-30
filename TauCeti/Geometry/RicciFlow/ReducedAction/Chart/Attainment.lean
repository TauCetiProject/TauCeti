/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates
import TauCeti.Analysis.Calculus.Variational.QuadraticAction.Attainment
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.Action
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Attainment of reduced action on compact chart constraints

On a closed square-time interval, for a metric family smooth on the corresponding time slab,
the regularized reduced action attains its minimum among endpoint-fixed integral paths with
square-integrable chart velocities and coordinates in a compact subset of the chart target,
provided an admissible path exists. Positivity of the chart metric gives uniform coercivity on
the time interval and compact constraint.

For a convex constraint and `a < b`, `intervalIntegral.affine_primitive_mapsTo_of_convex`
provides the four admissibility facts for the explicit line segment and constant velocity.
Together with these two functions as witnesses, those facts supply the `hpath` argument.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 7.2.
* The reduced-action developments in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- On an ordered square-time interval, the regularized reduced action attains its minimum
among integral paths with square-integrable chart velocity in a compact constraint, provided
there is a competitor with the prescribed endpoints. -/
theorem exists_regularizedReducedAction_minimizer_of_isCompact
    {a b T : ℝ} (hab : a ≤ b) (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x₀).target) {J : Set ℝ}
    (htime : ∀ t ∈ Icc a b, T - t ^ 2 ∈ J)
    (hg : IsSmoothMetricFamilyOn g J)
    {p q : E} (hpath : ∃ u w : ℝ → E, MapsTo u (Icc a b) K ∧ u b = q ∧
      MemLp w 2 (volume.restrict (Icc a b)) ∧
      ∀ t ∈ Icc a b, u t = p + ∫ s in a..t, w s) :
    ∃ u w : ℝ → E, MapsTo u (Icc a b) K ∧ u a = p ∧ u b = q ∧
      MemLp w 2 (volume.restrict (Icc a b)) ∧ (∀ t ∈ Icc a b, u t = p + ∫ s in a..t, w s) ∧
      ∀ v z : ℝ → E, MapsTo v (Icc a b) K → v b = q →
        MemLp z 2 (volume.restrict (Icc a b)) →
        (∀ t ∈ Icc a b, v t = p + ∫ s in a..t, z s) →
        regularizedReducedAction I g T ((extChartAt I x₀).symm ∘ u) a b ≤
          regularizedReducedAction I g T ((extChartAt I x₀).symm ∘ v) a b := by
  let e := extChartAt I x₀
  let τ (s : ℝ) := T - s ^ 2
  let G (z : ℝ × E) := (g (τ z.1)).toNondegenerateMetric.chartMetric x₀ z.2
  let V (z : ℝ × E) := 2 * z.1 ^ 2 * (g (τ z.1)).scalarCurvature (e.symm z.2)
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.sub (contDiff_id.pow 2)
  have hgc : IsSmoothMetricFamilyOn (g ∘ τ) (Icc a b) := hg.comp hτ.contDiffOn htime
  have hG : ContinuousOn G (Icc a b ×ˢ K) :=
    (hgc.contDiffOn_chartMetric x₀).continuousOn.mono (prod_mono_right hKt)
  have hpoint : ContinuousOn (fun z : ℝ × E ↦ e.symm z.2) (Icc a b ×ˢ K) :=
    (continuousOn_extChartAt_symm x₀).comp continuousOn_snd (fun _ hz ↦ hKt hz.2)
  have hV : ContinuousOn V (Icc a b ×ˢ K) :=
    (continuousOn_const.mul (continuousOn_fst.pow 2)).mul
      ((continuousOn_scalarCurvature_Icc (g ∘ τ) hgc).comp
        (continuousOn_fst.prodMk hpoint) (fun _ hz ↦ ⟨hz.1, mem_univ _⟩))
  obtain ⟨c, hc, hcoercive⟩ := (isCompact_Icc.prod hK).exists_pos_forall_mul_norm_sq_le hG
    (fun z hz v hv ↦ (g (τ z.1)).chartMetric_pos (hKt hz.2) hv)
  obtain ⟨u, w, hua, hub, hmin⟩ := exists_isQuadraticActionMinimizerOn_of_isCompact
    hab hK hG hV hc hcoercive hpath
  refine ⟨u, w, hmin.mapsTo, hua, hub, hmin.memLp, ?_, ?_⟩
  · intro t ht
    simpa only [hua] using hmin.eq_add_integral ht
  intro v z hv hvb hz hprim
  have hva : v a = p := by
    simpa only [intervalIntegral.integral_same, add_zero] using hprim a ⟨le_rfl, hab⟩
  have hpr : ∀ t ∈ Icc a b, v t = v a + ∫ s in a..t, z s := by
    simpa only [hva] using hprim
  have hzint := hz.intervalIntegrable_of_Icc (by norm_num) hab
  have hvc := intervalIntegral.continuousOn_of_forall_eq_add_integral hab v hzint hpr
  rw [← quadraticAction_eq_regularizedReducedAction_of_integral hab x₀
    (fun _ ht ↦ hKt (hmin.mapsTo ht)) (hmin.memLp.intervalIntegrable_of_Icc (by norm_num) hab)
    (fun _ ht ↦ hmin.eq_add_integral ht),
    ← quadraticAction_eq_regularizedReducedAction_of_integral hab x₀
      (fun _ ht ↦ hKt (hv ht)) hzint hpr]
  exact hmin.quadraticAction_le hz hv (hva.trans hua.symm) (hvb.trans hub.symm) hpr
    (intervalIntegrable_quadraticDensity_of_mapsTo hab hG hV hvc hv hz)

end TauCeti.Manifold
