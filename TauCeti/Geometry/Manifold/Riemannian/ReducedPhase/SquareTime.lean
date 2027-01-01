/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Reduced phase at backward square time

The metric and scalar curvature in a fixed spatial chart at backward square time.
Joint continuity of each family in time and space gives continuity of its chart expression
after the square-time substitution. On compact chart regions, metric continuity also gives
uniform upper and lower quadratic bounds.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The native moving metric read in a spatial chart at backward square time. -/
def squareTimeChartMetric
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (z : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (g (T - z.1 ^ 2)).toNondegenerateMetric.chartMetric x z.2

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of the square-time metric coefficients in the chosen spatial chart. -/
theorem squareTimeChartMetric_apply
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (z : ℝ × E) :
    squareTimeChartMetric g T x z =
      (g (T - z.1 ^ 2)).toNondegenerateMetric.chartMetric x z.2 :=
  (rfl)

omit [T2Space M] in
/-- The square-time chart metric is invertible on the chart target, including its boundary. -/
theorem isInvertible_squareTimeChartMetric
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (z : ℝ × E) (hz : z.2 ∈ (extChartAt I x).target) :
    (squareTimeChartMetric g T x z).IsInvertible := by
  rw [squareTimeChartMetric_apply]
  exact ContinuousLinearMap.isInvertible_of_separatingLeft
    ((g (T - z.1 ^ 2)).toNondegenerateMetric.nondegenerate_chartMetric hz).1

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Jointly continuous metric coefficients remain continuous in a spatial chart after the
square-time substitution. -/
theorem continuousOn_squareTimeChartMetric
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T b : ℝ} (p : M) (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    ContinuousOn (squareTimeChartMetric g T p) (Icc (-b) b ×ˢ (extChartAt I p).target) := by
  have htime := Real.mapsTo_sub_sq_Icc_neg_self (T := T) (b := b)
  have hcont : Continuous (fun z : ℝ × E ↦ (T - z.1 ^ 2, z.2)) := by fun_prop
  have hmaps : MapsTo (fun z : ℝ × E ↦ (T - z.1 ^ 2, z.2))
      (Icc (-b) b ×ˢ (extChartAt I p).target)
      (Icc (T - b ^ 2) T ×ˢ (extChartAt I p).target) :=
    fun z hz ↦ ⟨htime hz.1, hz.2⟩
  exact ((hg.continuousOn_chartMetric p).comp hcont.continuousOn hmaps).congr
    (fun z _ ↦ squareTimeChartMetric_apply g T p z)

omit [T2Space M] in
/-- On a compact part of the chart target, the moving square-time metric has uniform
lower and upper quadratic bounds throughout the backward slab. -/
theorem exists_squareTimeChartMetric_bounds
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T b : ℝ} (p : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I p).target)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    ∃ c > (0 : ℝ), ∃ L : ℝ, ∀ s ∈ Icc (-b) b, ∀ y ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ squareTimeChartMetric g T p (s, y) v v ∧
        |squareTimeChartMetric g T p (s, y) v v| ≤ L * ‖v‖ ^ 2 := by
  obtain ⟨c, hcpos, L, hL⟩ := hg.exists_chartMetric_bounds p isCompact_Icc hK hKt
  refine ⟨c, hcpos, L, fun s hs y hy v ↦ ?_⟩
  simpa only [squareTimeChartMetric_apply] using
    hL (T - s ^ 2) (Real.mapsTo_sub_sq_Icc_neg_self hs) y hy v

/-- The scalar curvature of the native moving metric, in the same square-time chart. -/
def squareTimeChartScalar
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (z : ℝ × E) : ℝ :=
  (g (T - z.1 ^ 2)).scalarCurvature ((extChartAt I x).symm z.2)

/-- Evaluation of the square-time scalar coefficient at the inverse chart point. -/
theorem squareTimeChartScalar_apply
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (z : ℝ × E) :
    squareTimeChartScalar g T x z =
      (g (T - z.1 ^ 2)).scalarCurvature ((extChartAt I x).symm z.2) :=
  (rfl)

/-- Jointly continuous scalar curvature remains continuous in a spatial chart after the
square-time substitution. -/
theorem continuousOn_squareTimeChartScalar
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T b : ℝ} (p : M)
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ)) :
    ContinuousOn (squareTimeChartScalar g T p) (Icc (-b) b ×ˢ (extChartAt I p).target) := by
  have htime := Real.mapsTo_sub_sq_Icc_neg_self (T := T) (b := b)
  have ht : Continuous (fun z : ℝ × E ↦ T - z.1 ^ 2) := by fun_prop
  have hx := (continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn
    (fun _ (hz : _ ∈ Icc (-b) b ×ˢ (extChartAt I p).target) ↦ hz.2)
  exact (hR.comp (ht.continuousOn.prodMk hx) (fun _ hz ↦ ⟨htime hz.1, mem_univ _⟩)).congr
    (fun z _ ↦ squareTimeChartScalar_apply g T p z)

end TauCeti.Manifold
