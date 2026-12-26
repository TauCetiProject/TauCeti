/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Algebra.Order.Floor.Semifield
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Broken
public import TauCeti.Topology.PathSpace.BrokenPath
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Quantitative geodesic replacement of a path

Divide the unit interval into `n` equal arcs, and let `r` be a normal radius at the image under a
path of the first point of each arc. If the path stays within distance `r` of that image along each
arc, it can be replaced by the polygon of minimizing geodesic segments through the sampled points.
The homotopy fixes these points and stays within distance `r` of the path, and the total length of
the polygon is at most the variation of the path
(`Path.exists_geodesic_polygonal_approximation_of_dist_lt`).

For an `L`-Lipschitz path the arcs are short enough as soon as `L / n < r`, and the total length of
the polygon is at most `L` (`Path.exists_geodesic_polygonal_approximation`). In particular
`⌊L / r⌋₊ + 1` segments suffice (`Path.exists_geodesic_polygonal_approximation_natFloor`).

The replacement is `TauCeti.brokenPath` for the interpolation
`TauCeti.Manifold.normalInterpolation`, and the homotopy is `TauCeti.straightenArcs`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
-/

public section
noncomputable section

open Bundle Function Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal
open unitInterval (arcPoint)

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Replace a path by `n` minimizing geodesics whenever it stays, along each of the `n` equal arcs
of the unit interval, within distance `r` of the first point of the arc. A normal radius `r` is
required only at these points. The homotopy fixes them and stays within distance `r` of the
path. The total edge length is at most the variation of the path, which may be infinite. -/
theorem _root_.Path.exists_geodesic_polygonal_approximation_of_dist_lt {x y : M} (α : Path x y)
    {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hclose : ∀ j : Fin n, ∀ a, dist (α (arcPoint n j 0)) (α (arcPoint n j a)) < r)
    (hnormal : ∀ j : Fin n,
      IsNormalDomain I M (α (arcPoint n j 0)) (ball 0 r)) :
    ∃ (β : Path x y) (F : α.Homotopy β) (g : Fin n → ℝ → M),
      (∀ t : unitInterval, ∀ j ≤ n, F (t, arcPoint n j 0) = α (arcPoint n j 0)) ∧
      (∀ t s : unitInterval, ∃ u : unitInterval, dist (F (t, s)) (α u) < r) ∧
      (∀ j : Fin n, IsGeodesicCurveOn I (g j) (Icc 0 1) ∧
        (∀ a : unitInterval, β (arcPoint n j a) = g j a) ∧
        pathELength I (g j) 0 1 = edist (α (arcPoint n j 0)) (α (arcPoint n j 1))) ∧
      (∑ j, pathELength I (g j) 0 1) ≤ eVariationOn α univ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨α, .refl α, fun j ↦ j.elim0, fun _ _ _ ↦ rfl, fun _ s ↦ ⟨s, by simpa using hr⟩,
      fun j ↦ j.elim0, by simp⟩
  have hρ := isPathInterpolation_normalInterpolation (I := I) (M := M) r
  have hU : ArcsWithin (normalDomainPairs I M r) n α.toContinuousMap := by
    intro j hj a
    rw [Path.coe_toContinuousMap]
    exact mem_normalDomainPairs.mpr
      ⟨hnormal ⟨j, hj⟩,
        (hnormal ⟨j, hj⟩).mem_image_riemannianExp_ball subset_rfl (hclose ⟨j, hj⟩ a)⟩
  let β := α.brokenPath hρ hn hU
  let F := α.straightenArcsHomotopy hρ hn hU
  have hF (t s : unitInterval) :
      F (t, s) = straightenArcs (normalInterpolation I r) n α.toContinuousMap t s :=
    α.straightenArcsHomotopy_apply hρ hn hU t s
  let g (j : Fin n) (a : ℝ) : M := riemannianExp I M (α (arcPoint n j 0))
    (a • riemannianLog I M (α (arcPoint n j 0)) (ball 0 r) (α (arcPoint n j 1)))
  have hedge (j : Fin n) :
      (α (arcPoint n j 0), α (arcPoint n j 1)) ∈ normalDomainPairs I M r := by
    simpa only [Path.coe_toContinuousMap] using hU j j.isLt (1 : unitInterval)
  have hlength (j : Fin n) : pathELength I (g j) 0 1 =
      edist (α (arcPoint n j 0)) (α (arcPoint n j 1)) := by
    obtain ⟨hjNormal, hjImage⟩ := mem_normalDomainPairs.mp (hedge j)
    exact hjNormal.pathELength_riemannianExp_smul_riemannianLog_of_mem_ball subset_rfl hjImage
  have hβ (j : Fin n) (a : unitInterval) :
      β (arcPoint n j a) = normalInterpolation I r (α (arcPoint n j 0), α (arcPoint n j 1)) a := by
    simpa only [Path.coe_toContinuousMap, ← unitInterval.arcPoint_one] using
      (α.brokenPath_apply hρ hn hU _).trans (brokenPath_arcPoint_of_arcsWithin hρ hU j.isLt a)
  refine ⟨β, F, g, ?_, ?_, ?_, ?_⟩
  · intro t j hj
    rw [hF]
    rcases hj.eq_or_lt with rfl | hj'
    · rw [unitInterval.arcPoint_self_zero hn]
      exact straightenArcs_target hρ hn hU t
    · exact straightenArcs_arcPoint_zero hρ hU hj' t
  · intro t s
    rw [hF]
    exact mem_iUnion.1 (straightenArcs_mem hn (S := ⋃ u, ball (α u) r) (fun j _ a b ↦
      mem_iUnion.2 ⟨arcPoint n j 0, normalInterpolation_mem_ball hr _ b⟩) t s)
  · intro j
    obtain ⟨hjNormal, hjImage⟩ := mem_normalDomainPairs.mp (hedge j)
    refine ⟨hjNormal.isGeodesicCurveOn_riemannianExp_smul_Icc (riemannianLog_mem hjImage),
      fun a ↦ ?_, hlength j⟩
    simpa only [g] using (hβ j a).trans (normalInterpolation_apply (hedge j) a)
  · -- The edges join consecutive sampled points, so their lengths sum to at most the variation.
    calc
      _ = ∑ j ∈ Finset.range n, edist (α (arcPoint n (j + 1) 0)) (α (arcPoint n j 0)) := by
        simp only [hlength, Finset.sum_range, unitInterval.arcPoint_one, edist_comm]
      _ ≤ _ := eVariationOn.sum_le (unitInterval.monotone_arcPoint n 0) fun _ ↦ mem_univ _

/-- Replace a path with Lipschitz bound `L` by `n` minimizing geodesics whenever
`L / n < r`. A normal radius `r` is required only at the starts of the sampled edges.
The total edge length is at most `L`; the homotopy fixes the sampled vertices and stays
within distance `r` of the path. -/
theorem _root_.Path.exists_geodesic_polygonal_approximation {x y : M} (α : Path x y) {L : ℝ≥0}
    (hα : LipschitzWith L α) {r : ℝ} {n : ℕ} (hmesh : (L : ℝ) / n < r)
    (hnormal : ∀ j : Fin n,
      IsNormalDomain I M (α (arcPoint n j 0)) (ball 0 r)) :
    ∃ (β : Path x y) (F : α.Homotopy β) (g : Fin n → ℝ → M),
      (∀ t : unitInterval, ∀ j ≤ n, F (t, arcPoint n j 0) = α (arcPoint n j 0)) ∧
      (∀ t s : unitInterval, ∃ u : unitInterval, dist (F (t, s)) (α u) < r) ∧
      (∀ j : Fin n, IsGeodesicCurveOn I (g j) (Icc 0 1) ∧
        (∀ a : unitInterval, β (arcPoint n j a) = g j a) ∧
        pathELength I (g j) 0 1 = edist (α (arcPoint n j 0)) (α (arcPoint n j 1))) ∧
      (∑ j, pathELength I (g j) 0 1) ≤ (L : ℝ≥0∞) := by
  have hr : 0 < r := (by positivity : (0 : ℝ) ≤ L / n).trans_lt hmesh
  obtain ⟨β, F, g, hvertex, htube, hgeodesic, hlength⟩ :=
    α.exists_geodesic_polygonal_approximation_of_dist_lt hr
      (fun j a ↦ (hα.dist_arcPoint_le n j 0 a).trans_lt hmesh) hnormal
  exact ⟨β, F, g, hvertex, htube, hgeodesic,
    hlength.trans hα.lipschitzOnWith.eVariationOn_unitInterval_le⟩

/-- A subdivision into `⌊L / r⌋₊ + 1` minimizing edges gives a polygonal replacement
of total length at most `L`, with a vertex-fixing homotopy in the radius-`r` tube. -/
theorem _root_.Path.exists_geodesic_polygonal_approximation_natFloor {x y : M}
    (α : Path x y) {L : ℝ≥0} (hα : LipschitzWith L α) {r : ℝ}
    (hnormal : ∀ j : Fin (⌊(L : ℝ) / r⌋₊ + 1),
      IsNormalDomain I M (α (arcPoint (⌊(L : ℝ) / r⌋₊ + 1) j 0)) (ball 0 r)) :
    let n := ⌊(L : ℝ) / r⌋₊ + 1
    ∃ (β : Path x y) (F : α.Homotopy β) (g : Fin n → ℝ → M),
      (∀ t : unitInterval, ∀ j ≤ n, F (t, arcPoint n j 0) = α (arcPoint n j 0)) ∧
      (∀ t s : unitInterval, ∃ u : unitInterval, dist (F (t, s)) (α u) < r) ∧
      (∀ j : Fin n, IsGeodesicCurveOn I (g j) (Icc 0 1) ∧
        (∀ a : unitInterval, β (arcPoint n j a) = g j a) ∧
        pathELength I (g j) 0 1 = edist (α (arcPoint n j 0)) (α (arcPoint n j 1))) ∧
      (∑ j, pathELength I (g j) 0 1) ≤ (L : ℝ≥0∞) := by
  have hr : 0 < r := pos_of_mem_ball (hnormal 0).zero_mem
  exact α.exists_geodesic_polygonal_approximation hα (div_natFloor_div_add_one_lt hr) hnormal

end TauCeti.Manifold
