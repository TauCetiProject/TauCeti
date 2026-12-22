/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Floor.Ring
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Broken
public import TauCeti.Topology.PathSpace.BrokenPath

/-!
# Quantitative geodesic replacement of a path

An `L`-Lipschitz path on the unit interval can be replaced by a polygon of minimizing
geodesic segments whose total length is at most `L`. A normal radius at the sampled
vertices bounds the number of segments and confines the homotopy to that radius about the path.

The replacement uses `TauCeti.brokenPath` and its homotopy `TauCeti.straightenArcs`.
The local normal-pair interpolation extends `TauCeti.Manifold.geodesicInterpolation` and
`TauCeti.Manifold.isPathInterpolation_geodesicInterpolation` from
`TauCeti.Geometry.Manifold.Riemannian.Geodesic.Broken`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
-/

public section
noncomputable section

open Bundle Function Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal
open unitInterval (arcPoint coe_arcPoint)

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable [IsRiemannianManifold I M]

private theorem normal_straightening_mem_tube {x y : M} (α : Path x y) {n : ℕ}
    (hn : 0 < n) {r : ℝ}
    (hU : ArcsWithin (normalDomainPairs I M r) n α.toContinuousMap)
    (t s : unitInterval) :
    ∃ u : unitInterval,
      dist (straightenArcs (normalInterpolation I r) n α.toContinuousMap t s) (α u) < r := by
  have hnear {j : ℕ} (hj : j < n) (a b : unitInterval) :
      normalInterpolation I r (α (arcPoint n j 0), α (arcPoint n j a)) b ∈
        ball (α (arcPoint n j 0)) r := by
    have hp : (α (arcPoint n j 0), α (arcPoint n j a)) ∈ normalDomainPairs I M r := by
      simpa only [Path.coe_toContinuousMap] using hU j hj a
    rw [normalInterpolation_apply hp]
    obtain ⟨hpNormal, hpImage⟩ := mem_normalDomainPairs.mp hp
    have hx := hpNormal.mapsTo_radialGeodesicHomotopy
      (x := ((b : ℝ), α (arcPoint n j a))) ⟨b.property, hpImage⟩
    rw [radialGeodesicHomotopy_def, hpNormal.image_riemannianExp_ball_eq_ball subset_rfl] at hx
    exact hx
  have hmem : straightenArcs (normalInterpolation I r) n α.toContinuousMap t s ∈
      ⋃ u : unitInterval, ball (α u) r := by
    apply straightenArcs_mem hn (f := α.toContinuousMap) _ t s
    intro j hj a b
    simp only [Path.coe_toContinuousMap]
    exact mem_iUnion.mpr ⟨arcPoint n j 0, hnear hj a b⟩
  simpa only [mem_ball] using mem_iUnion.mp hmem

/-- Replace a path with Lipschitz bound `L` by `n` minimizing geodesics whenever
`L / n < r`. A normal radius `r` is required only at the starts of the sampled edges.
The total edge length is at most `L`; the homotopy fixes the sampled vertices and stays
within distance `r` of the path. -/
theorem _root_.Path.exists_geodesic_polygonal_approximation {x y : M} (α : Path x y) {L : ℝ≥0}
    (hα : LipschitzWith L α) {r : ℝ} {n : ℕ} (hn : 0 < n) (hmesh : (L : ℝ) / n < r)
    (hnormal : ∀ j : Fin n,
      IsNormalDomain I M (α (arcPoint n j 0)) (ball 0 r)) :
    ∃ (β : Path x y) (F : α.Homotopy β) (g : Fin n → ℝ → M),
      (∀ t : unitInterval, ∀ j ≤ n, F (t, arcPoint n j 0) = α (arcPoint n j 0)) ∧
      (∀ t s : unitInterval, ∃ u : unitInterval, dist (F (t, s)) (α u) < r) ∧
      (∀ j : Fin n, IsGeodesicCurveOn I (g j) (Icc 0 1) ∧
        (∀ a : unitInterval, β (arcPoint n j a) = g j a) ∧
        pathELength I (g j) 0 1 = edist (α (arcPoint n j 0)) (α (arcPoint n j 1))) ∧
      (∑ j, pathELength I (g j) 0 1) ≤ (L : ℝ≥0∞) := by
  have hρ := isPathInterpolation_normalInterpolation (I := I) (M := M) r
  have hU : ArcsWithin (normalDomainPairs I M r) n α.toContinuousMap := by
    intro j hj a
    rw [Path.coe_toContinuousMap]
    exact mem_normalDomainPairs.mpr
      ⟨hnormal ⟨j, hj⟩, (hnormal ⟨j, hj⟩).mem_image_riemannianExp_ball subset_rfl
      ((hα.dist_arcPoint_le hj a).trans_lt hmesh)⟩
  let β := α.brokenPath hρ hn hU
  let F := α.straightenArcsHomotopy hρ hn hU
  have hF (t s : unitInterval) :
      F (t, s) = straightenArcs (normalInterpolation I r) n α.toContinuousMap t s :=
    α.straightenArcsHomotopy_apply hρ hn hU t s
  let g (j : Fin n) (a : ℝ) : M :=
    let p := α (arcPoint n j 0)
    let q := α (arcPoint n j 1)
    riemannianExp I M p (a • riemannianLog I M p (ball 0 r) q)
  have hedge (j : Fin n) :
      (α (arcPoint n j 0), α (arcPoint n j 1)) ∈ normalDomainPairs I M r := by
    simpa only [Path.coe_toContinuousMap] using hU j j.isLt (1 : unitInterval)
  have hlength (j : Fin n) : pathELength I (g j) 0 1 =
      edist (α (arcPoint n j 0)) (α (arcPoint n j 1)) := by
    obtain ⟨hjNormal, hjImage⟩ := mem_normalDomainPairs.mp (hedge j)
    exact hjNormal.pathELength_riemannianExp_smul_riemannianLog_of_mem_ball subset_rfl hjImage
  have hβ (j : Fin n) (a : unitInterval) :
      β (arcPoint n j a) = normalInterpolation I r (α (arcPoint n j 0), α (arcPoint n j 1)) a :=
    calc
      _ = brokenPath (normalInterpolation I r) n α.toContinuousMap (arcPoint n j a) :=
        α.brokenPath_apply hρ hn hU _
      _ = _ := by
        simpa only [Path.coe_toContinuousMap, ← unitInterval.arcPoint_one] using
          brokenPath_arcPoint_of_arcsWithin hρ hU j.isLt a
  refine ⟨β, F, g, ?_, ?_, ?_, ?_⟩
  · intro t j hj
    rw [hF]
    rcases hj.eq_or_lt with rfl | hj'
    · rw [unitInterval.arcPoint_self_zero hn]
      exact straightenArcs_target hρ hn hU t
    · exact straightenArcs_arcPoint_zero hρ hU hj' t
  · intro t s
    rw [hF]
    exact normal_straightening_mem_tube α hn hU t s
  · intro j
    obtain ⟨hjNormal, hjImage⟩ := mem_normalDomainPairs.mp (hedge j)
    refine ⟨hjNormal.isGeodesicCurveOn_riemannianExp_smul_Icc (riemannianLog_mem hjImage),
      fun a ↦ ?_, hlength j⟩
    simpa only [g] using (hβ j a).trans (normalInterpolation_apply (hedge j) a)
  · simp_rw [hlength]
    exact hα.sum_edist_arcPoint_le n

/-- A subdivision into `⌊L / r⌋₊ + 1` minimizing edges gives a polygonal replacement
of total length at most `L`, with a vertex-fixing homotopy in the radius-`r` tube. -/
theorem _root_.Path.exists_geodesic_polygonal_approximation_natFloor {x y : M}
    (α : Path x y) {L : ℝ≥0} (hα : LipschitzWith L α) {r : ℝ} (hr : 0 < r)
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
  exact α.exists_geodesic_polygonal_approximation hα (Nat.succ_pos _)
    (div_natFloor_div_add_one_lt hr) hnormal

end TauCeti.Manifold
