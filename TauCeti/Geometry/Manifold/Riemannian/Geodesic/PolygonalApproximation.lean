/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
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
  `16.
-/

public section
noncomputable section

open Bundle Function Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal
open unitInterval (arcPoint coe_arcPoint)

namespace TauCeti.Manifold

local notation "NormalPairs[" I ", " M ", " r "]" =>
  Set.ofPred (fun p : M × M ↦
    IsNormalDomain I M (Prod.fst p) (ball 0 r) ∧
      Prod.snd p ∈ riemannianExp I M (Prod.fst p) '' ball 0 r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
private theorem exists_normal_straightening {x y : M} (α : Path x y) {n : ℕ}
    (hn : 0 < n) {r : ℝ}
    (hU : ArcsWithin (NormalPairs[I, M, r]) n α.toContinuousMap) :
    ∃ (β : Path x y) (F : α.Homotopy β), ∀ t s,
      F (t, s) = straightenArcs (normalInterpolation I r) n α.toContinuousMap t s := by
  let ρ := normalInterpolation I (M := M) r
  have hρ := isPathInterpolation_normalInterpolation (I := I) (M := M) r
  let β : Path x y := {
    toFun := brokenPath ρ n α.toContinuousMap
    continuous_toFun := continuous_brokenPath hρ hn hU
    source' := (straightenArcs_one ρ n α.toContinuousMap 0).symm.trans
      ((straightenArcs_source hρ hn hU 1).trans α.source)
    target' := (straightenArcs_one ρ n α.toContinuousMap 1).symm.trans
      ((straightenArcs_target hρ hn hU 1).trans α.target) }
  let F : α.Homotopy β := {
    toFun := fun p ↦ straightenArcs ρ n α.toContinuousMap p.1 p.2
    continuous_toFun := (continuous_straightenArcs (Y := Unit) hρ hn
      (F := fun _ ↦ α.toContinuousMap) continuous_const (fun _ ↦ hU)).comp
        (by fun_prop : Continuous fun p : unitInterval × unitInterval ↦ ((), p))
    map_zero_left := straightenArcs_zero hρ hn hU
    map_one_left := straightenArcs_one ρ n α.toContinuousMap
    prop' := fun t s hs ↦ by
      rcases hs with rfl | rfl
      · exact straightenArcs_source hρ hn hU t
      · exact straightenArcs_target hρ hn hU t }
  exact ⟨β, F, fun _ _ ↦ rfl⟩

private theorem normal_straightening_mem_tube {x y : M} (α : Path x y) {n : ℕ}
    (hn : 0 < n) {r : ℝ}
    (hU : ArcsWithin (NormalPairs[I, M, r]) n α.toContinuousMap)
    (t s : unitInterval) :
    ∃ u : unitInterval,
      dist (straightenArcs (normalInterpolation I r) n α.toContinuousMap t s) (α u) < r := by
  have hnear {j : ℕ} (hj : j < n) (a b : unitInterval) :
      normalInterpolation I r (α (arcPoint n j 0), α (arcPoint n j a)) b ∈
        ball (α (arcPoint n j 0)) r := by
    have hp : (α (arcPoint n j 0), α (arcPoint n j a)) ∈ NormalPairs[I, M, r] := by
      simpa only [Path.coe_toContinuousMap] using hU j hj a
    rw [normalInterpolation_apply hp]
    have hx := hp.1.mapsTo_radialGeodesicHomotopy
      (x := ((b : ℝ), α (arcPoint n j a))) ⟨b.property, hp.2⟩
    rw [radialGeodesicHomotopy_def, hp.1.image_riemannianExp_ball_eq_ball subset_rfl] at hx
    exact hx
  have hmem : straightenArcs (normalInterpolation I r) n α.toContinuousMap t s ∈
      ⋃ u : unitInterval, ball (α u) r := by
    apply straightenArcs_mem hn (f := α.toContinuousMap) _ t s
    intro j hj a b
    simp only [Path.coe_toContinuousMap]
    exact mem_iUnion.mpr ⟨arcPoint n j 0, hnear hj a b⟩
  simpa only [mem_ball] using mem_iUnion.mp hmem

/-- Replace a path parametrized on the unit interval with Lipschitz bound `L` by a polygon
of minimizing geodesics. A normal radius `r` is required only at the starts of the
`⌊L / r⌋₊ + 1` sampled edges; there are at most `⌈L / r⌉ + 1` edges and their total length
is at most `L`. The homotopy
fixes the sampled vertices and stays within distance `r` of the path. -/
theorem _root_.Path.exists_geodesic_polygonal_approximation {x y : M} (α : Path x y) {L : ℝ≥0}
    (hα : LipschitzWith L α) {r : ℝ} (hr : 0 < r)
    (hnormal : ∀ j : Fin (⌊(L : ℝ) / r⌋₊ + 1),
      IsNormalDomain I M (α (arcPoint (⌊(L : ℝ) / r⌋₊ + 1) j 0)) (ball 0 r)) :
    ∃ n : ℕ, n = ⌊(L : ℝ) / r⌋₊ + 1 ∧ 0 < n ∧ n ≤ ⌈(L : ℝ) / r⌉₊ + 1 ∧
      ∃ (β : Path x y) (F : α.Homotopy β) (g : Fin n → ℝ → M),
        (∀ t : unitInterval, ∀ j ≤ n, F (t, arcPoint n j 0) = α (arcPoint n j 0)) ∧
        (∀ t s : unitInterval, ∃ u : unitInterval, dist (F (t, s)) (α u) < r) ∧
        (∀ j : Fin n, IsGeodesicCurveOn I (g j) (Icc 0 1) ∧
          (∀ a : unitInterval, β (arcPoint n j a) = g j a) ∧
          pathELength I (g j) 0 1 = edist (α (arcPoint n j 0)) (α (arcPoint n j 1))) ∧
        (∑ j, pathELength I (g j) 0 1) ≤ (L : ℝ≥0∞) := by
  let n := ⌊(L : ℝ) / r⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hcount : n ≤ ⌈(L : ℝ) / r⌉₊ + 1 :=
    Nat.add_le_add_right (Nat.floor_le_ceil _) 1
  have hρ := isPathInterpolation_normalInterpolation (I := I) (M := M) r
  have hU : ArcsWithin (NormalPairs[I, M, r]) n α.toContinuousMap := by
    intro j hj a
    rw [Path.coe_toContinuousMap]
    exact ⟨hnormal ⟨j, hj⟩, (hnormal ⟨j, hj⟩).mem_image_riemannianExp_ball subset_rfl
      ((hα.dist_arcPoint_le hj a).trans_lt (unitInterval.div_natFloor_div_add_one_lt hr))⟩
  obtain ⟨β, F, hF⟩ := exists_normal_straightening α hn hU
  let g (j : Fin n) (a : ℝ) : M :=
    let p := α (arcPoint n j 0)
    let q := α (arcPoint n j 1)
    riemannianExp I M p (a • riemannianLog I M p (ball 0 r) q)
  have hedge (j : Fin n) :
      (α (arcPoint n j 0), α (arcPoint n j 1)) ∈ NormalPairs[I, M, r] := by
    simpa only [Path.coe_toContinuousMap] using hU j j.isLt (1 : unitInterval)
  have hlength (j : Fin n) : pathELength I (g j) 0 1 =
      edist (α (arcPoint n j 0)) (α (arcPoint n j 1)) :=
    (hedge j).1.pathELength_riemannianExp_smul_riemannianLog_of_mem_ball subset_rfl (hedge j).2
  have hβ (j : Fin n) (a : unitInterval) :
      β (arcPoint n j a) = normalInterpolation I r (α (arcPoint n j 0), α (arcPoint n j 1)) a :=
    calc
      _ = F (1, arcPoint n j a) := (F.apply_one _).symm
      _ = brokenPath (normalInterpolation I r) n α.toContinuousMap (arcPoint n j a) :=
        (hF 1 _).trans (straightenArcs_one _ _ _ _)
      _ = _ := by
        simpa only [Path.coe_toContinuousMap, ← unitInterval.arcPoint_one] using
          brokenPath_arcPoint_of_arcsWithin hρ hU j.isLt a
  refine ⟨n, rfl, hn, hcount, β, F, g, ?_, ?_, ?_, ?_⟩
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
    refine ⟨(hedge j).1.isGeodesicCurveOn_riemannianExp_smul_Icc (riemannianLog_mem (hedge j).2),
      fun a ↦ ?_, hlength j⟩
    simpa only [g] using (hβ j a).trans (normalInterpolation_apply (hedge j) a)
  · simp_rw [hlength]
    exact hα.sum_edist_arcPoint_le n

end TauCeti.Manifold
