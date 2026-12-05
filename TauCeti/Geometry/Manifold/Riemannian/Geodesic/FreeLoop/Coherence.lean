/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Homology
public import TauCeti.Topology.Homotopy.CompactApproximation
public import TauCeti.Topology.Homotopy.Path
public import TauCeti.Topology.PathSpace.Moore.Reparametrization
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import TauCeti.Data.Fin.Basic

/-!
# Coherence of the broken-geodesic approximation of the free loop space

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r` be a radius
such that the tangent ball of radius `r` at every point is a normal domain. The closed broken
geodesics through the tuples of the distance cuts `𝓛ⁿM` form a cocone `geoⁿ : 𝓛ⁿM → 𝓛M` over
the sequence of distance cuts (`TauCeti.Manifold.cyclicDistanceCutCocone`). This file proves that
it approximates the free loop space coherently on compact sets
(`TauCeti.Manifold.isCoherentCompactApprox_cyclicDistanceCutCocone`), in the sense of
`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox`, and that so do its restrictions to a union
`S` of path components of the free loop space, such as the contractible loops `𝓛₀M`
(`TauCeti.Manifold.isCoherentCompactApprox_restrictPreimage_cyclicDistanceCutCocone`). This
controls base points: it gives the homotopy groups of the free loop space
(`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.HomotopyClass`) and its homology with
local coefficients (`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.LocalCoefficients`).

The coherence concerns the two homotopies of the approximation: at a late stage `𝓛ᵐM`, the
homotopy `G` from the broken geodesics through the samples of a loop to the loop itself, and the
homotopy `H` sliding the vertices of a tuple `q` of `𝓛ᵐM` along its broken geodesic `γ` to the
samples of `γ`, must agree over `𝓛M`: the path traced by `geoᵐ ∘ H` from `γ` must be homotopic,
with fixed end points, to the path traced by `G` at `γ`
(`TauCeti.Manifold.homotopic_map_evalAt_cyclicDistanceCutSampleBrokenGeodesicHomotopy`).

The proof reparametrizes `γ` by time maps (`TauCeti.MooreFreeLoopSpace.reparam`), the paths
`g : I → ℝ` from `0` to the length `L` of `γ`, which form a convex and hence simply connected set.

* Read on the unit interval, a tuple of times `τ₀ ≤ ⋯ ≤ τₘ` is a time map with arcs of equal
  duration, and the reparametrization of `γ` by it has the samples `γ(τⱼ)`. Along the segment of
  time maps from the vertex times of `q` to the time map `s ↦ L s`, the samples of the
  reparametrized loops are exactly the slid vertices.
* At the vertex times, `γ` is reparametrized into the closed broken geodesic through `q` with arcs
  of equal duration. Straightening its arcs only reparametrizes it, since the radial geodesic from
  a vertex to a point of its arc runs along that arc
  (`TauCeti.Manifold.geodesicInterpolation_brokenGeodesicLoop_apply`), and changing the durations
  of the arcs only reparametrizes it too. So `G` at this loop runs along reparametrizations of `γ`.
* The square of `G` along the path of reparametrized loops
  (`Path.Homotopic.map_trans_evalAt`) has these two paths of reparametrizations as one pair of
  sides, which are homotopic because the time maps are simply connected, and `geoᵐ ∘ H` and the
  path of `G` at `γ` as the other pair.

Every loop of the square is based at the first vertex `x` of `q`: the reparametrizations of `γ`
keep its base point (`TauCeti.MooreFreeLoopSpace.basepoint_reparam`), and so does the
straightening. So the square is run in the Moore loops based at `x`, and the two paths are
homotopic through based loops
(`TauCeti.Manifold.homotopic_of_toFreeLoop_eq_cyclicDistanceCutSampleBrokenGeodesicHomotopy`);
reading this homotopy in the free loop space gives the free statement. The based statement is the
one the coherence of the approximation of the based loop space needs, since a homotopy of free
loops between two paths of based loops need not keep the base point.

Over a union `S` of path components the sampling, the straightening and the vertex slide restrict
to `S` and to the parts `(geoⁿ)⁻¹(S)`, since homotopies do not leave path components
(`TauCeti.Manifold.exists_restrictPreimage_cyclicDistanceCutCocone_homotopy`). Two paths of
`S` that are homotopic in the free loop space are homotopic in `S`
(`TauCeti.homotopic_of_map_subtypeVal_homotopic_of_pathComponent_subset`), so the coherence over
`S` is the coherence over the free loop space.

## Main results

* `TauCeti.Manifold.homotopic_map_evalAt_cyclicDistanceCutSampleBrokenGeodesicHomotopy`: sliding
  the vertices and straightening the arcs agree up to homotopy.
* `TauCeti.Manifold.homotopic_of_toFreeLoop_eq_cyclicDistanceCutSampleBrokenGeodesicHomotopy`: they
  agree up to homotopy through loops based at the first vertex.
* `TauCeti.Manifold.isCoherentCompactApprox_cyclicDistanceCutCocone`,
  `TauCeti.Manifold.isCoherentCompactApprox_restrictPreimage_cyclicDistanceCutCocone`: the broken
  geodesics approximate the free loop space, and a union of its path components, coherently on
  compact sets.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2, Proposition 11.2.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §13.2, Propositions 13.2.2 and
  13.2.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open AlgebraicTopology Bundle CategoryTheory Limits Manifold Metric Set
open scoped ContDiff Manifold NNReal

noncomputable section

namespace TauCeti.Manifold

universe u w

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))

/-! ### The vertex times of a closed broken geodesic as a time map -/

section TimeMap

variable {m : ℕ} {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, δ i < r) (q : cyclicDistanceCut (X := M) δ)

include hδ in
/-- Consecutive vertices of `q` are less than `r` apart. -/
private theorem dist_val_sub_one_lt (i : Fin (m + 1)) : dist (q.val i) (q.val (i - 1)) < r :=
  (mem_cyclicDistanceCut.1 q.property i).trans_lt (hδ i)

include hδ in
/-- Consecutive vertices of `q` are less than `r` apart, read forwards. -/
private theorem dist_val_add_one_lt (i : Fin (m + 1)) : dist (q.val i) (q.val (i + 1)) < r :=
  dist_add_one_lt_of_forall_dist_sub_one_lt (dist_val_sub_one_lt hδ q) i

/-- The time `d(q 0, q 1) + ⋯ + d(q (j - 1), q j)` at which the closed broken geodesic through `q`
passes through its `j`-th vertex, the last one being `q 0` again at the length of the loop. -/
private def vertexTime (j : Fin (m + 2)) : ℝ :=
  (Fin.partialSum (fun k ↦ nnDist (q.val k) (q.val (k + 1))) j : ℝ≥0)

private theorem vertexTime_succ (i : Fin (m + 1)) :
    vertexTime q i.succ = vertexTime q i.castSucc + nnDist (q.val i) (q.val (i + 1)) := by
  rw [vertexTime, vertexTime, Fin.partialSum_succ, NNReal.coe_add]

private theorem vertexTime_zero : vertexTime q 0 = 0 := by
  simp [vertexTime]

private theorem vertexTime_last :
    vertexTime q (Fin.last (m + 1)) = (cyclicDistanceCutBrokenGeodesic hr hδ q).length := by
  rw [vertexTime, cyclicDistanceCutBrokenGeodesic_apply, length_brokenGeodesicLoop_eq_partialSum]

/-- An edge of the broken geodesic through `q` is at most its length. -/
private theorem nnDist_le_length (i : Fin (m + 1)) :
    nnDist (q.val i) (q.val (i + 1)) ≤ (cyclicDistanceCutBrokenGeodesic hr hδ q).length := by
  rw [cyclicDistanceCutBrokenGeodesic_apply, length_brokenGeodesicLoop_eq_partialSum,
    Fin.partialSum_last]
  exact Finset.single_le_sum (f := fun k ↦ nnDist (q.val k) (q.val (k + 1)))
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)

/-- If the loop through `q` has length zero, consecutive vertex times agree. -/
private theorem vertexTime_succ_of_length_eq_zero (i : Fin (m + 1))
    (h : (cyclicDistanceCutBrokenGeodesic hr hδ q).length / (m + 1) = 0) :
    vertexTime q i.castSucc = vertexTime q i.succ := by
  have hL : (cyclicDistanceCutBrokenGeodesic hr hδ q).length = 0 := by
    simpa [div_eq_zero_iff] using h
  rw [vertexTime_succ, nonpos_iff_eq_zero.1 ((nnDist_le_length hr hδ q i).trans hL.le),
    NNReal.coe_zero, add_zero]

/-- The vertex times, with arcs of equal duration, as a broken Moore path in `ℝ`. -/
private def vertexTimePath : MoorePath ℝ :=
  brokenMoorePath isPathInterpolation_segment (m + 1) (vertexTime q)
    (fun _ ↦ (cyclicDistanceCutBrokenGeodesic hr hδ q).length / (m + 1)) fun i ↦
      ⟨trivial, vertexTime_succ_of_length_eq_zero hr hδ q i⟩

private theorem length_vertexTimePath :
    (vertexTimePath hr hδ q).length = (cyclicDistanceCutBrokenGeodesic hr hδ q).length := by
  rw [vertexTimePath, length_brokenMoorePath, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]

/-- The vertex time path passes through the `j`-th vertex time at `j / (m + 1)`. -/
private theorem toUnitPath_vertexTimePath_arcPoint (j : Fin (m + 2)) :
    (vertexTimePath hr hδ q).toUnitPath (unitInterval.arcPoint (m + 1) j 0) = vertexTime q j := by
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.val_last, unitInterval.arcPoint_self_zero m.succ_pos, MoorePath.toUnitPath_one,
      vertexTimePath, target_brokenMoorePath]
  | cast i =>
    rw [MoorePath.toUnitPath_apply, length_vertexTimePath]
    have ht : (cyclicDistanceCutBrokenGeodesic hr hδ q).length *
        unitInterval.toNNReal (unitInterval.arcPoint (m + 1) (i.castSucc : ℕ) 0) =
        (i : ℕ) * ((cyclicDistanceCutBrokenGeodesic hr hδ q).length / (m + 1)) + 0 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, unitInterval.coe_toNNReal, Fin.val_castSucc,
        unitInterval.coe_arcPoint (by omega)]
      push_cast
      ring
    rw [ht, vertexTimePath, brokenMoorePath_apply_mul_add _ _ _ _ i zero_le,
      MoorePath.rescale_apply, mul_zero, zero_div, MoorePath.ofUnitPath_apply]
    simp

/-- The vertex times of the closed broken geodesic through `q`, run with arcs of equal duration on
the unit interval, as a time map of its duration. -/
private def vertexTimeMap :
    MooreFreeLoopSpace.timeMaps (cyclicDistanceCutBrokenGeodesic hr hδ q).length :=
  ⟨(vertexTimePath hr hδ q).toUnitPath, MooreFreeLoopSpace.mem_timeMaps.2 ⟨by
    rw [MoorePath.toUnitPath_zero, vertexTimePath, source_brokenMoorePath, vertexTime_zero], by
    rw [MoorePath.toUnitPath_one, vertexTimePath, target_brokenMoorePath, vertexTime_last hr hδ q]⟩⟩

private theorem coe_vertexTimeMap :
    (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) = (vertexTimePath hr hδ q).toUnitPath :=
  (rfl)

private theorem vertexTimeMap_arcPoint_zero (j : Fin (m + 2)) :
    (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) j 0) =
      vertexTime q j := by
  rw [coe_vertexTimeMap, toUnitPath_vertexTimePath_arcPoint]

/-- The broken path of the segments through the vertices of the vertex time map is itself. -/
private theorem brokenPath_vertexTimeMap :
    brokenPath (fun p : ℝ × ℝ ↦ ((Path.segment p.1 p.2).toContinuousMap)) (m + 1)
      (vertexTimeMap hr hδ q) = vertexTimeMap hr hδ q := by
  have hA : vertexTimePath hr hδ q ∈ MoorePath.arcsWithin univ (m + 1) :=
    MoorePath.mem_arcsWithin.2 fun _ _ _ ↦ trivial
  have hB := MoorePath.brokenPathMap_eq_brokenMoorePath isPathInterpolation_segment (n := m)
    ⟨vertexTimePath hr hδ q, hA⟩ (q := vertexTime q)
    (fun j ↦ (toUnitPath_vertexTimePath_arcPoint hr hδ q j).symm) fun i ↦ ⟨trivial, fun h ↦ by
      rw [length_vertexTimePath] at h
      exact vertexTime_succ_of_length_eq_zero hr hδ q i h⟩
  rw [coe_vertexTimeMap]
  funext s
  have hs := MoorePath.toUnitPath_brokenPathMap isPathInterpolation_segment m.succ_pos
    ⟨vertexTimePath hr hδ q, hA⟩ s
  rw [hB] at hs
  rw [← hs]
  congr 2
  exact brokenMoorePath_congr _ _ _ rfl (funext fun _ ↦ by rw [length_vertexTimePath])

/-- On its `i`-th arc the vertex time map runs at constant speed from the `i`-th vertex time to
the next one. -/
private theorem vertexTimeMap_arcPoint (i : Fin (m + 1)) (a : unitInterval) :
    (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) i a) =
      vertexTime q i.castSucc + a * nnDist (q.val i) (q.val (i + 1)) := by
  rw [← congrFun (brokenPath_vertexTimeMap hr hδ q),
    brokenPath_arcPoint_of_arcsWithin isPathInterpolation_segment (fun _ _ _ ↦ trivial) i.isLt a]
  have h₀ := vertexTimeMap_arcPoint_zero hr hδ q i.castSucc
  have h₁ := vertexTimeMap_arcPoint_zero hr hδ q i.succ
  rw [Fin.val_castSucc] at h₀
  rw [Fin.val_succ] at h₁
  rw [h₀, h₁, vertexTime_succ]
  simp only [coe_nnDist, Path.coe_toContinuousMap, Path.segment_apply,
    AffineMap.lineMap_apply_module, smul_eq_mul]
  ring

/-- **The arcs of the vertex time map are carried to radial geodesics.** Along the closed broken
geodesic `γ` through `q`, the segment from the `i`-th vertex time to any time of the `i`-th arc of
the vertex time map is carried to the radial geodesic between the corresponding points of `γ`. -/
private theorem geodesicInterpolation_extend_vertexTimeMap {i : ℕ} (hi : i < m + 1)
    (a : unitInterval) :
    geodesicInterpolation hr
        ((cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend
          ((vertexTimeMap hr hδ q : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) i 0)),
        (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend
          ((vertexTimeMap hr hδ q : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) i a))) =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend.comp
        ((Path.segment ((vertexTimeMap hr hδ q : C(unitInterval,
            ℝ)) (unitInterval.arcPoint (m + 1) i 0)) ((vertexTimeMap hr hδ q : C(unitInterval,
                ℝ)) (unitInterval.arcPoint (m + 1) i a))).toContinuousMap) := by
  set i' : Fin (m + 1) := ⟨i, hi⟩ with hi'
  set P := Fin.partialSum (fun k ↦ nnDist (q.val k) (q.val (k + 1))) i'.castSucc with hP
  set d := nnDist (q.val i') (q.val (i' + 1))
  have h₀ : (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) i 0) =
      ((P : ℝ≥0) : ℝ) := by
    have h := vertexTimeMap_arcPoint_zero hr hδ q i'.castSucc
    rwa [Fin.val_castSucc, hi', Fin.val_mk, vertexTime, ← hP] at h
  have hval : ∀ b : unitInterval,
      ((P : ℝ) + b * d : ℝ) = ((P + d * unitInterval.toNNReal b : ℝ≥0) : ℝ) := fun b ↦ by
    rw [NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal, mul_comm]
  have ha : (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) i a) =
      ((P + d * unitInterval.toNNReal a : ℝ≥0) : ℝ) := by
    rw [← hval]
    exact vertexTimeMap_arcPoint hr hδ q i' a
  rw [h₀, ha, MoorePath.extend_coe, MoorePath.extend_coe, cyclicDistanceCutBrokenGeodesic_apply]
  ext u
  rw [geodesicInterpolation_brokenGeodesicLoop_apply hr m q.val _ i' a u,
    ContinuousMap.comp_apply, ← cyclicDistanceCutBrokenGeodesic_apply hr hδ q]
  have hu : ((Path.segment ((P : ℝ≥0) : ℝ) ((P + d * unitInterval.toNNReal a
      : ℝ≥0) : ℝ)).toContinuousMap) u = ((P + d * unitInterval.toNNReal (u * a) : ℝ≥0) : ℝ) := by
    rw [← hval, ← hval, Set.Icc.coe_mul]
    simp only [Path.coe_toContinuousMap, Path.segment_apply, AffineMap.lineMap_apply_module,
      smul_eq_mul]
    ring
  rw [hu, MoorePath.extend_coe, cyclicDistanceCutBrokenGeodesic_apply]

/-- The closed broken geodesic through `q` is at `q i` at the `i`-th vertex time. -/
private theorem extend_vertexTime_castSucc (i : Fin (m + 1)) :
    (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend (vertexTime q i.castSucc) =
      q.val i := by
  rw [vertexTime, MoorePath.extend_coe, cyclicDistanceCutBrokenGeodesic_apply,
    brokenGeodesicLoop_apply_partialSum]

/-- The closed broken geodesic through `q` is at `q (i + 1)` at the `(i + 1)`-st vertex time, the
last one being `q 0`. -/
private theorem extend_vertexTime_succ (i : Fin (m + 1)) :
    (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend (vertexTime q i.succ) =
      q.val (i + 1) := by
  rw [vertexTime_succ, vertexTime, ← NNReal.coe_add, MoorePath.extend_coe,
    cyclicDistanceCutBrokenGeodesic_apply, brokenGeodesicLoop_apply_partialSum_add hr m q.val _ i
      le_rfl]
  have h := target_geodesicSegment hr
    ⟨(q.val i, q.val (i + 1)), dist_val_add_one_lt hδ q i⟩
  rwa [MoorePath.target_def, length_geodesicSegment] at h

/-- The closed sampled vertices of the reparametrization of `γ` by the vertex time map are the
points of `γ` at the vertex times. -/
private theorem closedSample_reparam_vertexTimeMap (j : Fin (m + 2)) :
    ((cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (vertexTimeMap hr hδ q)).closedSample
      (m + 1) j =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend (vertexTime q j) := by
  rw [MooreFreeLoopSpace.closedSample_eq_toUnitPath _ m.succ_pos,
    MooreFreeLoopSpace.toUnitPath_reparam, ContinuousMap.comp_apply,
    vertexTimeMap_arcPoint_zero]

/-! #### Straightening the arcs of the reparametrization by the vertex time map -/

/-- The straightening homotopy of the vertex time map, jointly in the time and the parameter. -/
private def straightenVertexTimeMap : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ straightenArcs (fun p : ℝ × ℝ ↦ ((Path.segment p.1 p.2).toContinuousMap)) (m + 1)
    (vertexTimeMap hr hδ q) p.1 p.2,
    (continuous_straightenArcs (Y := Unit) isPathInterpolation_segment m.succ_pos continuous_const
      fun _ _ _ _ ↦ trivial).comp (by fun_prop : Continuous fun p : unitInterval × unitInterval ↦
        ((), p.1, p.2))⟩

/-- The straightened vertex time map at time `t`, a time map. -/
private def straightenedTimeMap (t : unitInterval) :
    MooreFreeLoopSpace.timeMaps (cyclicDistanceCutBrokenGeodesic hr hδ q).length :=
  ⟨(straightenVertexTimeMap hr hδ q).curry t, MooreFreeLoopSpace.mem_timeMaps.2
    ⟨(straightenArcs_source isPathInterpolation_segment m.succ_pos (fun _ _ _ ↦ trivial) t).trans
      (MooreFreeLoopSpace.mem_timeMaps.1 (vertexTimeMap hr hδ q).property).1,
    (straightenArcs_target isPathInterpolation_segment m.succ_pos (fun _ _ _ ↦ trivial) t).trans
      (MooreFreeLoopSpace.mem_timeMaps.1 (vertexTimeMap hr hδ q).property).2⟩⟩

private theorem coe_straightenedTimeMap_apply (t s : unitInterval) :
    (straightenedTimeMap hr hδ q t : C(unitInterval, ℝ)) s =
      straightenArcs (fun p : ℝ × ℝ ↦ ((Path.segment p.1 p.2).toContinuousMap)) (m + 1)
        (vertexTimeMap hr hδ q) t s :=
  (rfl)

/-- The straightening of the vertex time map, a loop of time maps at the vertex time map. -/
private def straightenTimeMapPath : Path (vertexTimeMap hr hδ q) (vertexTimeMap hr hδ q) where
  toFun := straightenedTimeMap hr hδ q
  continuous_toFun := (straightenVertexTimeMap hr hδ q).curry.continuous.subtype_mk _
  source' := Subtype.ext <| ContinuousMap.ext fun s ↦ by
    rw [coe_straightenedTimeMap_apply,
      straightenArcs_zero isPathInterpolation_segment m.succ_pos (fun _ _ _ ↦ trivial) s]
  target' := Subtype.ext <| ContinuousMap.ext fun s ↦ by
    rw [coe_straightenedTimeMap_apply, straightenArcs_one,
      congrFun (brokenPath_vertexTimeMap hr hδ q) s]

private theorem straightenTimeMapPath_apply (t : unitInterval) :
    straightenTimeMapPath hr hδ q t = straightenedTimeMap hr hδ q t :=
  (rfl)

/-- **Straightening the reparametrization by the vertex time map** is reparametrizing by the
straightened vertex time map. -/
private theorem arcStraighteningMap_reparam_vertexTimeMap
    (hA : (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (vertexTimeMap hr hδ q) ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1)) (t : unitInterval) :
    MooreFreeLoopSpace.arcStraighteningMap (isPathInterpolation_geodesicInterpolation hr)
        m.succ_pos (t, ⟨_, hA⟩) =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (straightenedTimeMap hr hδ q t) := by
  ext1
  rw [MooreFreeLoopSpace.toMoorePath_arcStraighteningMap,
    ← MoorePath.ofUnitPath_toUnitPath_rescale_length (MoorePath.arcStraighteningMap _ _ _),
    MoorePath.length_arcStraighteningMap, MooreFreeLoopSpace.toMoorePath_reparam,
    MooreFreeLoopSpace.coe_toArcsWithin, MooreFreeLoopSpace.length_toMoorePath,
    MooreFreeLoopSpace.length_reparam]
  congr 2
  ext s
  rw [MoorePath.toUnitPath_arcStraighteningMap, MooreFreeLoopSpace.coe_toArcsWithin,
    MooreFreeLoopSpace.toUnitPath_reparam, ContinuousMap.comp_apply,
    straightenArcs_comp (ρ := fun p : ℝ × ℝ ↦ ((Path.segment p.1 p.2).toContinuousMap)) _
      m.succ_pos fun i hi a ↦ geodesicInterpolation_extend_vertexTimeMap hr hδ q hi a,
    coe_straightenedTimeMap_apply]

/-! #### Changing the durations of the arcs of the reparametrization -/

/-- The sum of the edges of `q` is the length of the closed broken geodesic through it. -/
private theorem sum_nnDist_eq_length :
    ∑ i, nnDist (q.val i) (q.val (i + 1)) = (cyclicDistanceCutBrokenGeodesic hr hδ q).length := by
  rw [cyclicDistanceCutBrokenGeodesic_apply, length_brokenGeodesicLoop_eq_partialSum,
    Fin.partialSum_last]

/-- The durations of the arcs at the time `s` of the homotopy changing the durations of the
reparametrization by the vertex time map: `(1 - s) L / (m + 1) + s d(q i, q (i + 1))`. -/
private def durationTime (s : unitInterval) (i : Fin (m + 1)) : ℝ≥0 :=
  unitInterval.toNNReal (unitInterval.symm s) *
      ((cyclicDistanceCutBrokenGeodesic hr hδ q).length / (m + 1)) +
    unitInterval.toNNReal s * nnDist (q.val i) (q.val (i + 1))

private theorem nnDist_eq_zero_of_durationTime_eq_zero {s : unitInterval} {i : Fin (m + 1)}
    (h : durationTime hr hδ q s i = 0) : nnDist (q.val i) (q.val (i + 1)) = 0 := by
  obtain ⟨h₁, h₂⟩ := add_eq_zero.1 h
  rcases mul_eq_zero.1 h₂ with hs | hd
  · -- At `s = 0` the duration is `L / (m + 1)`, which only vanishes for a loop of length zero.
    rw [unitInterval.toNNReal_symm, hs, tsub_zero, one_mul, div_eq_zero_iff] at h₁
    have hL := h₁.resolve_right (by positivity)
    exact nonpos_iff_eq_zero.1 ((nnDist_le_length hr hδ q i).trans hL.le)
  · exact hd

private theorem durationTime_one (i : Fin (m + 1)) :
    durationTime hr hδ q 1 i = nnDist (q.val i) (q.val (i + 1)) := by
  simp [durationTime]

/-- The vertex times run with the durations of the arcs at the time `s`. -/
private def durationPath (s : unitInterval) : MoorePath ℝ :=
  brokenMoorePath isPathInterpolation_segment (m + 1) (vertexTime q) (durationTime hr hδ q s)
    fun i ↦ ⟨trivial, fun h ↦ by
      rw [vertexTime_succ, nnDist_eq_zero_of_durationTime_eq_zero hr hδ q h, NNReal.coe_zero,
        add_zero]⟩

private theorem length_durationPath (s : unitInterval) :
    (durationPath hr hδ q s).length = (cyclicDistanceCutBrokenGeodesic hr hδ q).length := by
  rw [durationPath, length_brokenMoorePath]
  simp only [durationTime, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_nnDist_eq_length hr hδ q]
  rw [Nat.cast_succ, mul_div_cancel₀ _ (by positivity), ← add_mul, add_comm,
    unitInterval.toNNReal_add_toNNReal_symm, one_mul]

/-- The durations at the time `s`, as a time map. -/
private def durationTimeMap (s : unitInterval) :
    MooreFreeLoopSpace.timeMaps (cyclicDistanceCutBrokenGeodesic hr hδ q).length :=
  ⟨(durationPath hr hδ q s).toUnitPath, MooreFreeLoopSpace.mem_timeMaps.2 ⟨by
    rw [MoorePath.toUnitPath_zero, durationPath, source_brokenMoorePath, vertexTime_zero], by
    rw [MoorePath.toUnitPath_one, durationPath, target_brokenMoorePath,
      vertexTime_last hr hδ q]⟩⟩

private theorem coe_durationTimeMap (s : unitInterval) :
    (durationTimeMap hr hδ q s : C(unitInterval, ℝ)) = (durationPath hr hδ q s).toUnitPath :=
  (rfl)

/-- The homotopy changing the durations of the arcs, as a path of time maps from the vertex time
map to the time map `s ↦ L s`. -/
private def durationTimeMapPath :
    Path (vertexTimeMap hr hδ q)
      (MooreFreeLoopSpace.mulTimeMap (cyclicDistanceCutBrokenGeodesic hr hδ q).length) where
  toFun := durationTimeMap hr hδ q
  continuous_toFun := by
    refine (MoorePath.continuous_toUnitPath.comp (continuous_brokenMoorePath _ (m + 1)
      continuous_const (continuous_pi fun i ↦ ?_) _)).subtype_mk _
    simp only [durationTime]
    fun_prop
  -- At time zero every arc lasts `L / (m + 1)`.
  source' := by
    refine Subtype.ext ?_
    rw [coe_durationTimeMap, coe_vertexTimeMap]
    exact congrArg MoorePath.toUnitPath <|
      brokenMoorePath_congr _ _ _ rfl (funext fun i ↦ by simp [durationTime])
  target' := by
    refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
    rw [coe_durationTimeMap, MoorePath.toUnitPath_apply]
    -- At time one every arc lasts the distance between its end points, so the time map runs at
    -- unit speed.
    rw [MooreFreeLoopSpace.coe_mulTimeMap_apply, length_durationPath,
      durationPath, brokenMoorePath_segment_apply _ _ _ fun i ↦ by
        rw [durationTime_one]
        exact vertexTime_succ q i]
    simp only [durationTime_one, sum_nnDist_eq_length hr hδ q]
    rw [vertexTime_zero, zero_add, NNReal.coe_mul, unitInterval.coe_toNNReal,
      min_eq_left (mul_le_of_le_one_right (NNReal.coe_nonneg _) t.property.2)]

private theorem durationTimeMapPath_apply (s : unitInterval) :
    durationTimeMapPath hr hδ q s = durationTimeMap hr hδ q s :=
  (rfl)

/-- **Changing the durations of the arcs of the reparametrization by the vertex time map** is
reparametrizing by the time maps of the durations. -/
private theorem brokenPathDurationHomotopy_reparam_vertexTimeMap
    (hA : (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (vertexTimeMap hr hδ q) ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1)) (s : unitInterval) :
    brokenPathDurationHomotopy hr m (s, ⟨_, hA⟩) =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (durationTimeMap hr hδ q s) := by
  set Λ := (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (vertexTimeMap hr hδ q)
  have hc := closedSample_reparam_vertexTimeMap hr hδ q
  have hcs : ∀ i : Fin (m + 1), Λ.closedSample (m + 1) i.castSucc = q.val i :=
    fun i ↦ (hc _).trans (extend_vertexTime_castSucc hr hδ q i)
  have hcs' : ∀ i : Fin (m + 1), Λ.closedSample (m + 1) i.succ = q.val (i + 1) :=
    fun i ↦ (hc _).trans (extend_vertexTime_succ hr hδ q i)
  have hdur : ∀ i, unitInterval.toNNReal (unitInterval.symm s) * (Λ.length / (m + 1)) +
      unitInterval.toNNReal s *
        nnDist (Λ.closedSample (m + 1) i.castSucc) (Λ.closedSample (m + 1) i.succ) =
      durationTime hr hδ q s i := fun i ↦ by
    rw [hcs, hcs', MooreFreeLoopSpace.length_reparam, durationTime]
  have hF : ∀ i : Fin (m + 1),
      geodesicInterpolation hr
        ((cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend (vertexTime q i.castSucc),
          (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend (vertexTime q i.succ)) =
        (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend.comp
          ((Path.segment (vertexTime q i.castSucc) (vertexTime q i.succ)).toContinuousMap) :=
    fun i ↦ by
      have h₀ : (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) i 0) =
          vertexTime q i.castSucc := vertexTimeMap_arcPoint_zero hr hδ q i.castSucc
      have h₁ : (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) i 1) =
          vertexTime q i.succ := by
        rw [vertexTimeMap_arcPoint, vertexTime_succ, Set.Icc.coe_one, one_mul]
      have h := geodesicInterpolation_extend_vertexTimeMap hr hδ q i.isLt 1
      rwa [h₀, h₁] at h
  ext1
  rw [toMoorePath_brokenPathDurationHomotopy hr m s ⟨Λ, hA⟩ fun i ↦
      ⟨MooreFreeLoopSpace.closedSample_mem_of_mem_arcsWithin hA i, fun h0 ↦ by
        rw [hcs, hcs']
        exact nnDist_eq_zero.1
          (nnDist_eq_zero_of_durationTime_eq_zero hr hδ q ((hdur i).symm.trans h0))⟩,
    MooreFreeLoopSpace.toMoorePath_reparam, coe_durationTimeMap]
  have e := MoorePath.ofUnitPath_toUnitPath_rescale_length
    ((durationPath hr hδ q s).map (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend)
  rw [MoorePath.toUnitPath_map, MoorePath.length_map, length_durationPath] at e
  rw [e]
  rw [durationPath, map_brokenMoorePath _ (isPathInterpolation_geodesicInterpolation hr) _ _ _ _ _
    (fun i ↦ ⟨by
      rw [Set.mem_ofPred_eq, extend_vertexTime_castSucc hr hδ q, extend_vertexTime_succ hr hδ q]
      exact dist_val_add_one_lt hδ q i, fun h0 ↦ by
      rw [extend_vertexTime_castSucc hr hδ q, extend_vertexTime_succ hr hδ q]
      exact nnDist_eq_zero.1 (nnDist_eq_zero_of_durationTime_eq_zero hr hδ q h0)⟩) hF]
  exact brokenMoorePath_congr _ _ _ (funext hc) (funext hdur)

/-! #### The slide as a segment of time maps -/

/-- The segment of time maps from the vertex time map to `s ↦ L s`. Reparametrizing the closed
broken geodesic through `q` along it samples the times of the slide of the vertices. -/
private def slideTimeMapPath :
    Path (vertexTimeMap hr hδ q)
      (MooreFreeLoopSpace.mulTimeMap (cyclicDistanceCutBrokenGeodesic hr hδ q).length) where
  toFun u := ⟨(1 - (u : ℝ)) • (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) +
      (u : ℝ) • (MooreFreeLoopSpace.mulTimeMap _ : C(unitInterval, ℝ)),
    MooreFreeLoopSpace.convex_timeMaps _ (vertexTimeMap hr hδ q).property
      (MooreFreeLoopSpace.mulTimeMap _).property (sub_nonneg.2 u.property.2) u.property.1
      (sub_add_cancel 1 _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private theorem coe_slideTimeMapPath_apply (u : unitInterval) :
    (slideTimeMapPath hr hδ q u : C(unitInterval, ℝ)) =
      (1 - (u : ℝ)) • (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) +
        (u : ℝ) • (MooreFreeLoopSpace.mulTimeMap (cyclicDistanceCutBrokenGeodesic hr hδ q).length :
          C(unitInterval, ℝ)) :=
  (rfl)

/-- At the `j`-th vertex time of the subdivision, the slide time map is at the `j`-th time of the
slide. -/
private theorem slideTimeMapPath_apply_arcPoint_zero (u : unitInterval) (j : Fin (m + 1)) :
    (slideTimeMapPath hr hδ q u : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) j 0) =
      ((slideTimes hr hδ (k := 0) u q j : ℝ≥0) : ℝ) := by
  have h₀ : (vertexTimeMap hr hδ q : C(unitInterval, ℝ)) (unitInterval.arcPoint (m + 1) j 0) =
      vertexTime q j.castSucc := vertexTimeMap_arcPoint_zero hr hδ q j.castSucc
  have hj : (⟨j - 0, by omega⟩ : Fin (m + 1)) = j := Fin.ext (Nat.sub_zero _)
  rw [coe_slideTimeMapPath_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, h₀, MooreFreeLoopSpace.coe_mulTimeMap_apply, slideTimes_def, hj,
    unitInterval.coe_arcPoint j.isLt]
  simp only [vertexTime, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq, NNReal.coe_div, NNReal.coe_natCast, add_zero]
  push_cast
  ring

/-- The sampled vertices of the reparametrizations along the slide time map are the vertices of
the slide. -/
private theorem sample_reparam_slideTimeMapPath (u : unitInterval) (j : Fin (m + 1)) :
    ((cyclicDistanceCutBrokenGeodesic hr hδ q).reparam
        (slideTimeMapPath hr hδ q u)).toMoorePath.sample (m + 1) j =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath
        (slideTimes hr hδ (k := 0) u q j) := by
  rw [MoorePath.sample_eq_toUnitPath_arcPoint, MooreFreeLoopSpace.toUnitPath_reparam,
    ContinuousMap.comp_apply, slideTimeMapPath_apply_arcPoint_zero, MoorePath.extend_coe]

/-- The closed broken geodesic through `q` is `1`-Lipschitz, also read on `ℝ`. -/
private theorem lipschitzWith_extend_cyclicDistanceCutBrokenGeodesic :
    LipschitzWith 1 (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend := by
  have h := (lipschitzWith_brokenGeodesicLoop hr m q.val (dist_val_sub_one_lt hδ q)).comp
    Real.lipschitzWith_toNNReal
  rw [one_mul, ← cyclicDistanceCutBrokenGeodesic_apply hr hδ q] at h
  have he : ⇑(cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.extend =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath ∘ Real.toNNReal :=
    funext fun t ↦ MoorePath.extend_apply _ t
  rw [he]
  exact h

/-- The reparametrizations along the slide time map have short arcs, provided that the loop is
shorter than `(m + 1) r`. -/
private theorem reparam_slideTimeMapPath_mem_arcsWithin
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r)
    (u : unitInterval) :
    (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (slideTimeMapPath hr hδ q u) ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1) := by
  rw [MooreFreeLoopSpace.mem_arcsWithin, MooreFreeLoopSpace.toUnitPath_reparam]
  intro i hi a
  rw [Set.mem_ofPred_eq, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
  refine ((lipschitzWith_extend_cyclicDistanceCutBrokenGeodesic hr hδ q).dist_le_mul _ _).trans_lt
    ?_
  set i' : Fin (m + 1) := ⟨i, hi⟩
  set d : ℝ := (nnDist (q.val i') (q.val (i' + 1)) : ℝ)
  set L : ℝ := ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ)
  have hd : d < r := dist_val_add_one_lt hδ q i'
  have hℓ : L / (m + 1) < r := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hval : ∀ b : unitInterval, (slideTimeMapPath hr hδ q u : C(unitInterval, ℝ))
      (unitInterval.arcPoint (m + 1) i b) =
      (1 - u) * (vertexTime q i'.castSucc + b * d) + u * (L * ((i + b) / (m + 1))) := fun b ↦ by
    rw [coe_slideTimeMapPath_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.smul_apply, vertexTimeMap_arcPoint hr hδ q i' b,
      MooreFreeLoopSpace.coe_mulTimeMap_apply, unitInterval.coe_arcPoint hi, smul_eq_mul,
      smul_eq_mul]
    -- `push_cast` reads the edge `d` as a distance; unfold the abbreviations `d` and `L`.
    push_cast
    simp only [d, L, coe_nnDist]
  rw [hval, hval, NNReal.coe_one, one_mul, Real.dist_eq]
  have hu₀ := u.property.1
  have hu₁ := u.property.2
  have ha₀ := a.property.1
  have ha₁ := a.property.2
  have hd₀ : 0 ≤ d := NNReal.coe_nonneg _
  have hL₀ : 0 ≤ L / (m + 1) := by positivity
  have key : (1 - u) * (vertexTime q i'.castSucc + (0 : unitInterval) * d) +
        u * (L * ((i + ((0 : unitInterval) : ℝ)) / (m + 1))) -
      ((1 - u) * (vertexTime q i'.castSucc + a * d) + u * (L * ((i + a) / (m + 1)))) =
      -(a * ((1 - u) * d + u * (L / (m + 1)))) := by
    simp only [Set.Icc.coe_zero, zero_mul, add_zero]
    field_simp
    ring
  have hX₀ : 0 ≤ (1 - u) * d + u * (L / (m + 1)) :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hu₁) hd₀) (mul_nonneg hu₀ hL₀)
  -- The step `(1 - u) d + u L / (m + 1)` is a convex combination of two numbers less than `r`.
  have hX : (1 - u) * d + u * (L / (m + 1)) < r := by
    rcases eq_or_lt_of_le hu₀ with h0 | h0
    · rw [← h0]
      simpa using hd
    · nlinarith [mul_lt_mul_of_pos_left hℓ h0, mul_le_mul_of_nonneg_left hd.le (sub_nonneg.2 hu₁)]
  rw [key, abs_neg, abs_of_nonneg (mul_nonneg ha₀ hX₀)]
  exact (mul_le_of_le_one_left hX₀ ha₁).trans_lt hX

/-! #### The square of the straightening homotopy along the slide -/

/-- Closed broken geodesics through equal tuples are equal. -/
private theorem brokenGeodesicLoop_eq_of_eq {n : ℕ} {x y : Fin (n + 1) → M}
    (hx : ∀ i, dist (x i) (x (i - 1)) < r) (hy : ∀ i, dist (y i) (y (i - 1)) < r) (h : x = y) :
    brokenGeodesicLoop hr n x hx = brokenGeodesicLoop hr n y hy := by
  subst h
  rfl

/-- The reparametrization of `γ` by the vertex time map has short arcs. -/
private theorem reparam_vertexTimeMap_mem_arcsWithin
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r) :
    (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (vertexTimeMap hr hδ q) ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1) :=
  (slideTimeMapPath hr hδ q).source ▸ reparam_slideTimeMapPath_mem_arcsWithin hr hδ q hL 0

/-- The loops reparametrized along the slide time map, as a path of loops with short arcs from the
reparametrization by the vertex time map to `γ`. -/
private def slideLoopPath
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r)
    (hγ : cyclicDistanceCutBrokenGeodesic hr hδ q ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1)) :
    Path (⟨_, reparam_vertexTimeMap_mem_arcsWithin hr hδ q hL⟩ :
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1)) ⟨_, hγ⟩ where
  toFun u := ⟨_, reparam_slideTimeMapPath_mem_arcsWithin hr hδ q hL u⟩
  continuous_toFun := ((map_continuous _).comp (slideTimeMapPath hr hδ q).continuous).subtype_mk _
  source' := Subtype.ext (congrArg (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam
    (slideTimeMapPath hr hδ q).source)
  target' := Subtype.ext ((congrArg (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam
    (slideTimeMapPath hr hδ q).target).trans (MooreFreeLoopSpace.reparam_mulTimeMap _))

private theorem coe_slideLoopPath_apply
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r)
    (hγ : cyclicDistanceCutBrokenGeodesic hr hδ q ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1)) (u : unitInterval) :
    (slideLoopPath hr hδ q hL hγ u : MooreFreeLoopSpace M) =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (slideTimeMapPath hr hδ q u) :=
  (rfl)

/-- The broken geodesic through the samples of the reparametrization of `γ` by the vertex time map
is `γ`. -/
private theorem sampleBrokenGeodesicLoop_reparam_vertexTimeMap
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r) :
    sampleBrokenGeodesicLoop hr m ⟨_, reparam_vertexTimeMap_mem_arcsWithin hr hδ q hL⟩ =
      cyclicDistanceCutBrokenGeodesic hr hδ q := by
  refine (sampleBrokenGeodesicLoop_apply hr m _
    (MooreFreeLoopSpace.dist_sample_sub_one_lt_of_mem_arcsWithin
      (reparam_vertexTimeMap_mem_arcsWithin hr hδ q hL))).trans ?_
  conv_rhs => rw [cyclicDistanceCutBrokenGeodesic_apply]
  refine brokenGeodesicLoop_eq_of_eq hr _ _ (funext fun j ↦ ?_)
  have h := sample_reparam_slideTimeMapPath hr hδ q 0 j
  rw [(slideTimeMapPath hr hδ q).source, slideTimes_zero] at h
  rw [h]
  have hj : (⟨j - 0, by omega⟩ : Fin (m + 1)) = j := Fin.ext (Nat.sub_zero _)
  rw [hj, cyclicDistanceCutBrokenGeodesic_apply, brokenGeodesicLoop_apply_partialSum]

/-- Straightening the arcs of the reparametrization of `γ` by the vertex time map runs along the
reparametrizations of `γ` by the straightened vertex time maps, and then by the time maps of the
changing durations. -/
private theorem evalAt_sampleBrokenGeodesicLoopHomotopy_reparam_vertexTimeMap
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r) :
    (sampleBrokenGeodesicLoopHomotopy hr m).evalAt
        ⟨_, reparam_vertexTimeMap_mem_arcsWithin hr hδ q hL⟩ =
      ((((straightenTimeMapPath hr hδ q).trans (durationTimeMapPath hr hδ q)).map
        (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam.continuous).cast rfl
        ((sampleBrokenGeodesicLoop_reparam_vertexTimeMap hr hδ q hL).trans
          (MooreFreeLoopSpace.reparam_mulTimeMap _).symm)) := by
  set hA := reparam_vertexTimeMap_mem_arcsWithin hr hδ q hL
  refine Path.ext (funext fun t ↦ ?_)
  refine ((ContinuousMap.Homotopy.evalAt_apply _ _ t).trans ?_).trans
    (congrFun ((Path.cast_coe _ _ _).trans (Path.map_coe _ _)) t).symm
  rw [Function.comp_apply, sampleBrokenGeodesicLoopHomotopy_eq_trans,
    ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs
  · rw [MooreFreeLoopSpace.arcStraightening_apply, arcStraighteningMap_reparam_vertexTimeMap,
      straightenTimeMapPath_apply]
  · rw [brokenPathDurationHomotopy_reparam_vertexTimeMap, durationTimeMapPath_apply]

/-- The cut-offs of a slide bound the length of the loop below `(m + 1) r`. -/
private theorem length_lt_of_sum_le {δ' : Fin (m + 0 + 1) → ℝ} (hδ' : ∀ j, δ' j < r)
    (hm : ∀ j, ∑ i, δ i ≤ ((m + 0 + 1 : ℕ) : ℝ) * δ' j) :
    ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r :=
  calc ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ)
      ≤ ((m + 0 + 1 : ℕ) : ℝ) * δ' 0 :=
        (length_cyclicDistanceCutBrokenGeodesic_le hr hδ q).trans (hm 0)
    _ < ((m + 0 + 1 : ℕ) : ℝ) * r :=
        mul_lt_mul_of_pos_left (hδ' 0) (by exact_mod_cast Nat.succ_pos _)
    _ = (m + 1) * r := by push_cast; ring

/-! #### Within the loops based at the first vertex -/

/-- The sampled vertices of the broken geodesics along the slide are those of the
reparametrizations of `γ` along the slide time map, so the broken geodesics through them agree. -/
private theorem cyclicDistanceCutBrokenGeodesic_slide_eq
    {δ' : Fin (m + 0 + 1) → ℝ} (hδ' : ∀ j, δ' j < r)
    (hδδ' : ∀ j : Fin (m + 0 + 1), δ ⟨j - 0, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((m + 0 + 1 : ℕ) : ℝ) * δ' j)
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r)
    (u : unitInterval) :
    cyclicDistanceCutBrokenGeodesic hr hδ'
        (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ hδδ' hm (u, q)) =
      sampleBrokenGeodesicLoop hr m ⟨_, reparam_slideTimeMapPath_mem_arcsWithin hr hδ q hL u⟩ := by
  rw [cyclicDistanceCutBrokenGeodesic_apply, sampleBrokenGeodesicLoop_apply hr m _
    (MooreFreeLoopSpace.dist_sample_sub_one_lt_of_mem_arcsWithin
      (reparam_slideTimeMapPath_mem_arcsWithin hr hδ q hL u))]
  refine brokenGeodesicLoop_eq_of_eq hr _ _ (funext fun j ↦ ?_)
  rw [coe_cyclicDistanceCutSampleBrokenGeodesicHomotopy_apply]
  exact (sample_reparam_slideTimeMapPath hr hδ q u j).symm

variable (m) in
/-- The loops with `m + 1` short arcs based at `x`. -/
private abbrev basedArcs (x : M) :
    Set (MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1)) :=
  {γ | (γ : MooreFreeLoopSpace M).basepoint = x}

variable (m) in
/-- The loops with short arcs based at `x`, read as Moore loops at `x`. -/
private def basedArcsInclusion (x : M) : C(basedArcs (r := r) m x, MooreLoopSpace M x) :=
  MooreLoopSpace.codRestrictFreeLoop
    ((ContinuousMap.subtypeVal _).comp (ContinuousMap.subtypeVal _)) fun γ ↦ γ.property

variable (m) in
/-- The broken geodesics through the samples of the loops with short arcs based at `x`, read as
Moore loops at `x`. -/
private def basedSampleBrokenGeodesicLoop (x : M) :
    C(basedArcs (r := r) m x, MooreLoopSpace M x) :=
  MooreLoopSpace.codRestrictFreeLoop
    ((sampleBrokenGeodesicLoop hr m).comp (ContinuousMap.subtypeVal _))
    fun γ ↦ (basepoint_sampleBrokenGeodesicLoop hr m γ.val).trans γ.property

variable (m) in
/-- The straightening homotopy of the loops with short arcs based at `x`, read in the Moore loops
at `x`: it keeps the base point. -/
private def basedSampleBrokenGeodesicLoopHomotopy (x : M) :
    (basedArcsInclusion m x).Homotopy (basedSampleBrokenGeodesicLoop hr m x) :=
  MooreLoopSpace.codRestrictFreeLoopHomotopy
    ((sampleBrokenGeodesicLoopHomotopy hr m).compContinuousMap (ContinuousMap.subtypeVal _))
    fun p ↦ (basepoint_sampleBrokenGeodesicLoopHomotopy hr m _).trans p.2.property

private theorem toFreeLoop_basedArcsInclusion_apply {x : M} (γ : basedArcs (r := r) m x) :
    (basedArcsInclusion m x γ).toFreeLoop = γ.val.val :=
  MooreLoopSpace.toFreeLoop_codRestrictFreeLoop_apply _ _ γ

private theorem toFreeLoop_basedSampleBrokenGeodesicLoop_apply {x : M}
    (γ : basedArcs (r := r) m x) :
    (basedSampleBrokenGeodesicLoop hr m x γ).toFreeLoop = sampleBrokenGeodesicLoop hr m γ.val :=
  MooreLoopSpace.toFreeLoop_codRestrictFreeLoop_apply _ _ γ

private theorem toFreeLoop_basedSampleBrokenGeodesicLoopHomotopy_apply {x : M}
    (p : unitInterval × basedArcs (r := r) m x) :
    (basedSampleBrokenGeodesicLoopHomotopy hr m x p).toFreeLoop =
      sampleBrokenGeodesicLoopHomotopy hr m (p.1, p.2.val) :=
  MooreLoopSpace.toFreeLoop_codRestrictFreeLoopHomotopy_apply _ _ p

/-- The slide of the reparametrizations of `γ`, as a path of loops with short arcs based at the
base point `x` of `γ`. -/
private def basedSlideLoopPath {x : M}
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r)
    (hγ : cyclicDistanceCutBrokenGeodesic hr hδ q ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1))
    (hx : (cyclicDistanceCutBrokenGeodesic hr hδ q).basepoint = x) :
    Path (⟨⟨_, reparam_vertexTimeMap_mem_arcsWithin hr hδ q hL⟩,
        (MooreFreeLoopSpace.basepoint_reparam _ _).trans hx⟩ : basedArcs m x) ⟨⟨_, hγ⟩, hx⟩ :=
  (slideLoopPath hr hδ q hL hγ).codRestrict fun u ↦
    (congrArg MooreFreeLoopSpace.basepoint (coe_slideLoopPath_apply hr hδ q hL hγ u)).trans
      ((MooreFreeLoopSpace.basepoint_reparam _ _).trans hx)

private theorem coe_basedSlideLoopPath_apply {x : M}
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r)
    (hγ : cyclicDistanceCutBrokenGeodesic hr hδ q ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1))
    (hx : (cyclicDistanceCutBrokenGeodesic hr hδ q).basepoint = x) (u : unitInterval) :
    (basedSlideLoopPath hr hδ q hL hγ hx u).val.val =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam (slideTimeMapPath hr hδ q u) :=
  (congrArg Subtype.val (Path.codRestrict_coe _ _ u)).trans
    (coe_slideLoopPath_apply hr hδ q hL hγ u)

/-- The broken geodesic through the samples of the reparametrization of `γ` by the vertex time map
is `γ`, read as Moore loops at `x`. -/
private theorem basedSampleBrokenGeodesicLoop_reparam_vertexTimeMap {x : M}
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r)
    (hγ : cyclicDistanceCutBrokenGeodesic hr hδ q ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1))
    (hx : (cyclicDistanceCutBrokenGeodesic hr hδ q).basepoint = x) :
    basedSampleBrokenGeodesicLoop hr m x ⟨⟨_, reparam_vertexTimeMap_mem_arcsWithin hr hδ q hL⟩,
        (MooreFreeLoopSpace.basepoint_reparam _ _).trans hx⟩ =
      basedArcsInclusion m x ⟨⟨_, hγ⟩, hx⟩ :=
  MooreLoopSpace.toFreeLoop_injective <| by
    rw [toFreeLoop_basedSampleBrokenGeodesicLoop_apply, toFreeLoop_basedArcsInclusion_apply]
    exact sampleBrokenGeodesicLoop_reparam_vertexTimeMap hr hδ q hL

/-- **The square of the straightening homotopy along the slide, in the based loops.** The path of
loops of the straightening homotopy at `γ` is homotopic, through loops based at the base point `x`
of `γ`, to the path of broken geodesics through the samples of the reparametrizations of `γ` along
the slide time map. -/
private theorem homotopic_evalAt_basedSampleBrokenGeodesicLoopHomotopy {x : M}
    (hL : ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) < (m + 1) * r)
    (hγ : cyclicDistanceCutBrokenGeodesic hr hδ q ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1))
    (hx : (cyclicDistanceCutBrokenGeodesic hr hδ q).basepoint = x) :
    ((basedSampleBrokenGeodesicLoopHomotopy hr m x).evalAt ⟨⟨_, hγ⟩, hx⟩).Homotopic
      (((basedSlideLoopPath hr hδ q hL hγ hx).map
        (map_continuous (basedSampleBrokenGeodesicLoop hr m x))).cast
        (basedSampleBrokenGeodesicLoop_reparam_vertexTimeMap hr hδ q hL hγ hx).symm rfl) := by
  -- The reparametrizations of `γ`, read as loops based at `x`.
  let R : C(MooreFreeLoopSpace.timeMaps (cyclicDistanceCutBrokenGeodesic hr hδ q).length,
      MooreLoopSpace M x) :=
    MooreLoopSpace.codRestrictFreeLoop (cyclicDistanceCutBrokenGeodesic hr hδ q).reparam
      fun g ↦ (MooreFreeLoopSpace.basepoint_reparam _ g).trans hx
  -- At the start of the slide, the side of the square runs along reparametrizations of `γ`, as
  -- does the slide itself, so the two are homotopic through based loops.
  have hside : ((basedSampleBrokenGeodesicLoopHomotopy hr m x).evalAt
      ⟨⟨_, reparam_vertexTimeMap_mem_arcsWithin hr hδ q hL⟩,
        (MooreFreeLoopSpace.basepoint_reparam _ _).trans hx⟩).Homotopic
      (((basedSlideLoopPath hr hδ q hL hγ hx).map (map_continuous (basedArcsInclusion m x))).cast
        rfl (basedSampleBrokenGeodesicLoop_reparam_vertexTimeMap hr hδ q hL hγ hx)) := by
    refine Path.Homotopic.of_coe_eq
      (p' := ((straightenTimeMapPath hr hδ q).trans (durationTimeMapPath hr hδ q)).map R.continuous)
      (q' := (slideTimeMapPath hr hδ q).map R.continuous)
      (funext fun t ↦ MooreLoopSpace.toFreeLoop_injective ?_)
      (funext fun t ↦ MooreLoopSpace.toFreeLoop_injective ?_)
      ((SimplyConnectedSpace.paths_homotopic _ _).map _)
    · have h := congrFun (congrArg (⇑)
        (evalAt_sampleBrokenGeodesicLoopHomotopy_reparam_vertexTimeMap hr hδ q hL)) t
      simp only [ContinuousMap.Homotopy.evalAt_apply, Path.map_coe, Function.comp_apply] at h ⊢
      rw [toFreeLoop_basedSampleBrokenGeodesicLoopHomotopy_apply, h,
        MooreLoopSpace.toFreeLoop_codRestrictFreeLoop_apply]
      -- Both sides are the reparametrization of `γ` at the same time map: `Path.cast` and
      -- `Path.map` apply definitionally (`Path.cast_coe`, `Path.map_coe`), which the rewrite of
      -- `h` above leaves in a form `simp` cannot rewrite type-correctly.
      rfl
    · simp only [Path.cast_coe, Path.map_coe, Function.comp_apply]
      rw [toFreeLoop_basedArcsInclusion_apply, MooreLoopSpace.toFreeLoop_codRestrictFreeLoop_apply,
        coe_basedSlideLoopPath_apply]
  -- Cancelling the path of reparametrized loops in the square.
  exact Path.Homotopic.trans_left_cancel
    (e := (basedSlideLoopPath hr hδ q hL hγ hx).map (map_continuous (basedArcsInclusion m x)))
    ((Path.Homotopic.map_trans_evalAt (basedSampleBrokenGeodesicLoopHomotopy hr m x) _).trans
      (Path.Homotopic.hcomp hside (Path.Homotopic.refl _)))

/-- **Sliding the vertices and straightening the arcs agree up to homotopy through based loops.**
Let `q` lie in a distance cut of stage `m` and let `γ` be the closed broken geodesic through it,
with arcs short enough to be straightened. Every loop of the path of closed broken geodesics
through the slid vertices of `q`, and every loop of the path straightening the arcs of `γ`, is
based at the first vertex of `q`. Read in the Moore loops based at that point `x`, the two paths
are homotopic with fixed end points: paths `P₁` and `P₂` of Moore loops at `x` whose loops are
those of the two paths, read as free loops, are homotopic. The free form,
`TauCeti.Manifold.homotopic_map_evalAt_cyclicDistanceCutSampleBrokenGeodesicHomotopy`, follows
from it; the converse fails in general, since a homotopy of free loops need not keep the base
point. -/
theorem homotopic_of_toFreeLoop_eq_cyclicDistanceCutSampleBrokenGeodesicHomotopy
    {δ' : Fin (m + 0 + 1) → ℝ} (hδ' : ∀ j, δ' j < r)
    (hδδ' : ∀ j : Fin (m + 0 + 1), δ ⟨j - 0, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((m + 0 + 1 : ℕ) : ℝ) * δ' j)
    (hγ : cyclicDistanceCutBrokenGeodesic hr hδ q ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1))
    {x : M} {a b : MooreLoopSpace M x} {P₁ P₂ : Path a b}
    (h₁ : ∀ t, (P₁ t).toFreeLoop = cyclicDistanceCutBrokenGeodesic hr hδ'
      (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ hδδ' hm (t, q)))
    (h₂ : ∀ t, (P₂ t).toFreeLoop = sampleBrokenGeodesicLoopHomotopy hr m (t, ⟨_, hγ⟩)) :
    P₁.Homotopic P₂ := by
  have hL := length_lt_of_sum_le hr hδ q hδ' hm
  -- The loops of `P₂` are based at `x`, and the straightening keeps the base point of `γ`.
  have hx : (cyclicDistanceCutBrokenGeodesic hr hδ q).basepoint = x :=
    (basepoint_sampleBrokenGeodesicLoopHomotopy hr m (0, ⟨_, hγ⟩)).symm.trans
      ((congrArg MooreFreeLoopSpace.basepoint (h₂ 0)).symm.trans
        (MooreLoopSpace.basepoint_toFreeLoop _))
  refine Path.Homotopic.of_coe_eq
    (p' := ((basedSlideLoopPath hr hδ q hL hγ hx).map
      (map_continuous (basedSampleBrokenGeodesicLoop hr m x))).cast
      (basedSampleBrokenGeodesicLoop_reparam_vertexTimeMap hr hδ q hL hγ hx).symm rfl)
    (q' := (basedSampleBrokenGeodesicLoopHomotopy hr m x).evalAt ⟨⟨_, hγ⟩, hx⟩)
    (funext fun t ↦ MooreLoopSpace.toFreeLoop_injective ?_)
    (funext fun t ↦ MooreLoopSpace.toFreeLoop_injective ?_)
    (homotopic_evalAt_basedSampleBrokenGeodesicLoopHomotopy hr hδ q hL hγ hx).symm
  · simp only [Path.cast_coe, Path.map_coe, Function.comp_apply]
    rw [h₁, cyclicDistanceCutBrokenGeodesic_slide_eq hr hδ q hδ' hδδ' hm hL,
      toFreeLoop_basedSampleBrokenGeodesicLoop_apply]
    exact congrArg _ (Subtype.ext (coe_basedSlideLoopPath_apply hr hδ q hL hγ hx t).symm)
  · rw [h₂, ContinuousMap.Homotopy.evalAt_apply,
      toFreeLoop_basedSampleBrokenGeodesicLoopHomotopy_apply]

/-- **Sliding the vertices and straightening the arcs agree up to homotopy.** Let `q` lie in a
distance cut of stage `m` and let `γ` be the closed broken geodesic through it, with arcs short
enough to be straightened. Sliding the vertices `q` along `γ` to its equally spaced samples, and
taking the closed broken geodesics through the slid vertices, is a path of loops from `γ` to the
closed broken geodesic through the samples of `γ`. It is homotopic, with fixed end points, to the
path of loops along which the arcs of `γ` are straightened between its samples and then run at
unit speed. This is the coherence of the two homotopies of the compact-family approximation of the
free loop space by broken geodesics. -/
theorem homotopic_map_evalAt_cyclicDistanceCutSampleBrokenGeodesicHomotopy
    {δ' : Fin (m + 0 + 1) → ℝ} (hδ' : ∀ j, δ' j < r)
    (hδδ' : ∀ j : Fin (m + 0 + 1), δ ⟨j - 0, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((m + 0 + 1 : ℕ) : ℝ) * δ' j)
    (hγ : cyclicDistanceCutBrokenGeodesic hr hδ q ∈
      MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (m + 1)) :
    (((cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ hδδ' hm).evalAt q).map
        (cyclicDistanceCutBrokenGeodesic hr hδ').continuous).Homotopic
      (((sampleBrokenGeodesicLoopHomotopy hr m).evalAt ⟨_, hγ⟩).cast
        (cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirstIterate hr (k := 0) hδ hδ' hδδ'
          q)
        (by
          rw [cyclicDistanceCutBrokenGeodesic_apply, sampleBrokenGeodesicLoop_apply hr m _
            (MooreFreeLoopSpace.dist_sample_sub_one_lt_of_mem_arcsWithin hγ)]
          congr 1
          exact coe_cyclicDistanceCutSampleBrokenGeodesic_apply hr hδ _ hm q)) := by
  -- Every loop of the two paths is based at the first vertex of `q`: read them as paths of Moore
  -- loops based there, which are homotopic, and map back to the free loops.
  have key {A B : MooreFreeLoopSpace M} (p₁ p₂ : Path A B)
      (hb₁ : ∀ t, (p₁.toContinuousMap t).basepoint = q.val 0)
      (hb₂ : ∀ t, (p₂.toContinuousMap t).basepoint = q.val 0)
      (h₁ : ∀ t, p₁ t = cyclicDistanceCutBrokenGeodesic hr hδ'
        (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ hδδ' hm (t, q)))
      (h₂ : ∀ t, p₂ t = sampleBrokenGeodesicLoopHomotopy hr m (t, ⟨_, hγ⟩)) :
      p₁.Homotopic p₂ := by
    let P₁ : Path (MooreLoopSpace.codRestrictFreeLoop p₁.toContinuousMap hb₁ 0)
        (MooreLoopSpace.codRestrictFreeLoop p₁.toContinuousMap hb₁ 1) :=
      { toContinuousMap := MooreLoopSpace.codRestrictFreeLoop p₁.toContinuousMap hb₁
        source' := rfl
        target' := rfl }
    let P₂ : Path (MooreLoopSpace.codRestrictFreeLoop p₁.toContinuousMap hb₁ 0)
        (MooreLoopSpace.codRestrictFreeLoop p₁.toContinuousMap hb₁ 1) :=
      { toContinuousMap := MooreLoopSpace.codRestrictFreeLoop p₂.toContinuousMap hb₂
        source' := MooreLoopSpace.toFreeLoop_injective <| by simp
        target' := MooreLoopSpace.toFreeLoop_injective <| by simp }
    refine Path.Homotopic.of_coe_eq (funext fun t ↦ ?_) (funext fun t ↦ ?_)
      ((homotopic_of_toFreeLoop_eq_cyclicDistanceCutSampleBrokenGeodesicHomotopy hr hδ q hδ' hδδ'
        hm hγ (P₁ := P₁) (P₂ := P₂) (fun t ↦ ?_) (fun t ↦ ?_)).map
          ⟨_, MooreLoopSpace.continuous_toFreeLoop⟩)
    all_goals simp [P₁, P₂, h₁, h₂]
  have hq : (cyclicDistanceCutBrokenGeodesic hr hδ q).basepoint = q.val 0 := by
    rw [cyclicDistanceCutBrokenGeodesic_apply, basepoint_brokenGeodesicLoop]
  refine key _ _ (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply,
      ContinuousMap.Homotopy.evalAt_apply, cyclicDistanceCutBrokenGeodesic_apply,
      basepoint_brokenGeodesicLoop]
    exact coe_cyclicDistanceCutSampleBrokenGeodesicHomotopy_apply_zero hr (k := 0) hδ hδδ' hm (t, q)
  · exact (basepoint_sampleBrokenGeodesicLoopHomotopy hr m (t, ⟨_, hγ⟩)).trans hq
  · simp
  -- `Path.cast` and `evalAt` apply definitionally (`Path.cast_coe`,
  -- `ContinuousMap.Homotopy.evalAt_apply`), and `cyclicDistanceCutBrokenGeodesic_apply` is `rfl`.
  · rfl

end TimeMap

/-! ### Coherence of the approximation -/

section Coherence

variable {δ : (n : ℕ) → Fin (n + 1) → ℝ}

include hr in
/-- **The two homotopies of the approximation by broken geodesics are coherent.** For a compact
family `K` of tuples of the distance cut `𝓛ʲM` and a compact family `K'` of free loops containing
their broken geodesics, at a late enough stage `𝓛ᵐM`: the samples `e` of the loops of `K'`, the
homotopy `G` straightening the loops of `K'` into the broken geodesics through their samples, and
the homotopy `H` sliding the vertices of the repeated tuples of `K` to the samples of their broken
geodesics agree over the free loop space up to homotopy with fixed end points. -/
theorem isCoherentCompactApprox_cyclicDistanceCutCocone (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) :
    (cyclicDistanceCutCocone hr hlt hpos.le hδ).IsCoherentCompactApprox := by
  refine ⟨fun j K K' _ hK' hKK' ↦ ?_⟩
  have hr0 : 0 < r := hpos.trans (hlt 0 0)
  -- At a late enough stage `m`, the loops of `K'` have short arcs and are sampled into `𝓛ᵐM`.
  obtain ⟨N, hN⟩ :=
    MooreFreeLoopSpace.exists_subset_arcsWithin_mapsTo_sample_cyclicDistanceCut hK' hr0 hpos
  obtain ⟨hKA, hmaps⟩ := hN (j + (N + 1)) (by omega)
  have hmaps' := hmaps (δ (j + (N + 1)))
    fun i ↦ cutoff_le_of_forall_le_succ_of_lt hδ (by omega) 0 i
  let ι : C(K', MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (j + (N + 1) + 1)) :=
    ⟨fun γ ↦ ⟨γ.val, hKA γ.property⟩, continuous_subtypeVal.subtype_mk _⟩
  let e : C(K', cyclicDistanceCut (X := M) (δ (j + (N + 1)))) :=
    ⟨fun γ ↦ ⟨_, hmaps' γ.property⟩,
      ((MooreFreeLoopSpace.continuous_sample _).comp continuous_subtypeVal).subtype_mk _⟩
  -- The tuples of `K` with their first vertex repeated lie in a distance cut of stage `m`, whose
  -- broken geodesics are short enough to slide their vertices into `𝓛ᵐM`.
  let δ'' := repeatFirstCutoff (N + 1) (δ j)
  have hδ'' := repeatFirstCutoff_lt (N + 1) (hlt j)
  have hδ''δ : ∀ i : Fin (j + (N + 1) + 0 + 1), δ'' ⟨i - 0, by omega⟩ ≤ δ (j + (N + 1)) i :=
    fun i ↦ (repeatFirstCutoff_apply _ _ _).trans_le
      (cutoff_sub_le_of_forall_le_succ hδ j (N + 1) i)
  have hm := sum_repeatFirstCutoff_le_mul_cutoff hδ (n := j) N.succ_pos
  let ρ : C(K, cyclicDistanceCut (X := M) δ'') :=
    (cyclicDistanceCutRepeatFirstIterate (N + 1) (le_repeatFirstCutoff (N + 1) (δ j))).comp
      (ContinuousMap.subtypeVal K)
  have hgeo : ∀ x : K, cyclicDistanceCutBrokenGeodesic hr hδ'' (ρ x) =
      (cyclicDistanceCutCocone hr hlt hpos.le hδ).ι.app j x :=
    fun x ↦ cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirstIterate hr (hlt j) hδ''
      (le_repeatFirstCutoff (N + 1) (δ j)) x.val
  refine ⟨j + (N + 1), homOfLE (Nat.le_add_right j (N + 1)), e,
    ((sampleBrokenGeodesicLoopHomotopy hr (j + (N + 1))).compContinuousMap ι).symm.cast
      (ContinuousMap.ext fun γ ↦ ?_) (ContinuousMap.ext fun γ ↦ rfl),
    ((cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ'' hδ''δ hm).compContinuousMap
      ρ).symm.cast (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_), fun x ↦ ?_⟩
  · -- The broken geodesic through the samples of a loop is `geoᵐ` of its samples.
    rw [ContinuousMap.comp_apply, sampleBrokenGeodesicLoop_apply _ _ _
      (MooreFreeLoopSpace.dist_sample_sub_one_lt_of_mem_arcsWithin (ι γ).property)]
    exact (cyclicDistanceCutBrokenGeodesic_apply hr (hlt _) (e γ)).symm
  · -- Sampling the broken geodesic of a repeated tuple is sampling the broken geodesic of the
    -- tuple.
    refine Subtype.ext ?_
    rw [ContinuousMap.comp_apply, coe_cyclicDistanceCutSampleBrokenGeodesic_apply, hgeo]
    -- The local map `e` samples a loop by its definition.
    exact congrArg (fun γ : MooreFreeLoopSpace M ↦ γ.toMoorePath.sample _)
      (MapsTo.val_restrict_apply hKK' x).symm
  · -- Repeating the first vertex `N + 1` times and then `0` times is the map of the sequence.
    refine Subtype.ext
      ((coe_cyclicDistanceCutRepeatFirstIterate_zero_apply (fun i ↦ hδ''δ i) (ρ x)).trans ?_)
    rw [cyclicDistanceCutFunctor_map_homOfLE M hpos.le hδ j (N + 1)
      (cutoff_sub_le_of_forall_le_succ hδ j (N + 1)), ContinuousMap.comp_apply,
      ContinuousMap.subtypeVal_apply]
    funext i
    rw [ContinuousMap.comp_apply, ContinuousMap.subtypeVal_apply,
      coe_cyclicDistanceCutRepeatFirstIterate_apply, coe_cyclicDistanceCutRepeatFirstIterate_apply]
  · -- The coherence is that of the slide and the straightening at the stage `m`.
    have hγ : cyclicDistanceCutBrokenGeodesic hr hδ'' (ρ x) ∈
        MooreFreeLoopSpace.arcsWithin {p : M × M | dist p.1 p.2 < r} (j + (N + 1) + 1) :=
      hgeo x ▸ hKA (hKK' x.property)
    refine Path.Homotopic.of_coe_eq
      (p' := (((cyclicDistanceCutSampleBrokenGeodesicHomotopy hr (k := 0) hδ'' hδ''δ hm).evalAt
        (ρ x)).map (cyclicDistanceCutBrokenGeodesic hr (hlt _)).continuous).symm) ?_ ?_
      (homotopic_map_evalAt_cyclicDistanceCutSampleBrokenGeodesicHomotopy hr hδ'' (ρ x)
        (hlt _) hδ''δ hm hγ).symm₂
    · exact ContinuousMap.Homotopy.coe_map_evalAt_cast_symm_compContinuousMap _ _ _ _ _ _ _
        (DFunLike.congr_fun (cyclicDistanceCutCocone_ι_app_hom hr hlt hpos.le hδ _))
    · -- The loop `geoʲ x` with its short arcs is the broken geodesic of the repeated tuple.
      exact ContinuousMap.Homotopy.coe_cast_evalAt_cast_symm_compContinuousMap _ _ _ _
        (Subtype.ext (hgeo x).symm) _ _ _ _

/-! ### Unions of components of the free loop space -/

section Component

variable {S : Set (MooreFreeLoopSpace M)}

include hr in
/-- **The two homotopies of the approximation by broken geodesics are coherent over a union of
components.** Let `S` be a union of path components of the free loop space. For a compact family
`K` of tuples of the part `(geoʲ)⁻¹(S)` of the distance cut `𝓛ʲM` and a compact family `K'` of
loops of `S` containing their broken geodesics, the samples `e`, the straightening `G` and the
vertex slide `H` of `TauCeti.Manifold.isCoherentCompactApprox_cyclicDistanceCutCocone` restrict to
the parts over `S`, and they are coherent within `S`. -/
theorem isCoherentCompactApprox_restrictPreimage_cyclicDistanceCutCocone
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r)
    (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) :
    ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).IsCoherentCompactApprox := by
  refine ⟨fun j K K' hK hK' hKK' ↦ ?_⟩
  -- Run the construction for all free loops on the images of `K` and `K'`, and restrict it.
  have hKK₀ : MapsTo ((cyclicDistanceCutCocone hr hlt hpos.le hδ).ι.app j) (Subtype.val '' K)
      (Subtype.val '' K') := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hKK' hq, rfl⟩
  obtain ⟨i, f, e₀, G₀, H₀, h⟩ :=
    (isCoherentCompactApprox_cyclicDistanceCutCocone hr hpos hlt hδ).exists_homotopies j _ _
      (hK.image continuous_subtypeVal) (hK'.image continuous_subtypeVal) hKK₀
  obtain ⟨e, G, H, -, hG, hH⟩ :=
    exists_restrictPreimage_cyclicDistanceCutCocone_homotopy hr hS hpos hlt hδ f hKK' hKK₀ e₀ G₀ H₀
  refine ⟨i, f, e, G, H, fun x ↦ ?_⟩
  -- The two paths lie in `S`, and their images in the free loop space are the coherent paths of
  -- the unrestricted construction at the image of `x`.
  refine homotopic_of_map_subtypeVal_homotopic_of_pathComponent_subset (hS _ (Subtype.property _))
    (Path.Homotopic.of_coe_eq (funext fun t ↦ ?_) (funext fun t ↦ ?_)
      (h ⟨x.val.val, mem_image_of_mem _ x.property⟩))
  -- Pointwise, `Path.map` is composition (`Path.map_coe`), `Path.cast` does not change the path
  -- (`Path.cast_coe`) and `ContinuousMap.Homotopy.evalAt` evaluates the homotopy at time `t`
  -- (`ContinuousMap.Homotopy.evalAt_apply`); the map of the parts over `S` is the map of the free
  -- loops on the underlying points. These hold by definition, and the lemmas cannot be rewritten
  -- with since the apexes are the free loop space and `S` only up to unfolding.
  · exact congrArg ((cyclicDistanceCutCocone hr hlt hpos.le hδ).ι.app i) (hH (t, x))
  · exact hG (t, _)

end Component

end Coherence

end TauCeti.Manifold
