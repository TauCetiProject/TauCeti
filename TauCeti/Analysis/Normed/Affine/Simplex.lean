/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Topology.MetricSpace.Similarity
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Sets.Opens
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.AffineSpace.Basis
import TauCeti.Topology.Algebra.Affine.Segment

/-!
# Metric and topological facts about simplices

The three sides of a triangle bound all the distances between its vertices: if the vertices are
`x`, `y`, `z` and the sides `dist x y`, `dist x z`, `dist y z` are at most `δ`, then
`dist (t.points k) (t.points l) ≤ δ` for all indices `k` and `l`
(`Affine.Triangle.dist_points_le`). Bounds of this form, quantified over all pairs of vertices,
measure the size of a triangle without singling out a side.

A simplex of positive dimension whose vertices span a real normed affine space is a
full-dimensional body, and its topological interior is the open simplex: a point of the closed
simplex is an interior point iff all its barycentric coordinates are positive
(`Affine.Simplex.interior_closedInterior`). The barycentric coordinates are those of the affine
basis formed by the vertices, and the statement is the torsor form of Mathlib's
`AffineBasis.interior_convexHull`. It identifies the open cells of a simplicial mesh, defined
topologically, with Mathlib's barycentric `Affine.Simplex.interior`. In the same way the frontier
of the simplex spanned by an affine basis of a real normed space consists of the points with
nonnegative barycentric coordinates, one of which vanishes
(`AffineBasis.mem_frontier_convexHull_iff`), and in a finite-dimensional space any given point
lies in the interior of the simplex of some affine basis, with a prescribed index type of
cardinality one more than the dimension (`AffineBasis.exists_mem_interior_convexHull`). Such a
space also contains simplices so large that no set of a given diameter meets all their facets
(`TauCeti.exists_affineBasis_forall_exists_disjoint`).

## Main results

* `Affine.Triangle.isoscelesAt_iff_forall_dist_eq` characterizes an apex by equal legs.
* `Affine.Triangle.isosceles_iff_not_scalene` characterizes triangles with an apex.
* `Affine.Triangle.equilateral_iff_isoscelesAt_and_isoscelesAt` detects nonunique apexes.
* `Similar.isoscelesAt_iff` transports apex indices between similar triangles.
* `Affine.Triangle.dist_points_le`: a triangle with sides at most `δ` has all distances between
  its vertices at most `δ`.
* `Affine.Simplex.interior_closedInterior`: the topological interior of a full-dimensional closed
  simplex of positive dimension is its open simplex.
* `Affine.Simplex.frontier_interior_closedInterior`: the frontier of the topological interior of
  a closed simplex spanning the ambient affine space is the union of its closed facets; the
  interior of any closed simplex is bounded.
* `AffineBasis.mem_frontier_convexHull_iff`: a point lies on the frontier of the simplex spanned by
  an affine basis iff its barycentric coordinates are nonnegative and one of them vanishes.
* `AffineBasis.exists_mem_interior_convexHull`: a finite-dimensional real normed space has an
  affine basis, indexed by any type of the right size, whose simplex has a given point in its
  interior.
* `TauCeti.exists_affineBasis_forall_exists_disjoint`: a finite-dimensional real normed space
  contains simplices so large that no set of diameter at most `D` meets all their facets.
* `Affine.Simplex.finite_of_affineSpan_eq_top`: a coordinate space spanned by a simplex has finitely
  many coordinates.
* `Affine.Simplex.closedInterior_faceOpposite_subset_closure_setOf_coord_pos`: the relative
  interior of a facet of such a simplex, described by barycentric coordinates, is dense in the
  closed facet.

## References

* [Tau Ceti PR #66631](https://github.com/TauCetiProject/TauCeti/pull/66631), which proves the
  density of the relative interior of a facet for the cells of a simplicial mesh; the proof here
  follows that argument.
-/

public section

namespace Affine.Triangle

section Isosceles

variable {i j k : Fin 3}

variable {R V P : Type*} [Ring R] [SeminormedAddCommGroup V] [PseudoMetricSpace P]
  [Module R V] [NormedAddTorsor V P]

/-- The two legs from vertex `i` have equal length. -/
def IsoscelesAt (t : Triangle R P) (i : Fin 3) : Prop :=
  Function.IsConstOn (fun j ↦ dist (t.points i) (t.points j)) {j | i ≠ j}

/-- An isosceles triangle has at least one apex. This includes equilateral triangles. -/
def Isosceles (t : Triangle R P) : Prop :=
  ∃ i, t.IsoscelesAt i

variable {t : Triangle R P}

lemma isosceles_iff_exists_isoscelesAt : t.Isosceles ↔ ∃ i, t.IsoscelesAt i := (Iff.rfl)

/-- An apex is equidistant from any two vertices distinct from it. -/
lemma isoscelesAt_iff_forall_dist_eq :
    t.IsoscelesAt i ↔ ∀ ⦃j⦄, i ≠ j → ∀ ⦃k⦄, i ≠ k →
      dist (t.points i) (t.points j) = dist (t.points i) (t.points k) := (Iff.rfl)

lemma IsoscelesAt.dist_eq (h : t.IsoscelesAt i) (hij : i ≠ j) (hik : i ≠ k) :
    dist (t.points i) (t.points j) = dist (t.points i) (t.points k) :=
  h hij hik

/-- It suffices to compare the legs in either order. -/
lemma isoscelesAt_iff_dist_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t.IsoscelesAt i ↔ dist (t.points i) (t.points j) = dist (t.points i) (t.points k) := by
  have h : {a | i ≠ a} = ({j, k} : Set (Fin 3)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [IsoscelesAt, h, Function.isConstOn_pair]

/-- The existence of an apex is precisely the failure of Mathlib's scalene condition. -/
lemma isosceles_iff_not_scalene : t.Isosceles ↔ ¬t.Scalene := by
  rw [isosceles_iff_exists_isoscelesAt, Fin.exists_fin_succ, Fin.exists_fin_two,
    scalene_iff_dist_ne_and_dist_ne_and_dist_ne]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [show (0 : Fin 2).succ = 1 by decide, show (1 : Fin 2).succ = 2 by decide]
  rw [isoscelesAt_iff_dist_eq h01 h02 h12, isoscelesAt_iff_dist_eq h01.symm h12 h02,
    isoscelesAt_iff_dist_eq h02.symm h12.symm h01]
  simp only [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2)]
  tauto

/-- Every vertex of an equilateral triangle is an apex. -/
lemma _root_.Affine.Simplex.Equilateral.isoscelesAt (h : t.Equilateral) (i : Fin 3) :
    t.IsoscelesAt i :=
  fun _ hij _ hik ↦ h.dist_eq hij hik

/-- Two specified distinct vertices are both apexes exactly in the equilateral case. -/
lemma equilateral_iff_isoscelesAt_and_isoscelesAt (hij : i ≠ j) :
    t.Equilateral ↔ t.IsoscelesAt i ∧ t.IsoscelesAt j := by
  refine ⟨fun h ↦ ⟨h.isoscelesAt i, h.isoscelesAt j⟩, fun ⟨hi, hj⟩ ↦ ?_⟩
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  rw [equilateral_iff_dist_eq_and_dist_eq hij hki.symm hkj.symm]
  exact ⟨hi.dist_eq hij hki.symm, (dist_comm _ _).trans (hj.dist_eq hij.symm hkj.symm)⟩

/-- A non-equilateral isosceles triangle has a unique apex. -/
lemma Isosceles.existsUnique_isoscelesAt (h : t.Isosceles) (hne : ¬t.Equilateral) :
    ∃! i, t.IsoscelesAt i := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi, fun j hj ↦ by
    by_contra hji
    exact hne ((equilateral_iff_isoscelesAt_and_isoscelesAt hji).mpr ⟨hj, hi⟩)⟩

/-- Relabelling transports the apex along the same permutation. -/
@[simp] lemma isoscelesAt_reindex_iff (e : Equiv.Perm (Fin 3)) :
    IsoscelesAt (t.reindex e) i ↔ t.IsoscelesAt (e.symm i) := by
  constructor
  · intro h j hj k hk
    have hj' : i ≠ e j := fun he ↦ hj (e.symm_apply_eq.mpr he)
    have hk' : i ≠ e k := fun he ↦ hk (e.symm_apply_eq.mpr he)
    simpa using h.dist_eq hj' hk'
  · intro h j hj k hk
    simpa using h.dist_eq (e.symm.injective.ne hj) (e.symm.injective.ne hk)

@[simp] lemma isosceles_reindex_iff (e : Equiv.Perm (Fin 3)) :
    Isosceles (t.reindex e) ↔ t.Isosceles := by
  simp only [isosceles_iff_exists_isoscelesAt, isoscelesAt_reindex_iff, e.symm.exists_congr_right]

variable {S W Q : Type*} [Ring S] [SeminormedAddCommGroup W] [PseudoMetricSpace Q]
  [Module S W] [NormedAddTorsor W Q] {u : Triangle S Q}

/-- Similar vertex families have the same apex indices. -/
lemma _root_.Similar.isoscelesAt_iff (h : Similar t.points u.points) :
    t.IsoscelesAt i ↔ u.IsoscelesAt i := by
  obtain ⟨r, hr, hd⟩ := h.exists_pos_dist_eq
  simp only [isoscelesAt_iff_forall_dist_eq, hd, mul_right_inj' hr.ne']

lemma _root_.Similar.isosceles_iff (h : Similar t.points u.points) :
    t.Isosceles ↔ u.Isosceles :=
  exists_congr fun _ ↦ h.isoscelesAt_iff

end Isosceles

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  [PseudoMetricSpace P]

/-- A triangle whose three sides have length at most `δ` has all distances between its vertices
at most `δ`. -/
theorem dist_points_le {t : Triangle k P} {x y z : P} (ht : t.points = ![x, y, z]) {δ : ℝ}
    (hxy : dist x y ≤ δ) (hxz : dist x z ≤ δ) (hyz : dist y z ≤ δ) (i j : Fin 3) :
    dist (t.points i) (t.points j) ≤ δ := by
  rw [ht]
  fin_cases i <;> fin_cases j <;>
    first
    | simpa using (dist_nonneg.trans hxy)
    | simpa using hxy
    | simpa using hxz
    | simpa using hyz
    | simpa [dist_comm] using hxy
    | simpa [dist_comm] using hxz
    | simpa [dist_comm] using hyz

end Affine.Triangle

namespace Affine.Simplex

open Set Filter Topology

/-- A coordinate space `PiLp p (fun _ : ι ↦ k)`, such as `EuclideanSpace ℝ ι`, spanned by a simplex
has finitely many coordinates. -/
theorem finite_of_affineSpan_eq_top {k ι : Type*} [DivisionRing k] {p : ENNReal} {n : ℕ}
    (K : Simplex k (PiLp p fun _ : ι ↦ k) n) (hK : affineSpan k (range K.points) = ⊤) :
    Finite ι := by
  classical
  have := (K.affineBasis hK).finiteDimensional
  exact (PiLp.linearIndependent_single_one (ι := ι) p k).finite

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The topological interior of the closed simplex spanned by an affine basis of a real normed
affine space is the open simplex. In dimension `0` the closed simplex is the whole one-point space
while the open simplex is empty, so the dimension is assumed positive. -/
theorem interior_closedInterior {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (hs : affineSpan ℝ (range s.points) = ⊤) : interior s.closedInterior = s.interior := by
  let b := s.affineBasis hs
  have hb : ⇑b = s.points := s.coe_affineBasis hs
  have : FiniteDimensional ℝ V := b.finiteDimensional
  -- Both sets are cut out by conditions on the barycentric coordinates of `b`.
  have hcoord (I : Set ℝ) : s.setInterior I = ⋂ i, b.coord i ⁻¹' I := by
    ext x
    rw [mem_iInter, ← b.affineCombination_coord_eq_self x, hb,
      affineCombination_mem_setInterior_iff (b.sum_coord_apply_eq_one x)]
    simp_rw [mem_preimage, ← hb, b.affineCombination_coord_eq_self]
  rw [Simplex.closedInterior, Simplex.interior, hcoord, hcoord, interior_iInter_of_finite]
  simp_rw [← (isOpenMap_barycentric_coord b _).preimage_interior_eq_interior_preimage
    (continuous_barycentric_coord b _), interior_Icc]

/-- The open cell of a simplex: the topological interior of the closed simplex, as an open set. -/
def cellOpen {n : ℕ} (K : Simplex ℝ P n) : TopologicalSpace.Opens P :=
  ⟨interior K.closedInterior, isOpen_interior⟩

/-- The underlying set of the open cell. -/
@[simp]
theorem coe_cellOpen {n : ℕ} (K : Simplex ℝ P n) :
    (K.cellOpen : Set P) = interior K.closedInterior :=
  (rfl)

/-- The topological interior of a closed simplex is bounded. -/
theorem isBounded_interior_closedInterior {n : ℕ} (K : Simplex ℝ P n) :
    Bornology.IsBounded (interior K.closedInterior) :=
  K.isCompact_closedInterior.isBounded.subset interior_subset

/-- The frontier of the topological interior of a closed simplex of positive dimension spanning
the ambient affine space is the union of its closed facets. -/
theorem frontier_interior_closedInterior {n : ℕ} [NeZero n] (K : Simplex ℝ P n)
    (hK : affineSpan ℝ (range K.points) = ⊤) :
    frontier (interior K.closedInterior) = ⋃ i, (K.faceOpposite i).closedInterior := by
  -- Transport the simplex to the vector space `V`, where the closed simplex is convex.
  let e := (AffineIsometryEquiv.vaddConst ℝ (K.points 0)).symm
  let f := e.toAffineEquiv.toAffineMap
  have hf : Function.Injective f := e.injective
  let L := K.map f hf
  have hL : affineSpan ℝ (range L.points) = ⊤ := by
    dsimp only [L]
    rw [Simplex.map_points, range_comp]
    exact f.span_eq_top_of_surjective e.surjective hK
  have : FiniteDimensional ℝ V := (L.affineBasis hL).finiteDimensional
  have hne : (interior L.closedInterior).Nonempty := by
    rw [← L.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact hL
  have hconv : Convex ℝ L.closedInterior := by
    rw [← L.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hLeq : frontier (interior L.closedInterior) = ⋃ i, (L.faceOpposite i).closedInterior := by
    rw [isOpen_interior.frontier_eq,
      hconv.closure_interior_eq_closure_of_nonempty_interior hne,
      L.isCompact_closedInterior.isClosed.closure_eq,
      L.interior_closedInterior hL, L.closedInterior_sdiff_interior]
  apply (image_injective.mpr e.injective)
  rw [← AffineIsometryEquiv.coe_toHomeomorph e]
  rw [e.toHomeomorph.image_frontier, e.toHomeomorph.image_interior, image_iUnion]
  have hfe : ⇑f = ⇑e := by
    dsimp only [f]
    rw [AffineEquiv.coe_toAffineMap, AffineIsometryEquiv.coe_toAffineEquiv]
  rw [AffineIsometryEquiv.coe_toHomeomorph, ← hfe, ← K.closedInterior_map hf]
  simp_rw [← closedInterior_map _ hf, ← faceOpposite_map]
  exact hLeq

/-- Every closed facet of a simplex spanning the ambient affine space lies in the frontier of
the topological interior of the closed simplex. -/
theorem closedInterior_faceOpposite_subset_frontier_interior_closedInterior {n : ℕ}
    (K : Simplex ℝ P (n + 1)) (hK : affineSpan ℝ (range K.points) = ⊤)
    (i : Fin (n + 2)) :
    (K.faceOpposite i).closedInterior ⊆ frontier (interior K.closedInterior) := by
  rw [K.frontier_interior_closedInterior hK]
  exact subset_iUnion (fun j ↦ (K.faceOpposite j).closedInterior) i

/-- The relative interior of a facet of a simplex spanning the ambient affine space is dense in the
closed facet. It consists of the points whose barycentric coordinate at the opposite vertex
vanishes and whose other coordinates are positive. This form also covers the facets of a segment,
which are single vertices and have empty `Affine.Simplex.interior`. -/
theorem closedInterior_faceOpposite_subset_closure_setOf_coord_pos {n : ℕ} [NeZero n]
    (K : Simplex ℝ P n) (hK : affineSpan ℝ (range K.points) = ⊤) (i : Fin (n + 1)) :
    (K.faceOpposite i).closedInterior ⊆ closure {x | (K.affineBasis hK).coord i x = 0 ∧
      ∀ j, j ≠ i → 0 < (K.affineBasis hK).coord j x} := by
  intro x hx
  obtain ⟨hx0, hxi⟩ := (K.mem_closedInterior_faceOpposite_iff_coord hK i).mp hx
  have hc := K.coord_affineBasis_faceOppositeCentroid hK i
  -- The points of the segment from `x` to the centroid of the facet other than `x` lie in the
  -- relative interior, and they tend to `x`.
  have hlim : Tendsto (fun ε : ℝ ↦ AffineMap.lineMap x (K.faceOppositeCentroid i) ε) (𝓝[>] 0)
      (𝓝 x) := (AffineMap.tendsto_lineMap_zero x _).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hxi, hc]
    simp
  · rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hc, ite_eq_right hj]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε.2.le) (hx0 j))
      (mul_pos hε.1 (inv_pos.mpr hn))

end Affine.Simplex

namespace AffineBasis

open Set Topology

/-- The frontier of the simplex spanned by an affine basis `b` of a real normed space consists of
the points with nonnegative barycentric coordinates, one of which vanishes. -/
theorem mem_frontier_convexHull_iff {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : AffineBasis ι ℝ E) {y : E} :
    y ∈ frontier (convexHull ℝ (range b)) ↔ (∀ i, 0 ≤ b.coord i y) ∧ ∃ i, b.coord i y = 0 := by
  have hclosed : IsClosed (convexHull ℝ (range b)) :=
    ((finite_range b).isCompact_convexHull ℝ).isClosed
  rw [frontier, hclosed.closure_eq, b.interior_convexHull, b.convexHull_eq_nonneg_coord]
  simp only [mem_sdiff, mem_ofPred_eq, not_forall, not_lt]
  exact and_congr_right fun h => exists_congr fun i => (h i).ge_iff_eq'

/-- A finite-dimensional real normed space has an affine basis, indexed by any type with one more
element than the dimension, whose simplex has a given point `x` in its interior. -/
theorem exists_mem_interior_convexHull {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (h : Fintype.card ι = Module.finrank ℝ E + 1)
    (x : E) : ∃ b : AffineBasis ι ℝ E, x ∈ interior (convexHull ℝ (range b)) := by
  -- Reindex the `Fin`-indexed basis of Mathlib's `exists_mem_interior_convexHull_affineBasis`.
  obtain ⟨b, hb, -⟩ := exists_mem_interior_convexHull_affineBasis (Filter.univ_mem (f := 𝓝 x))
  refine ⟨b.reindex (Fintype.equivFinOfCardEq h).symm, ?_⟩
  simpa [AffineBasis.coe_reindex, EquivLike.range_comp] using hb

end AffineBasis

namespace TauCeti

open Set

/-- Every finite-dimensional real normed space contains simplices so large that no set of diameter
at most `D` meets all the facets. -/
theorem exists_affineBasis_forall_exists_disjoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (D : ℝ) :
    ∃ b : AffineBasis (Fin (Module.finrank ℝ E + 1)) ℝ E, ∀ s : Set E,
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) → ∃ i, Disjoint s (convexHull ℝ (b '' {i}ᶜ)) := by
  obtain ⟨b₀⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := E)
    (Fintype.card_fin (Module.finrank ℝ E + 1))
  choose K hK using fun i ↦ (b₀.coord i).lipschitzWith_of_finiteDimensional
  -- Dilate the simplex by a factor `R` which is large compared to the Lipschitz constants of the
  -- barycentric coordinates.
  obtain ⟨R, hR⟩ := exists_gt (max 0 (∑ i, K i * D))
  obtain ⟨hR₀, hRD⟩ := max_lt_iff.1 hR
  refine ⟨Units.mk0 R hR₀.ne' • b₀, fun s hs ↦ ?_⟩
  by_contra! h
  choose y hys hy using fun i ↦ not_disjoint_iff.1 (h i)
  have hcoord (i) : b₀.coord i (R⁻¹ • y i) = 0 := by
    simpa [Units.smul_def] using (AffineBasis.mem_affineSpan_image_iff _).1
      (convexHull_subset_affineSpan _ (hy i)) i (by simp)
  -- The barycentric coordinates of a point of `s` are too small to have sum `1`.
  have hsum := b₀.sum_coord_apply_eq_one (R⁻¹ • y 0)
  have hle (i) : b₀.coord i (R⁻¹ • y 0) ≤ R⁻¹ * (K i * D) := by
    calc b₀.coord i (R⁻¹ • y 0) ≤ dist (b₀.coord i (R⁻¹ • y 0)) (b₀.coord i (R⁻¹ • y i)) := by
          rw [hcoord, dist_zero_right]
          exact Real.le_norm_self _
      _ ≤ K i * dist (R⁻¹ • y 0) (R⁻¹ • y i) := (hK i).dist_le_mul _ _
      _ = R⁻¹ * (K i * dist (y 0) (y i)) := by
          rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hR₀.le)]
          ring
      _ ≤ R⁻¹ * (K i * D) := by
          gcongr
          exact hs _ (hys 0) _ (hys i)
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
  rw [hsum, ← Finset.mul_sum, ← div_eq_inv_mul, one_le_div hR₀] at this
  exact this.not_gt hRD

end TauCeti
