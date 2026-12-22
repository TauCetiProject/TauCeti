/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.InteriorAngle
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Frontier

/-!
# The outer boundary, the holes and the angle sum of a polygonal billiard table

The frontier of a polygonal table `P` consists of the boundaries of simple polygons
`P₀, …, P_h`. Exactly one of them, the *outer* one, bounds a region containing `P`
(`TauCeti.PolygonalTable.existsUnique_carrier_subset_filledHull`), and its index is
`TauCeti.PolygonalTable.outerIndex`. The other `h` polygons bound the holes, and `P` is the filled
region of the outer polygon minus the insides of the other ones
(`TauCeti.PolygonalTable.carrier_eq_filledHull_sdiff`).

The interior angle of `P` at a vertex of the outer polygon is the interior angle of this polygon,
and at a vertex of another polygon, of interior angle `α` there, it is `2 * π - α`. So for a table
with `n` vertices and `h` holes the interior angles sum to `(n - 2 + 2 * h) * π`
(`TauCeti.PolygonalTable.sum_interiorAngle`).

The proof that there is an outer polygon goes by adding to `P`, for each of the polygons, the side
of the polygon which does not contain `P`: near a point of the polygon, this side and `P` are
complementary sectors, so the union is open and closed, hence the whole plane. If there were no
outer polygon this union would be bounded.

## Main definitions

* `TauCeti.PolygonalTable.outerIndex`: the index of the outer polygon.

## Main results

* `TauCeti.PolygonalTable.existsUnique_carrier_subset_filledHull`: exactly one of the polygons
  bounds a region containing the table.
* `TauCeti.PolygonalTable.carrier_eq_filledHull_sdiff`: the table is the outer region minus the
  open holes.
* `TauCeti.PolygonalTable.interiorAngle_component`,
  `TauCeti.PolygonalTable.interiorAngle_component_of_ne`: the interior angles of the table in
  terms of those of the polygons.
* `TauCeti.PolygonalTable.sum_interiorAngle`: **the angle sum of a polygonal table**.

## References

* N. Chernov, R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs 127, AMS
  (2006), Chapter 2.
* C. Boldrighini, M. Keane, F. Marchetti, *Billiards in polygons*, Ann. Probab. 6 (1978),
  532–540, Section 2.
-/

public section

open Bornology Filter Set Topology
open scoped Real

namespace TauCeti

namespace PolygonalTable

variable (T : PolygonalTable) (i : Fin (T.numHoles + 1))

/-- The boundary of the `i`-th polygon is a Jordan curve. -/
private theorem isJordanCurve_boundary : IsJordanCurve ((T.component i).toPolygon.boundary ℝ) :=
  (T.component i).isSimple.isJordanCurve_boundary

/-- The boundary of the `i`-th polygon lies in the frontier of the table. -/
theorem boundary_component_subset_frontier :
    (T.component i).toPolygon.boundary ℝ ⊆ frontier T.carrier :=
  T.frontier_carrier ▸ subset_iUnion (fun i => (T.component i).toPolygon.boundary ℝ) i

/-- **A table lies on one side of each of its boundary polygons**: its interior lies in the inside
or in the outside of the polygon. -/
theorem interior_subset_filledHull_sdiff_or_subset_compl :
    interior T.carrier ⊆ filledHull ((T.component i).toPolygon.boundary ℝ) \
        (T.component i).toPolygon.boundary ℝ ∨
      interior T.carrier ⊆ (filledHull ((T.component i).toPolygon.boundary ℝ))ᶜ := by
  have hC := T.isJordanCurve_boundary i
  rw [← hC.interior_filledHull]
  refine T.isConnected_interior.isPreconnected.subset_interior_or_subset_compl_of_isClosed
    hC.isClosed.isClosed_filledHull ?_
  rw [hC.frontier_filledHull]
  exact disjoint_interior_frontier.mono_right (T.boundary_component_subset_frontier i)

/-- Near a point of the `i`-th polygon, the frontier of the table is this polygon. -/
private theorem eventually_mem_frontier_iff_boundary {p : ℂ}
    (hp : p ∈ (T.component i).toPolygon.boundary ℝ) :
    ∀ᶠ z in 𝓝 p, z ∈ frontier T.carrier ↔ z ∈ (T.component i).toPolygon.boundary ℝ := by
  have hK : IsClosed (⋃ j ∈ {j | j ≠ i}, (T.component j).toPolygon.boundary ℝ) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => (T.isJordanCurve_boundary j).isClosed
  have hpK : p ∉ ⋃ j ∈ {j | j ≠ i}, (T.component j).toPolygon.boundary ℝ := by
    simp only [mem_iUnion, not_exists]
    exact fun j hj hpj => Set.disjoint_left.1 (T.pairwise_disjoint_boundary hj) hpj hp
  filter_upwards [hK.isOpen_compl.mem_nhds hpK] with z hz
  refine ⟨fun hzf => ?_, fun h => T.boundary_component_subset_frontier i h⟩
  rw [T.frontier_carrier, mem_iUnion] at hzf
  obtain ⟨j, hj⟩ := hzf
  obtain rfl : j = i := by_contra fun hji => hz (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  exact hj

/-- At a point of the `i`-th polygon, the table is the filled region of the polygon or its closed
complement, according to the side of the polygon on which it lies, and the interior angles
correspond. -/
private theorem local_alternative {p : ℂ} (hp : p ∈ (T.component i).toPolygon.boundary ℝ) :
    ((∀ᶠ z in 𝓝 p, z ∈ T.carrier ↔ z ∈ filledHull ((T.component i).toPolygon.boundary ℝ)) ∧
      T.interiorAngle p = (ofSimplePolygon (T.component i)).interiorAngle p) ∨
    ((∀ᶠ z in 𝓝 p, z ∈ T.carrier ↔
        z ∈ closure (filledHull ((T.component i).toPolygon.boundary ℝ))ᶜ) ∧
      T.interiorAngle p = 2 * π - (ofSimplePolygon (T.component i)).interiorAngle p) := by
  set Q := ofSimplePolygon (T.component i)
  have hQf : frontier Q.carrier = (T.component i).toPolygon.boundary ℝ :=
    frontier_ofSimplePolygon_carrier _
  obtain ⟨u, hu⟩ := exists_isSectorAt_interiorAngle (T.boundary_component_subset_frontier i hp)
  obtain ⟨v, hv⟩ := exists_isSectorAt_interiorAngle (T := Q) (hQf ▸ hp)
  rcases hv.eq_or_eq_neg_of_frontier hu Q.isClosed_carrier T.isClosed_carrier (by
    filter_upwards [T.eventually_mem_frontier_iff_boundary i hp] with z hz
    rw [hz, hQf]) with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · refine .inl ⟨?_, h⟩
    filter_upwards [hu.eventually_mem_iff, hv.eventually_mem_iff] with z h₁ h₂
    rw [h₁, h, ← h₂, ofSimplePolygon_carrier]
  · refine .inr ⟨?_, h⟩
    filter_upwards [hu.eventually_mem_iff, hv.closure_compl.eventually_mem_iff] with z h₁ h₂
    rw [h₁, h, ← h₂, ofSimplePolygon_carrier]

/-- Near a frontier point there are interior points. -/
private theorem exists_mem_interior_of_eventually {p : ℂ} (hp : p ∈ frontier T.carrier)
    {q : ℂ → Prop} (hq : ∀ᶠ z in 𝓝 p, q z) : ∃ z ∈ interior T.carrier, q z := by
  have hcl : p ∈ closure (interior T.carrier) :=
    T.closure_interior.symm ▸ T.isClosed_carrier.frontier_subset hp
  obtain ⟨z, hz, hzi⟩ := mem_closure_iff_nhds.1 hcl _ hq
  exact ⟨z, hzi, hz⟩

variable {i} in
/-- Near a point of a polygon whose filled region contains the table, the table is this region. -/
private theorem local_of_subset
    (hi : T.carrier ⊆ filledHull ((T.component i).toPolygon.boundary ℝ)) {p : ℂ}
    (hp : p ∈ (T.component i).toPolygon.boundary ℝ) :
    (∀ᶠ z in 𝓝 p, z ∈ T.carrier ↔ z ∈ filledHull ((T.component i).toPolygon.boundary ℝ)) ∧
      T.interiorAngle p = (ofSimplePolygon (T.component i)).interiorAngle p := by
  refine (T.local_alternative i hp).resolve_right fun ⟨h, _⟩ => ?_
  obtain ⟨z, hzi, hz⟩ :=
    T.exists_mem_interior_of_eventually (T.boundary_component_subset_frontier i hp) h
  have hzc := hz.1 (interior_subset hzi)
  rw [closure_compl] at hzc
  exact hzc (interior_mono hi hzi)

variable {i} in
/-- Near a point of a polygon whose filled region does not contain the table, the table is the
closed complement of this region. -/
private theorem local_of_not_subset
    (hi : ¬ T.carrier ⊆ filledHull ((T.component i).toPolygon.boundary ℝ)) {p : ℂ}
    (hp : p ∈ (T.component i).toPolygon.boundary ℝ) :
    (∀ᶠ z in 𝓝 p, z ∈ T.carrier ↔
        z ∈ closure (filledHull ((T.component i).toPolygon.boundary ℝ))ᶜ) ∧
      T.interiorAngle p = 2 * π - (ofSimplePolygon (T.component i)).interiorAngle p := by
  refine (T.local_alternative i hp).resolve_left fun ⟨h, _⟩ => ?_
  obtain ⟨z, hzi, hz⟩ :=
    T.exists_mem_interior_of_eventually (T.boundary_component_subset_frontier i hp) h
  rcases T.interior_subset_filledHull_sdiff_or_subset_compl i with h' | h'
  · refine hi ?_
    rw [← T.closure_interior]
    exact closure_minimal (h'.trans sdiff_subset)
      (T.isJordanCurve_boundary i).isClosed.isClosed_filledHull
  · exact h' hzi (hz.1 (interior_subset hzi))

open Classical in
/-- The closed side of the `i`-th polygon which does not contain the table. -/
private noncomputable def farSide (i : Fin (T.numHoles + 1)) : Set ℂ :=
  if T.carrier ⊆ filledHull ((T.component i).toPolygon.boundary ℝ) then
    closure (filledHull ((T.component i).toPolygon.boundary ℝ))ᶜ
  else filledHull ((T.component i).toPolygon.boundary ℝ)

private theorem isClosed_farSide : IsClosed (T.farSide i) := by
  rw [farSide]
  split_ifs
  · exact isClosed_closure
  · exact (T.isJordanCurve_boundary i).isClosed.isClosed_filledHull

private theorem frontier_farSide_subset :
    frontier (T.farSide i) ⊆ (T.component i).toPolygon.boundary ℝ := by
  have hC := T.isJordanCurve_boundary i
  rw [farSide]
  split_ifs
  · exact frontier_closure_subset.trans (by rw [frontier_compl, hC.frontier_filledHull])
  · rw [hC.frontier_filledHull]

/-- Near a point of the `i`-th polygon, the table and the far side of the polygon cover the
plane. -/
private theorem eventually_mem_union_farSide {p : ℂ}
    (hp : p ∈ (T.component i).toPolygon.boundary ℝ) :
    ∀ᶠ z in 𝓝 p, z ∈ T.carrier ∪ T.farSide i := by
  rw [farSide]
  split_ifs with hi
  · filter_upwards [(T.local_of_subset hi hp).1] with z hz
    exact (em _).imp hz.2 fun h => subset_closure h
  · filter_upwards [(T.local_of_not_subset hi hp).1] with z hz
    exact (em _).symm.imp (fun h => hz.2 (subset_closure h)) id

/-- The table and the far sides of its boundary polygons cover the plane: their union is open and
closed. -/
private theorem carrier_union_iUnion_farSide : T.carrier ∪ ⋃ i, T.farSide i = univ := by
  refine IsClopen.eq_univ ⟨T.isClosed_carrier.union
    (isClosed_iUnion_of_finite T.isClosed_farSide), isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    (T.nonempty_interior.mono (interior_subset.trans subset_union_left))
  have hpoly (i) (hxi : x ∈ (T.component i).toPolygon.boundary ℝ) :
      T.carrier ∪ ⋃ i, T.farSide i ∈ 𝓝 x := by
    filter_upwards [T.eventually_mem_union_farSide i hxi] with z hz
    exact hz.imp_right (mem_iUnion_of_mem i)
  rcases hx with hx | hx
  · by_cases hxf : x ∈ frontier T.carrier
    · rw [T.frontier_carrier, mem_iUnion] at hxf
      obtain ⟨i, hi⟩ := hxf
      exact hpoly i hi
    · exact mem_of_superset (mem_interior_iff_mem_nhds.1
        (by rw [← self_sdiff_frontier]; exact ⟨hx, hxf⟩)) subset_union_left
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    by_cases hxf : x ∈ frontier (T.farSide i)
    · exact hpoly i (T.frontier_farSide_subset i hxf)
    · exact mem_of_superset (mem_interior_iff_mem_nhds.1
        (by rw [← self_sdiff_frontier]; exact ⟨hi, hxf⟩))
        ((subset_iUnion T.farSide i).trans subset_union_right)

/-- The filled regions of two different polygons, both containing the table, would lie strictly
inside each other. -/
private theorem eq_of_carrier_subset_filledHull {i j : Fin (T.numHoles + 1)}
    (hi : T.carrier ⊆ filledHull ((T.component i).toPolygon.boundary ℝ))
    (hj : T.carrier ⊆ filledHull ((T.component j).toPolygon.boundary ℝ)) : i = j := by
  by_contra hij
  have key {i j : Fin (T.numHoles + 1)} (hij : i ≠ j)
      (hi : T.carrier ⊆ filledHull ((T.component i).toPolygon.boundary ℝ)) :
      filledHull ((T.component j).toPolygon.boundary ℝ) ⊆
        filledHull ((T.component i).toPolygon.boundary ℝ) \
          (T.component i).toPolygon.boundary ℝ :=
    (T.isJordanCurve_boundary i).filledHull_subset_filledHull_sdiff fun x hx =>
      ⟨hi (T.isClosed_carrier.frontier_subset (T.boundary_component_subset_frontier j hx)),
        fun hxi => Set.disjoint_left.1 (T.pairwise_disjoint_boundary hij) hxi hx⟩
  obtain ⟨x, hx⟩ := (T.isJordanCurve_boundary i).nonempty
  exact (key hij hi (key (Ne.symm hij) hj (subset_filledHull hx)).1).2 hx

/-- **Exactly one of the boundary polygons of a table bounds a region containing the table.** -/
theorem existsUnique_carrier_subset_filledHull :
    ∃! i, T.carrier ⊆ filledHull ((T.component i).toPolygon.boundary ℝ) := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ => T.eq_of_carrier_subset_filledHull
  by_contra! h
  -- Otherwise the plane would be covered by bounded sets.
  have hb : IsBounded (T.carrier ∪ ⋃ i, T.farSide i) := by
    refine T.isCompact_carrier.isBounded.union (isBounded_iUnion.2 fun i => ?_)
    rw [farSide, ite_eq_right (h i)]
    exact isBounded_filledHull.2 (T.isJordanCurve_boundary i).isCompact.isBounded
  rw [carrier_union_iUnion_farSide] at hb
  exact NormedSpace.unbounded_univ ℂ ℂ hb

/-- The index of the **outer polygon** of a table: the boundary polygon whose filled region
contains the table. The other polygons bound the holes. -/
noncomputable def outerIndex : Fin (T.numHoles + 1) :=
  T.existsUnique_carrier_subset_filledHull.choose

/-- The table lies in the filled region of its outer polygon. -/
theorem carrier_subset_filledHull_outerIndex :
    T.carrier ⊆ filledHull ((T.component T.outerIndex).toPolygon.boundary ℝ) :=
  T.existsUnique_carrier_subset_filledHull.choose_spec.1

variable {T i} in
/-- The outer polygon is the only one whose filled region contains the table. -/
theorem carrier_subset_filledHull_iff :
    T.carrier ⊆ filledHull ((T.component i).toPolygon.boundary ℝ) ↔ i = T.outerIndex :=
  ⟨fun h => T.eq_of_carrier_subset_filledHull h T.carrier_subset_filledHull_outerIndex,
    fun h => h ▸ T.carrier_subset_filledHull_outerIndex⟩

variable {T i} in
/-- The table misses the inside of every polygon other than the outer one. -/
theorem disjoint_carrier_filledHull_sdiff (hi : i ≠ T.outerIndex) :
    Disjoint T.carrier (filledHull ((T.component i).toPolygon.boundary ℝ) \
      (T.component i).toPolygon.boundary ℝ) := by
  have hC := T.isJordanCurve_boundary i
  have h := (T.interior_subset_filledHull_sdiff_or_subset_compl i).resolve_left fun h =>
    hi (carrier_subset_filledHull_iff.1 (by
      rw [← T.closure_interior]
      exact closure_minimal (h.trans sdiff_subset) hC.isClosed.isClosed_filledHull))
  rw [← disjoint_compl_right_iff_subset, compl_compl] at h
  rw [← T.closure_interior]
  exact (h.mono_right sdiff_subset).closure_left hC.isClosed.isOpen_filledHull_sdiff

/-- **A polygonal table is the filled region of its outer polygon minus the open holes**, the
insides of the other polygons. -/
theorem carrier_eq_filledHull_sdiff :
    T.carrier = filledHull ((T.component T.outerIndex).toPolygon.boundary ℝ) \
      ⋃ i ∈ {i | i ≠ T.outerIndex}, (filledHull ((T.component i).toPolygon.boundary ℝ) \
        (T.component i).toPolygon.boundary ℝ) := by
  refine Subset.antisymm (fun x hx => ⟨T.carrier_subset_filledHull_outerIndex hx, fun h => ?_⟩)
    fun x ⟨hx, hxh⟩ => ?_
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (disjoint_carrier_filledHull_sdiff hi) hx hxi
  by_contra hxT
  have hxf (i) : x ∉ (T.component i).toPolygon.boundary ℝ := fun h =>
    hxT (T.isClosed_carrier.frontier_subset (T.boundary_component_subset_frontier i h))
  obtain ⟨i, hi⟩ := mem_iUnion.1
    ((T.carrier_union_iUnion_farSide.ge (mem_univ x)).resolve_left hxT)
  rw [farSide] at hi
  split_ifs at hi with h
  · obtain rfl := carrier_subset_filledHull_iff.1 h
    rw [(T.isJordanCurve_boundary _).closure_compl_filledHull] at hi
    exact hi ⟨hx, hxf _⟩
  · exact hxh (mem_iUnion₂.2 ⟨i, fun h' => h (carrier_subset_filledHull_iff.2 h'), hi, hxf i⟩)

/-- **The interior angle of a table at a point of its outer polygon** is the interior angle of the
polygon. -/
theorem interiorAngle_component {p : ℂ}
    (hp : p ∈ (T.component T.outerIndex).toPolygon.boundary ℝ) :
    T.interiorAngle p = (ofSimplePolygon (T.component T.outerIndex)).interiorAngle p :=
  (T.local_of_subset T.carrier_subset_filledHull_outerIndex hp).2

variable {T i} in
/-- **The interior angle of a table at a point of a hole** is `2 * π` minus the interior angle of
the polygon bounding the hole. -/
theorem interiorAngle_component_of_ne (hi : i ≠ T.outerIndex) {p : ℂ}
    (hp : p ∈ (T.component i).toPolygon.boundary ℝ) :
    T.interiorAngle p = 2 * π - (ofSimplePolygon (T.component i)).interiorAngle p :=
  (T.local_of_not_subset (fun h => hi (carrier_subset_filledHull_iff.1 h)) hp).2

/-- **The angle sum of a polygonal table**: the interior angles of a table with `n` vertices and
`h` holes sum to `(n - 2 + 2 * h) * π`. The vertices are indexed by the sides starting there. -/
theorem sum_interiorAngle :
    ∑ s : T.Side, T.interiorAngle s.start = (T.vertexSet.ncard - 2 + 2 * T.numHoles) * π := by
  have hmem (i) (j : Fin (T.component i).numVertices) :
      (T.component i).toPolygon j ∈ (T.component i).toPolygon.boundary ℝ :=
    (T.component i).toPolygon.apply_mem_boundary ℝ j
  have hhole (i) (hi : i ≠ T.outerIndex) :
      ∑ j, T.interiorAngle ((T.component i).toPolygon j) =
        ((T.component i).numVertices + 2) * π := by
    simp_rw [interiorAngle_component_of_ne hi (hmem i _), Finset.sum_sub_distrib,
      sum_interiorAngle_ofSimplePolygon, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have houter : ∑ j, T.interiorAngle ((T.component T.outerIndex).toPolygon j) =
      ((T.component T.outerIndex).numVertices - 2) * π := by
    simp_rw [T.interiorAngle_component (hmem _ _), sum_interiorAngle_ofSimplePolygon]
  rw [Fintype.sum_sigma, T.ncard_vertexSet, Fintype.card_sigma]
  simp only [Side.start_mk, Fintype.card_fin]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T.outerIndex), houter,
    Finset.sum_congr rfl fun i hi => hhole i (Finset.ne_of_mem_erase hi), ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ T.outerIndex)]
  push_cast
  simp only [nsmul_eq_mul]
  ring

/-- **The angle sum of a polygonal table, over its vertex set.** -/
theorem sum_vertexSet_interiorAngle :
    ∑ v ∈ T.finite_vertexSet.toFinset, T.interiorAngle v =
      (T.vertexSet.ncard - 2 + 2 * T.numHoles) * π := by
  rw [← T.sum_interiorAngle]
  refine (Finset.sum_bij (fun s _ => s.start) (fun s _ => ?_)
    (fun _ _ _ _ h => Side.start_injective T h) (fun v hv => ?_) fun _ _ => rfl).symm
  · exact T.finite_vertexSet.mem_toFinset.2 (s.start_mem_vertexSet T)
  · obtain ⟨s, hs⟩ := T.mem_vertexSet_iff.1 (T.finite_vertexSet.mem_toFinset.1 hv)
    exact ⟨s, Finset.mem_univ s, hs⟩

end PolygonalTable

end TauCeti
