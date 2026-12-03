/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Geometry.Toric.Delzant.Face
import TauCeti.Analysis.Convex.KreinMilman

/-!
# Edges of a Delzant polytope

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope (`TauCeti.Toric.IsDelzant`), with
primitive inward normals `u : ι → N` in an integral lattice `i : N →+ V`. At a vertex `v` the
normals `u j` of the facets through `v` form a basis of `N`, and the edge vectors `ε_j`
(`TauCeti.Toric.IsSmoothVertex.edgeBasis`) are the dual basis: `ε_j` pairs to `1` with `u j` and to
`0` with the other normals at `v`. This file describes the edges of `Δ`, the one-dimensional faces,
and the graph they form on the vertices.

**The edges at a vertex.** For each facet `j` through `v`, the face cut out by the other facets
through `v` is the segment `[v, w]` from `v` to a second vertex `w = v + t ε_j`, `t > 0`
(`TauCeti.Toric.IsDelzant.facetFace_diff_singleton_eq_segment`), the *other endpoint*
`TauCeti.Toric.IsDelzant.edgeEnd` of the edge leaving `v` along `ε_j`. Exactly one facet `j'` not
through `v` passes through `w`, and the facets through `w` are those through `v` with `j` exchanged
for `j'` (`TauCeti.Toric.IsDelzant.exists_activeSet_edgeEnd_eq_insert`). The endpoint is the only
vertex other than `v` on all the facets through `v` but `j`
(`TauCeti.Toric.IsDelzant.eq_edgeEnd_iff`), and the points of the edge lie on no facets but those
through its two ends (`TauCeti.Toric.IsDelzant.activeSet_subset_union_of_mem_facetFace`). The proof
maximizes `⟨·, u j⟩` over the compact face: the face lies on the ray `v + ℝ≥0 ε_j`
(`TauCeti.Toric.IsSmoothVertex.eq_add_smul_edgeBasis_of_mem_facetFace`), it contains `v + t ε_j` for
small `t > 0`, and a maximizing vertex lies on exactly `rank N` facets.

**The wall relation.** The normals at the two ends of an edge are related by

`u j' = -u j + ∑ k a_k u k`,  `a_k ∈ ℤ`,

the sum running over the facets `k ≠ j` through `v`
(`TauCeti.Toric.IsDelzant.add_eq_sum_of_mem_activeSet_edgeEnd`): the coordinate of `u j'` on `u j`
in the basis at `v` is `-1`
(`TauCeti.Toric.IsDelzant.basis_repr_eq_neg_one_of_mem_activeSet_edgeEnd`). It is an integer,
since the normals at `v` form a basis of `N`, and a unit, since so do the normals at `w`; it is
negative, since moving from `v` towards `w` the constraint `j'` becomes active. This is the
relation by which the divisor classes of the facets through `v` and through `w` are compared in
the facet presentation of the cohomology of the toric manifold of `Δ`.

**The edge graph.** Two vertices `v ≠ w` of a facet polyhedron are adjacent in its edge graph
`TauCeti.Toric.edgeGraph` when the face cut out by the facets through both of them is the segment
`[v, w]`. For a Delzant polytope the neighbours of `v` are exactly the endpoints of the edges at `v`
(`TauCeti.Toric.IsDelzant.edgeGraph_adj_iff`), one for each facet through `v`, so every vertex has
`rank N` neighbours (`TauCeti.Toric.IsDelzant.ncard_neighborSet_edgeGraph`). The edge graph is
connected (`TauCeti.Toric.IsDelzant.connected_edgeGraph`): for a direction `z` on which no edge
vector vanishes, a vertex at which every edge increases `z` is the unique minimum of `z` on `Δ`
(`TauCeti.Toric.IsSmoothVertex.eq_or_apply_lt_apply`), and from any other vertex some edge
descends, so that every vertex is joined to the minimum by a descending path.

## Main definitions

* `TauCeti.Toric.IsDelzant.edgeEnd`: the other endpoint of the edge leaving a vertex off a facet.
* `TauCeti.Toric.edgeGraph`: the edge graph on the vertices of a facet polyhedron.

## Main results

* `TauCeti.Toric.IsDelzant.facetFace_diff_singleton_eq_segment`: the edges at a vertex.
* `TauCeti.Toric.IsDelzant.exists_activeSet_edgeEnd_eq_insert`: one facet is exchanged along an
  edge.
* `TauCeti.Toric.IsDelzant.eq_edgeEnd_iff`: the endpoint of an edge, characterized.
* `TauCeti.Toric.IsDelzant.basis_repr_eq_neg_one_of_mem_activeSet_edgeEnd`,
  `TauCeti.Toric.IsDelzant.add_eq_sum_of_mem_activeSet_edgeEnd`: the wall relation.
* `TauCeti.Toric.IsDelzant.edgeGraph_adj_iff`,
  `TauCeti.Toric.IsDelzant.ncard_neighborSet_edgeGraph`: the neighbours of a vertex, `rank N` of
  them.
* `TauCeti.Toric.IsDelzant.connected_edgeGraph`: the edge graph is connected.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 28.
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Sections 2.5 and 5.2 (the wall relation and the cohomology ring).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Sections 2.5 and 3.5 (simple polytopes and their graphs).
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace TauCeti.Toric

variable {ι N V : Type*} [Finite ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {x y : StrongDual ℝ V}

/-! ### The cone of edges at a smooth vertex -/

namespace IsSmoothVertex

/-- **Comparing a point with a smooth vertex along a generic direction.** Let `z` be a direction on
which no edge vector at the smooth vertex `x` vanishes. If a point `y` of the polyhedron lies on
every facet `j` through `x` whose edge `ε_j` descends, `ε_j(z) < 0`, then `y = x` or
`⟨x, z⟩ < ⟨y, z⟩`. In particular a vertex at which every edge ascends is the unique minimum of
`⟨·, z⟩` on the polyhedron. -/
theorem eq_or_apply_lt_apply (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i) {z : V}
    (hz : ∀ j, hx.edgeBasis hi j z ≠ 0) (hy : y ∈ facetPolyhedron i u c)
    (hdesc : ∀ j, hx.edgeBasis hi j z < 0 → (j : ι) ∈ activeSet (facetPairing i u) c y) :
    y = x ∨ x z < y z := by
  classical
  have := Fintype.ofFinite (activeSet (facetPairing i u) c x)
  set b := hx.edgeBasis hi
  -- The coordinates of `y - x` in the edge basis are `⟨y, u j⟩ - c j ≥ 0`, and vanish on the
  -- descending edges, so every term of `⟨y - x, z⟩ = ∑ j, (⟨y, u j⟩ - c j) ε_j(z)` is `≥ 0`.
  have hrepr (j) : b.repr (y - x) j = y (i (u j)) - c j := by
    rw [hx.edgeBasis_repr, sub_apply, show x (i (u j)) = c j by
      simpa only [mem_activeSet, facetPairing_apply] using j.property]
  have hsum : (y - x) z = ∑ j, b.repr (y - x) j * b j z := by
    conv_lhs => rw [← b.sum_repr (y - x)]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  have hterm (j) : 0 ≤ b.repr (y - x) j * b j z := by
    rcases (hz j).lt_or_gt with hj | hj
    · rw [hrepr, show y (i (u j)) = c j by
        simpa only [mem_activeSet, facetPairing_apply] using hdesc j hj, sub_self, zero_mul]
    · exact mul_nonneg (by rw [hrepr]; exact sub_nonneg.2 (mem_facetPolyhedron.1 hy j)) hj.le
  rcases (Finset.sum_nonneg fun j _ ↦ hterm j).lt_or_eq with hlt | heq
  · rw [← hsum, sub_apply, sub_pos] at hlt
    exact Or.inr hlt
  · -- If the sum vanishes, so does every coordinate of `y - x`.
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).1 heq.symm
    refine Or.inl (sub_eq_zero.1 (b.repr.injective (Finsupp.ext fun j ↦ ?_)))
    rw [map_zero, Finsupp.zero_apply]
    exact (mul_eq_zero.1 (hzero j (Finset.mem_univ _))).resolve_right (hz j)

/-- **Faces through a smooth vertex lie on its edges.** A point `y` of the face cut out by the
facets through the smooth vertex `x` other than `j` is the point `x + (⟨y, u j⟩ - c j) ε_j` of the
edge ray leaving `x` along `ε_j`. -/
theorem eq_add_smul_edgeBasis_of_mem_facetFace (hx : IsSmoothVertex i u c x)
    (hi : IsIntegralLattice i) {j : activeSet (facetPairing i u) c x}
    (hy : y ∈ facetFace i u c (activeSet (facetPairing i u) c x \ {(j : ι)})) :
    y = x + (y (i (u j)) - c j) • hx.edgeBasis hi j := by
  classical
  rw [← sub_eq_iff_eq_add']
  refine (hx.edgeBasis hi).repr.injective (Finsupp.ext fun k ↦ ?_)
  have hxk : x (i (u k)) = c k := by
    simpa only [mem_activeSet, facetPairing_apply] using k.property
  rw [hx.edgeBasis_repr, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, sub_apply, hxk]
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [ite_eq_right hjk, smul_zero,
      (mem_facetFace.1 hy).2 k
        ⟨k.property, fun h ↦ hjk (Subtype.ext (mem_singleton_iff.1 h).symm)⟩,
      sub_self]

/-- **Leaving a smooth vertex along an edge.** For all small `t > 0`, the point `x + t ε_j` lies on
the face cut out by the facets through the smooth vertex `x` other than `j`. -/
theorem eventually_add_smul_edgeBasis_mem_facetFace (hx : IsSmoothVertex i u c x)
    (hi : IsIntegralLattice i) (hxP : x ∈ facetPolyhedron i u c)
    (j : activeSet (facetPairing i u) c x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • hx.edgeBasis hi j ∈
      facetFace i u c (activeSet (facetPairing i u) c x \ {(j : ι)}) := by
  classical
  have htend : Tendsto (fun t : ℝ ↦ x + t • hx.edgeBasis hi j) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous fun t : ℝ ↦ x + t • hx.edgeBasis hi j := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually (hx.eventually_mem_facetPolyhedron_iff hi hxP),
    self_mem_nhdsWithin] with t htP ht
  have he (k : activeSet (facetPairing i u) c x) :
      (x + t • hx.edgeBasis hi j) (i (u k)) = c k + if j = k then t else 0 := by
    rw [add_apply, smul_apply, hx.edgeBasis_apply hi,
      show x (i (u k)) = c k by
        simpa only [mem_activeSet, facetPairing_apply] using k.property]
    split_ifs <;> simp
  refine mem_facetFace.2 ⟨htP.2 ((hx.mem_hull_range_edgeBasis_iff hi _).2 fun k hk ↦ ?_),
    fun k hk ↦ ?_⟩
  · rw [add_sub_cancel_left, smul_apply, hx.edgeBasis_apply hi j ⟨k, hk⟩, smul_eq_mul]
    split_ifs
    exacts [by simpa using (mem_Ioi.1 ht).le, by simp]
  · rw [he ⟨k, hk.1⟩,
      ite_eq_right fun h ↦ hk.2 (mem_singleton_iff.2 (congr_arg Subtype.val h).symm), add_zero]

/-- The face cut out by the facets through a smooth vertex `x` other than `j` is the segment from
`x` to a point `w` of the face maximizing `⟨·, u j⟩` there, if `w` is not on the facet `j`. -/
private theorem facetFace_eq_segment_of_isMaxOn {x w : StrongDual ℝ V}
    (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i) (hxP : x ∈ facetPolyhedron i u c)
    {j : activeSet (facetPairing i u) c x}
    (hwF : w ∈ facetFace i u c (activeSet (facetPairing i u) c x \ {(j : ι)}))
    (hwmax : ∀ y ∈ facetFace i u c (activeSet (facetPairing i u) c x \ {(j : ι)}),
      y (i (u j)) ≤ w (i (u j)))
    (hjw : c j < w (i (u j))) :
    facetFace i u c (activeSet (facetPairing i u) c x \ {(j : ι)}) = segment ℝ x w := by
  refine Subset.antisymm (fun y hy ↦ ?_) ((convex_facetFace _).segment_subset
    (mem_facetFace.2 ⟨hxP, fun l hl ↦ by
      simpa only [mem_activeSet, facetPairing_apply] using hl.1⟩) hwF)
  -- A point `x + t ε_j` of the face has `0 ≤ t ≤ ⟨w, u j⟩ - c j`, so lies on the segment.
  set T := w (i (u j)) - c j
  have hT : 0 < T := sub_pos.2 hjw
  rw [segment_eq_image']
  refine ⟨(y (i (u j)) - c j) / T, ⟨div_nonneg
    (sub_nonneg.2 (mem_facetPolyhedron.1 (mem_facetFace.1 hy).1 j)) hT.le,
    (div_le_one hT).2 (sub_le_sub_right (hwmax y hy) _)⟩, ?_⟩
  dsimp only
  rw [show w - x = T • hx.edgeBasis hi j from
      sub_eq_of_eq_add' (hx.eq_add_smul_edgeBasis_of_mem_facetFace hi hwF),
    smul_smul, div_mul_cancel₀ _ hT.ne']
  exact (hx.eq_add_smul_edgeBasis_of_mem_facetFace hi hy).symm

end IsSmoothVertex

/-! ### The edges at a vertex of a Delzant polytope -/

namespace IsDelzant

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

omit hi in
/-- If a vertex `w` lies on all the facets through the vertex `v` but `j`, and not on `j`, then the
facets through `w` are those through `v` with `j` exchanged for one facet `j'` not through `v`:
both vertices lie on `rank N` facets. -/
private theorem exists_activeSet_eq_insert_of_subset {v w : StrongDual ℝ V}
    (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    (hw : w ∈ (facetPolyhedron i u c).extremePoints ℝ) {j : ι}
    (hjv : j ∈ activeSet (facetPairing i u) c v)
    (hsw : activeSet (facetPairing i u) c v \ {j} ⊆ activeSet (facetPairing i u) c w)
    (hjw : j ∉ activeSet (facetPairing i u) c w) :
    ∃ j' ∉ activeSet (facetPairing i u) c v,
      activeSet (facetPairing i u) c w = insert j' (activeSet (facetPairing i u) c v \ {j}) := by
  set s := activeSet (facetPairing i u) c v \ {j}
  have hscard : s.ncard + 1 = Module.finrank ℤ N := by
    rw [← (hΔ.isSmoothVertex v hv).ncard_activeSet]
    exact ncard_sdiff_singleton_add_one hjv
  have hcard : (activeSet (facetPairing i u) c w \ s).ncard = 1 := by
    rw [ncard_sdiff hsw, (hΔ.isSmoothVertex w hw).ncard_activeSet]
    omega
  obtain ⟨j', hj'⟩ := ncard_eq_one.1 hcard
  have hj'w : j' ∈ activeSet (facetPairing i u) c w ∧ j' ∉ s := by
    rw [← Set.mem_sdiff, hj']
    exact mem_singleton j'
  refine ⟨j', fun h ↦ hjw ?_, Subset.antisymm (fun l hl ↦ ?_) (insert_subset hj'w.1 hsw)⟩
  · obtain rfl : j' = j := by_contra fun hne ↦ hj'w.2 ⟨h, hne⟩
    exact hj'w.1
  · by_cases hls : l ∈ s
    · exact Or.inr hls
    · have : l ∈ activeSet (facetPairing i u) c w \ s := ⟨hl, hls⟩
      rw [hj'] at this
      exact Or.inl this

/-- **The edges at a vertex of a Delzant polytope.** Let `j` be a facet through the vertex `v`. The
face cut out by the other facets through `v` is a segment `[v, w]` to a second vertex `w` off the
facet `j`, and the facets through `w` are those through `v` with `j` exchanged for one facet `j'`
not through `v`. -/
private theorem exists_edge (v : (facetPolyhedron i u c).extremePoints ℝ)
    (j : activeSet (facetPairing i u) c v) :
    ∃ w : (facetPolyhedron i u c).extremePoints ℝ, c j < (w : StrongDual ℝ V) (i (u j)) ∧
      facetFace i u c (activeSet (facetPairing i u) c v \ {(j : ι)}) =
        segment ℝ (v : StrongDual ℝ V) w ∧
      ∃ j' ∉ activeSet (facetPairing i u) c v,
        activeSet (facetPairing i u) c w = insert j' (activeSet (facetPairing i u) c v \ {(j : ι)})
    := by
  classical
  have := hi.finiteDimensional
  set hv := hΔ.isSmoothVertex v v.property
  set s := activeSet (facetPairing i u) c v \ {(j : ι)}
  have hvΔ : (v : StrongDual ℝ V) ∈ facetPolyhedron i u c := extremePoints_subset v.property
  -- The face contains `v + t ε_j` for some `t > 0`.
  obtain ⟨t, hyF, ht⟩ :=
    ((hv.eventually_add_smul_edgeBasis_mem_facetFace hi hvΔ j).and self_mem_nhdsWithin).exists
  -- A vertex `w` of the compact face maximizing `⟨·, u j⟩` there; it exceeds `c j + t`.
  have hFc : IsCompact (facetFace i u c s) :=
    hΔ.isCompact.of_isClosed_subset (isClosed_facetFace s) (facetFace_subset_facetPolyhedron s)
  obtain ⟨w, hwext, hwmax⟩ :=
    hFc.exists_mem_extremePoints_isMaxOn ⟨_, hyF⟩ (ContinuousLinearMap.apply ℝ ℝ (i (u j)))
  have hwF := extremePoints_subset hwext
  have hwmax' : ∀ y ∈ facetFace i u c s, y (i (u j)) ≤ w (i (u j)) := fun y hy ↦ hwmax hy
  have hjw : c j < w (i (u j)) := by
    have hy := hwmax' _ hyF
    simp only [add_apply, smul_apply, hv.edgeBasis_apply hi, smul_eq_mul, ↓reduceIte, mul_one,
      show (v : StrongDual ℝ V) (i (u j)) = c j by
        simpa only [mem_activeSet, facetPairing_apply] using j.property] at hy
    linarith [mem_Ioi.1 ht]
  have hwext' := (isExtreme_facetFace s).extremePoints_subset_extremePoints hwext
  refine ⟨⟨w, hwext'⟩, hjw, hv.facetFace_eq_segment_of_isMaxOn hi hvΔ hwF hwmax' hjw,
    hΔ.exists_activeSet_eq_insert_of_subset v.property hwext' j.property
      (fun l hl ↦ by
        simpa only [mem_activeSet, facetPairing_apply] using (mem_facetFace.1 hwF).2 l hl)
      fun h ↦ hjw.ne' (by simpa only [mem_activeSet, facetPairing_apply] using h)⟩

/-- The **other endpoint** of the edge of a Delzant polytope leaving the vertex `v` off the facet
`j` through `v`, along the edge vector `ε_j`: the second vertex of the face cut out by the other
facets through `v` (`TauCeti.Toric.IsDelzant.facetFace_diff_singleton_eq_segment`). -/
def edgeEnd (v : (facetPolyhedron i u c).extremePoints ℝ) (j : activeSet (facetPairing i u) c v) :
    (facetPolyhedron i u c).extremePoints ℝ :=
  (hΔ.exists_edge hi v j).choose

variable {v : (facetPolyhedron i u c).extremePoints ℝ} {j : activeSet (facetPairing i u) c v}

/-- The endpoint of the edge leaving `v` off the facet `j` lies strictly inside the half-space of
`j`. -/
theorem lt_apply_edgeEnd : c j < (hΔ.edgeEnd hi v j : StrongDual ℝ V) (i (u j)) :=
  (hΔ.exists_edge hi v j).choose_spec.1

/-- **The edges at a vertex.** The face cut out by the facets through the vertex `v` other than `j`
is the segment from `v` to the endpoint of the edge leaving `v` off `j`. -/
theorem facetFace_diff_singleton_eq_segment :
    facetFace i u c (activeSet (facetPairing i u) c v \ {(j : ι)}) =
      segment ℝ (v : StrongDual ℝ V) (hΔ.edgeEnd hi v j) :=
  (hΔ.exists_edge hi v j).choose_spec.2.1

/-- **One facet is exchanged along an edge.** The facets through the endpoint of the edge leaving
`v` off `j` are those through `v`, with `j` replaced by a single facet `j'` not through `v`. -/
theorem exists_activeSet_edgeEnd_eq_insert :
    ∃ j' ∉ activeSet (facetPairing i u) c v, activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j) =
      insert j' (activeSet (facetPairing i u) c v \ {(j : ι)}) :=
  (hΔ.exists_edge hi v j).choose_spec.2.2

/-- The facets through `v` other than `j` pass through the endpoint of the edge leaving `v` off
`j`. -/
theorem diff_singleton_subset_activeSet_edgeEnd :
    activeSet (facetPairing i u) c v \ {(j : ι)} ⊆
      activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j) := by
  obtain ⟨j', -, h⟩ := hΔ.exists_activeSet_edgeEnd_eq_insert hi (v := v) (j := j)
  rw [h]
  exact subset_insert _ _

/-- The endpoint of the edge leaving `v` off `j` is not on the facet `j`. -/
theorem notMem_activeSet_edgeEnd : (j : ι) ∉ activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j) :=
  fun h ↦ (hΔ.lt_apply_edgeEnd hi).ne' (by simpa only [mem_activeSet, facetPairing_apply] using h)

/-- The two endpoints of an edge are distinct. -/
theorem edgeEnd_ne : hΔ.edgeEnd hi v j ≠ v := fun h ↦
  hΔ.notMem_activeSet_edgeEnd hi (by rw [h]; exact j.property)

/-- The endpoint `w` of the edge leaving `v` off `j` is `v + t ε_j`, where `t = ⟨w, u j⟩ - c j > 0`
(`TauCeti.Toric.IsDelzant.lt_apply_edgeEnd`). -/
theorem coe_edgeEnd_eq_add_smul :
    (hΔ.edgeEnd hi v j : StrongDual ℝ V) = v + ((hΔ.edgeEnd hi v j : StrongDual ℝ V) (i (u j)) -
      c j) • (hΔ.isSmoothVertex v v.property).edgeBasis hi j := by
  refine (hΔ.isSmoothVertex v v.property).eq_add_smul_edgeBasis_of_mem_facetFace hi ?_
  rw [hΔ.facetFace_diff_singleton_eq_segment hi]
  exact right_mem_segment ℝ _ _

/-- **The endpoint of an edge, characterized.** A vertex `w` is the endpoint of the edge leaving the
vertex `v` off the facet `j` exactly when `w ≠ v` and `w` lies on all the facets through `v` other
than `j`. -/
theorem eq_edgeEnd_iff {w : (facetPolyhedron i u c).extremePoints ℝ} :
    w = hΔ.edgeEnd hi v j ↔ w ≠ v ∧
      activeSet (facetPairing i u) c v \ {(j : ι)} ⊆ activeSet (facetPairing i u) c w := by
  refine ⟨by rintro rfl; exact ⟨hΔ.edgeEnd_ne hi, hΔ.diff_singleton_subset_activeSet_edgeEnd hi⟩,
    fun ⟨hne, hsub⟩ ↦ ?_⟩
  have hwF : (w : StrongDual ℝ V) ∈ segment ℝ (v : StrongDual ℝ V) (hΔ.edgeEnd hi v j) := by
    rw [← hΔ.facetFace_diff_singleton_eq_segment hi]
    exact mem_facetFace.2 ⟨extremePoints_subset w.property, fun l hl ↦ by
      simpa only [mem_activeSet, facetPairing_apply] using hsub hl⟩
  rcases (mem_extremePoints_iff_forall_segment.1 w.property).2 _ (extremePoints_subset v.property)
    _ (extremePoints_subset (hΔ.edgeEnd hi v j).property) hwF with h | h
  · exact absurd (Subtype.ext h.symm) hne
  · exact Subtype.ext h.symm

/-- **The facets meeting an edge.** A point of the edge leaving the vertex `v` off the facet `j`
lies only on facets through one of the two ends of the edge. -/
theorem activeSet_subset_union_of_mem_facetFace {x : StrongDual ℝ V}
    (hx : x ∈ facetFace i u c (activeSet (facetPairing i u) c v \ {(j : ι)})) :
    activeSet (facetPairing i u) c x ⊆
      activeSet (facetPairing i u) c v ∪ activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j) := by
  intro l hl
  rw [hΔ.facetFace_diff_singleton_eq_segment hi, ← insert_endpoints_openSegment] at hx
  rcases hx with rfl | rfl | hxo
  · exact Or.inl hl
  · exact Or.inr hl
  · have hP (y : StrongDual ℝ V) (hy : y ∈ facetPolyhedron i u c) :
        y ∈ polyhedron (facetPairing i u) c := by
      rwa [facetPolyhedron_eq_polyhedron] at hy
    exact Or.inl (mem_activeSet_of_mem_openSegment (hP _ (extremePoints_subset v.property))
      (hP _ (extremePoints_subset (hΔ.edgeEnd hi v j).property)) hxo hl).1

/-- The edges leaving a vertex off different facets end at different vertices. -/
theorem edgeEnd_injective : Function.Injective (hΔ.edgeEnd hi v) := fun j k h ↦ by
  by_contra hjk
  refine hΔ.notMem_activeSet_edgeEnd hi (j := j) ?_
  rw [h]
  exact hΔ.diff_singleton_subset_activeSet_edgeEnd hi
    ⟨j.property, fun h' ↦ hjk (Subtype.ext (mem_singleton_iff.1 h'))⟩

/-- The value of a linear functional `z` at the end of the edge leaving `v` along `ε_j` is below its
value at `v` exactly when `ε_j` descends, `ε_j(z) < 0`. -/
theorem apply_edgeEnd_lt_iff {z : V} :
    (hΔ.edgeEnd hi v j : StrongDual ℝ V) z < (v : StrongDual ℝ V) z ↔
      (hΔ.isSmoothVertex v v.property).edgeBasis hi j z < 0 := by
  have ht := sub_pos.2 (hΔ.lt_apply_edgeEnd hi (v := v) (j := j))
  conv_lhs => rw [hΔ.coe_edgeEnd_eq_add_smul hi]
  rw [add_apply, smul_apply, smul_eq_mul, add_lt_iff_neg_left]
  exact ⟨fun h ↦ neg_of_mul_neg_right h ht.le, fun h ↦ mul_neg_of_pos_of_neg ht h⟩

/-! ### The wall relation -/

/-- The edge vector `ε_j` at `v` is negative on the normal of the facet `j'` exchanged for `j`
along the edge: moving from `v` towards the endpoint of the edge, the constraint `j'` becomes
active. -/
private theorem edgeBasis_apply_neg_of_mem_activeSet_edgeEnd {j' : ι}
    (hj'w : j' ∈ activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j))
    (hj'v : j' ∉ activeSet (facetPairing i u) c v) :
    (hΔ.isSmoothVertex v v.property).edgeBasis hi j (i (u j')) < 0 := by
  have hvΔ : (v : StrongDual ℝ V) ∈ facetPolyhedron i u c := extremePoints_subset v.property
  have hlt : c j' < (v : StrongDual ℝ V) (i (u j')) :=
    (mem_facetPolyhedron.1 hvΔ j').lt_of_ne fun h ↦ hj'v (by
      simpa only [mem_activeSet, facetPairing_apply] using h.symm)
  have hw : (hΔ.edgeEnd hi v j : StrongDual ℝ V) (i (u j')) = c j' := by
    simpa only [mem_activeSet, facetPairing_apply] using hj'w
  have ht := sub_pos.2 (hΔ.lt_apply_edgeEnd hi (v := v) (j := j))
  rw [hΔ.coe_edgeEnd_eq_add_smul hi, add_apply, smul_apply, smul_eq_mul] at hw
  nlinarith

/-- **The wall relation.** If the facet `j` through the vertex `v` is exchanged for `j'` along the
edge leaving `v` off `j`, the coordinate of the normal `u j'` on `u j` in the basis of normals at
`v` is `-1`. -/
theorem basis_repr_eq_neg_one_of_mem_activeSet_edgeEnd {j' : ι}
    (hj'w : j' ∈ activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j))
    (hj'v : j' ∉ activeSet (facetPairing i u) c v) :
    (hΔ.isSmoothVertex v v.property).basis.repr (u j') j = -1 := by
  classical
  set hv := hΔ.isSmoothVertex v v.property
  set w := hΔ.edgeEnd hi v j
  set a := hv.basis.repr (u j') j
  -- The coordinate `a` is negative, being the value of `ε_j` on `u j'`.
  have hneg : a < 0 := by
    have h := hΔ.edgeBasis_apply_neg_of_mem_activeSet_edgeEnd hi hj'w hj'v
    rw [IsSmoothVertex.edgeBasis_eq_dualBasis, hi.dualBasis_apply_apply_eq_repr] at h
    exact_mod_cast h
  -- It divides `1`: the coordinate on `u j` takes values in `a ℤ` on the normals at `w`, which
  -- generate `N`, and the value `1` at `u j`.
  have hcoord (k : activeSet (facetPairing i u) c v) :
      hv.basis.coord j (u k) = if k = j then 1 else 0 := by
    rw [Module.Basis.coord_apply, hv.basis_repr_self, Finsupp.single_apply]
  have hspan : Submodule.span ℤ (u '' activeSet (facetPairing i u) c w) ≤
      Submodule.comap (hv.basis.coord j) (Ideal.span {a}) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨j'', hj''v, hw⟩ := hΔ.exists_activeSet_edgeEnd_eq_insert hi (v := v) (j := j)
    rw [show activeSet (facetPairing i u) c w = _ from hw] at hk
    rcases hk with rfl | hk
    · -- `k` is the facet exchanged for `j`, which is `j'`.
      have hk' : k = j' := by
        rw [show activeSet (facetPairing i u) c w = _ from hw] at hj'w
        exact (hj'w.resolve_right fun h ↦ hj'v h.1).symm
      subst hk'
      exact Ideal.mem_span_singleton_self a
    · rw [SetLike.mem_coe, Submodule.mem_comap, hcoord ⟨k, hk.1⟩,
        ite_eq_right fun h ↦ hk.2 (mem_singleton_iff.2 (congr_arg Subtype.val h))]
      exact zero_mem _
  have hdvd : a ∣ 1 := by
    have h := hspan ((isSmoothVertex_iff_linearIndepOn.1 (hΔ.isSmoothVertex w w.property)).2 ▸
      Submodule.mem_top (x := u j))
    rwa [Submodule.mem_comap, hcoord j, ite_eq_left rfl, Ideal.mem_span_singleton] at h
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hdvd) with h | h
  · exact absurd (h ▸ hneg) (by norm_num)
  · exact h

/-- **The wall relation**, with real coefficients: the edge vector `ε_j` at `v` takes the value
`-1` on the normal of the facet `j'` exchanged for `j` along the edge. -/
theorem edgeBasis_apply_eq_neg_one_of_mem_activeSet_edgeEnd {j' : ι}
    (hj'w : j' ∈ activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j))
    (hj'v : j' ∉ activeSet (facetPairing i u) c v) :
    (hΔ.isSmoothVertex v v.property).edgeBasis hi j (i (u j')) = -1 := by
  rw [IsSmoothVertex.edgeBasis_eq_dualBasis, hi.dualBasis_apply_apply_eq_repr,
    hΔ.basis_repr_eq_neg_one_of_mem_activeSet_edgeEnd hi hj'w hj'v]
  simp

/-- **The wall relation.** If the facet `j` through the vertex `v` is exchanged for `j'` along the
edge leaving `v` off `j`, then `u j' = -u j + ∑ a_k u k`, the sum over the other facets `k` through
`v`, with the integer coordinates `a_k` of `u j'` in the basis of normals at `v`. -/
theorem add_eq_sum_of_mem_activeSet_edgeEnd [DecidableEq ι]
    [Fintype (activeSet (facetPairing i u) c v)] {j' : ι}
    (hj'w : j' ∈ activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j))
    (hj'v : j' ∉ activeSet (facetPairing i u) c v) :
    u j' + u j = ∑ k ∈ Finset.univ.erase j,
      (hΔ.isSmoothVertex v v.property).basis.repr (u j') k • u k := by
  set hv := hΔ.isSmoothVertex v v.property
  conv_lhs => rw [← hv.basis.sum_repr (u j'), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hΔ.basis_repr_eq_neg_one_of_mem_activeSet_edgeEnd hi hj'w hj'v, hv.basis_apply,
    neg_one_zsmul]
  simp only [hv.basis_apply]
  abel

end IsDelzant

/-! ### The edge graph -/

omit [Finite ι] in
variable (i u c) in
/-- The **edge graph** of a facet polyhedron, on its vertices: two distinct vertices are adjacent
when the face cut out by the facets through both of them, the smallest face containing both, is the
segment joining them. -/
def edgeGraph : SimpleGraph ((facetPolyhedron i u c).extremePoints ℝ) where
  Adj v w := v ≠ w ∧ facetFace i u c (activeSet (facetPairing i u) c v ∩
    activeSet (facetPairing i u) c w) = segment ℝ (v : StrongDual ℝ V) w
  symm := ⟨fun v w h ↦ ⟨h.1.symm, by rw [inter_comm, segment_symm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

omit [Finite ι] in
/-- Unfolding `TauCeti.Toric.edgeGraph`. -/
theorem edgeGraph_adj {v w : (facetPolyhedron i u c).extremePoints ℝ} :
    (edgeGraph i u c).Adj v w ↔ v ≠ w ∧ facetFace i u c (activeSet (facetPairing i u) c v ∩
      activeSet (facetPairing i u) c w) = segment ℝ (v : StrongDual ℝ V) w :=
  Iff.rfl

namespace IsDelzant

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-- The endpoint of each edge at a vertex is adjacent to it in the edge graph. -/
theorem edgeGraph_adj_edgeEnd (v : (facetPolyhedron i u c).extremePoints ℝ)
    (j : activeSet (facetPairing i u) c v) : (edgeGraph i u c).Adj v (hΔ.edgeEnd hi v j) := by
  refine ⟨(hΔ.edgeEnd_ne hi).symm, ?_⟩
  obtain ⟨j', hj'v, h⟩ := hΔ.exists_activeSet_edgeEnd_eq_insert hi (v := v) (j := j)
  rw [h, ← hΔ.facetFace_diff_singleton_eq_segment hi]
  congr 1
  ext k
  simp only [mem_inter_iff, mem_insert_iff, Set.mem_sdiff]
  exact ⟨fun ⟨hk, h⟩ ↦ h.resolve_left fun h ↦ hj'v (h ▸ hk), fun h ↦ ⟨h.1, Or.inr h⟩⟩

/-- **The neighbours of a vertex.** In the edge graph of a Delzant polytope, the neighbours of a
vertex `v` are the endpoints of the edges at `v`. -/
theorem edgeGraph_adj_iff {v w : (facetPolyhedron i u c).extremePoints ℝ} :
    (edgeGraph i u c).Adj v w ↔ ∃ j, hΔ.edgeEnd hi v j = w := by
  refine ⟨fun ⟨hne, hF⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ hΔ.edgeGraph_adj_edgeEnd hi v j⟩
  -- Some facet `j` through `v` misses `w`, since a vertex is determined by its facets.
  obtain ⟨j, hjv, hjw⟩ : ∃ j ∈ activeSet (facetPairing i u) c v,
      j ∉ activeSet (facetPairing i u) c w := by
    by_contra! h
    have hcard := (hΔ.isSmoothVertex v v.property).ncard_activeSet
    rw [← (hΔ.isSmoothVertex w w.property).ncard_activeSet] at hcard
    exact hne (Subtype.ext (injOn_activeSet_extremePoints_facetPolyhedron v.property w.property
      (eq_of_subset_of_ncard_le h hcard.ge)))
  -- The endpoint of the edge leaving `v` off `j` is a vertex on the segment `[v, w]`.
  refine ⟨⟨j, hjv⟩, ?_⟩
  have hmem : (hΔ.edgeEnd hi v ⟨j, hjv⟩ : StrongDual ℝ V) ∈ segment ℝ (v : StrongDual ℝ V) w := by
    have hsub : activeSet (facetPairing i u) c v ∩ activeSet (facetPairing i u) c w ⊆
        activeSet (facetPairing i u) c v \ {j} :=
      fun k hk ↦ ⟨hk.1, fun h ↦ hjw (mem_singleton_iff.1 h ▸ hk.2)⟩
    rw [← hF]
    exact facetFace_antitone hsub <| (Set.ext_iff.1 (hΔ.facetFace_diff_singleton_eq_segment hi
      (v := v) (j := ⟨j, hjv⟩)) _).2 (right_mem_segment ℝ _ _)
  rcases (mem_extremePoints_iff_forall_segment.1 (hΔ.edgeEnd hi v ⟨j, hjv⟩).property).2 _
    (extremePoints_subset v.property) _ (extremePoints_subset w.property) hmem with h | h
  · exact absurd (Subtype.ext h.symm) (hΔ.edgeEnd_ne hi)
  · exact Subtype.ext h.symm

/-- In the edge graph of a Delzant polytope, the neighbours of a vertex `v` are the endpoints of the
edges at `v`. -/
theorem neighborSet_edgeGraph (v : (facetPolyhedron i u c).extremePoints ℝ) :
    (edgeGraph i u c).neighborSet v = range (hΔ.edgeEnd hi v) := by
  ext w
  exact (hΔ.edgeGraph_adj_iff hi).trans (by simp)

/-- **A Delzant polytope is simple.** Every vertex has exactly `rank N` neighbours in the edge
graph, one for each facet through it. -/
theorem ncard_neighborSet_edgeGraph (v : (facetPolyhedron i u c).extremePoints ℝ) :
    ((edgeGraph i u c).neighborSet v).ncard = Module.finrank ℤ N := by
  rw [hΔ.neighborSet_edgeGraph hi, ncard_range_of_injective (hΔ.edgeEnd_injective hi),
    Nat.card_coe_set_eq, (hΔ.isSmoothVertex v v.property).ncard_activeSet]

/-- **The edge graph of a Delzant polytope is connected.** -/
theorem connected_edgeGraph : (edgeGraph i u c).Connected := by
  classical
  have := hi.finiteDimensional
  have := (finite_extremePoints_facetPolyhedron (i := i) (u := u) (c := c)).to_subtype
  have : Nonempty ((facetPolyhedron i u c).extremePoints ℝ) := hΔ.extremePoints_nonempty.to_subtype
  -- A direction `z` on which no edge vector vanishes, and a vertex `v₀` minimizing it.
  obtain ⟨z, hz⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min fun v : (facetPolyhedron i u c).extremePoints ℝ ↦
    (v : StrongDual ℝ V) z
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨v₀, fun v ↦ ?_⟩
  -- Every vertex is joined to `v₀`, by induction on the value of `z` at the vertex.
  by_contra hv
  obtain ⟨v, hv, hmin⟩ := exists_min_image {v | ¬(edgeGraph i u c).Reachable v₀ v}
    (fun v : (facetPolyhedron i u c).extremePoints ℝ ↦ (v : StrongDual ℝ V) z) (toFinite _) ⟨v, hv⟩
  by_cases hdesc : ∃ j, (hΔ.isSmoothVertex v v.property).edgeBasis hi j z < 0
  · -- Some edge at `v` descends, and its endpoint is joined to `v₀`.
    obtain ⟨j, hj⟩ := hdesc
    have hlt := (hΔ.apply_edgeEnd_lt_iff hi).2 hj
    refine hv ?_
    by_contra hw
    exact (hmin _ (fun h ↦ hw (h.trans (hΔ.edgeGraph_adj_edgeEnd hi v j).symm.reachable))).not_gt
      hlt
  · -- Every edge at `v` ascends, so `v` is the minimum `v₀`.
    simp only [not_exists, not_lt] at hdesc
    refine hv ?_
    rcases (hΔ.isSmoothVertex v v.property).eq_or_apply_lt_apply hi (hz v v.property)
      (extremePoints_subset v₀.property) (fun j hj ↦ absurd hj (hdesc j).not_gt) with h | h
    · exact Subtype.ext h ▸ SimpleGraph.Reachable.refl _
    · exact absurd (hv₀ v) h.not_ge

end IsDelzant

end TauCeti.Toric
