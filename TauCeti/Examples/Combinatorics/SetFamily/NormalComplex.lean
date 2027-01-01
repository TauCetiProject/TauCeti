/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.ConnectedLayerFamily.NormalComplex
public import TauCeti.Combinatorics.SimpleGraph.FacetGraph.Transversal
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Worked examples: normal complexes and their facet graphs

* The boundary of a triangle is normal, with facet graph of diameter `1`.
* The boundary of the octahedron is normal, and its facet graph is the `3`-cube, of diameter `3`.
  More generally the boundary of the `d`-dimensional cross-polytope, on `n = 2 * d` points, has a
  facet graph of diameter `n - d`.
* The path with edges `{i, i + 1}` on `n` points is normal, and its two end edges attain equality in
  the corridor bound `(d - 1) * dist X Y + d ≤ C(n, d - 1)` for `d = 2`.
* Two disjoint edges do not form a normal complex, and the extended diameter of the facet graph is
  infinite: normality cannot be dropped from the bound `2 * ediam ≤ (n - 1) * 2 ^ d`.
* In rank `3` there is a complex with a connected facet graph which is not normal. Its facet graph
  is a path of length `3`, longer than `n - d = 2`.
* The empty family and the family `{∅}` are normal, and on the empty ground set `V = ∅` the
  Kalai–Kleitman form of the diameter bound fails for them: it needs a nonempty complex of rank at
  least `1`.

## References

* F. Santos, *Recent progress on the combinatorial diameter of polytopes and simplicial
  complexes*, TOP 21 (2013), 426-460; arXiv:1307.5900v1, Sections 2 and 3.
-/

public section

open Finset SimpleGraph

namespace TauCeti.NormalComplexExamples

/-! ### The boundary of a triangle -/

/-- The boundary of a triangle is normal. -/
example : ((univ : Finset (Fin 3)).powersetCard 2).IsNormalComplex :=
  isNormalComplex_powersetCard _ _

/-- Any two edges of a triangle are adjacent, so the facet graph has diameter `1`. -/
example : ((univ : Finset (Fin 3)).powersetCard 2).facetGraph.ediam = 1 := by
  have : Nontrivial ((univ : Finset (Fin 3)).powersetCard 2) :=
    ⟨⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, by decide⟩
  refine ediam_eq_one.2 (SimpleGraph.ext (funext₂ fun X Y ↦ propext ?_))
  rw [facetGraph_adj, top_adj]
  revert X Y
  decide

/-! ### Cross-polytopes -/

/-- The boundary of the octahedron, with the three pairs of opposite vertices `{i} × Bool`, is
normal. -/
example : (transversalFamily (Fin 3) Bool).IsNormalComplex :=
  isNormalComplex_transversalFamily _ _

/-- The octahedron has `8` facets. -/
example : #(transversalFamily (Fin 3) Bool) = 8 := by simp

/-- The facet graph of the boundary of the octahedron is the `3`-cube. -/
example : Nonempty (hypercube 3 ≃g (transversalFamily (Fin 3) Bool).facetGraph) :=
  ⟨hammingGraphIsoFacetGraph (Equiv.refl _) Bool⟩

/-- The facet graph of the boundary of the octahedron has diameter `3`. -/
example : (transversalFamily (Fin 3) Bool).facetGraph.diam = 3 := by simp

/-- The boundary of the `d`-dimensional cross-polytope attains the Hirsch bound `n - d`, where `n`
is the number of vertices. -/
example (d : ℕ) :
    (transversalFamily (Fin d) Bool).facetGraph.diam = Fintype.card (Fin d × Bool) - d := by
  rw [facetGraph_transversalFamily_diam, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-! ### Paths -/

/-- The edges `{i, i + 1}` of the path on `n + 2` points. -/
def pathEdges (n : ℕ) : Finset (Finset (Fin (n + 2))) :=
  univ.image fun i : Fin (n + 1) ↦ {i.castSucc, i.succ}

/-- The members of `pathEdges n` are the pairs `{i, i + 1}`. -/
@[simp]
theorem mem_pathEdges {n : ℕ} {s : Finset (Fin (n + 2))} :
    s ∈ pathEdges n ↔ ∃ i : Fin (n + 1), {i.castSucc, i.succ} = s := by
  simp [pathEdges]

/-- Every edge of the path has two elements. -/
theorem card_eq_two_of_mem_pathEdges {n : ℕ} {s : Finset (Fin (n + 2))} (hs : s ∈ pathEdges n) :
    #s = 2 := by
  obtain ⟨i, rfl⟩ := mem_pathEdges.1 hs
  exact card_pair (Fin.castSucc_lt_succ).ne

private theorem mem_edge {n : ℕ} {i : Fin (n + 1)} {x : Fin (n + 2)} :
    x ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 2))) ↔ (x : ℕ) = i ∨ (x : ℕ) = i + 1 := by
  simp [Fin.ext_iff]

/-- The edges of the path on `n + 2` points are indexed by their smaller end points. -/
noncomputable def pathEdgesEquiv (n : ℕ) : Fin (n + 1) ≃ pathEdges n :=
  Equiv.ofBijective (fun i ↦ ⟨{i.castSucc, i.succ}, mem_pathEdges.2 ⟨i, rfl⟩⟩)
    ⟨fun i j h ↦ by
      have hij : ({i.castSucc, i.succ} : Finset (Fin (n + 2))) = {j.castSucc, j.succ} :=
        congrArg Subtype.val h
      have h₁ := mem_edge (i := j).1 (hij ▸ mem_insert_self _ _ : i.castSucc ∈ _)
      have h₂ := mem_edge (i := i).1 (hij.symm ▸ mem_insert_self _ _ : j.castSucc ∈ _)
      simp only [Fin.val_castSucc] at h₁ h₂
      exact Fin.ext (by omega), fun s ↦ by
      obtain ⟨i, hi⟩ := mem_pathEdges.1 s.property
      exact ⟨i, Subtype.ext hi⟩⟩

/-- The edge with index `i` is `{i, i + 1}`. -/
@[simp]
theorem coe_pathEdgesEquiv_apply {n : ℕ} (i : Fin (n + 1)) :
    (pathEdgesEquiv n i : Finset (Fin (n + 2))) = {i.castSucc, i.succ} :=
  (rfl)

/-- The facet graph of the path on `n + 2` points is the path on its `n + 1` edges. -/
noncomputable def pathGraphIsoFacetGraph (n : ℕ) :
    pathGraph (n + 1) ≃g (pathEdges n).facetGraph where
  toEquiv := pathEdgesEquiv n
  map_rel_iff' {i j} := by
    rw [← (facetGraphEmbedding fun _ ↦ card_eq_two_of_mem_pathEdges).map_adj_iff,
      johnsonGraph_two_adj, pathGraph_adj, (facetGraphEmbedding _).injective.ne_iff,
      (pathEdgesEquiv n).injective.ne_iff, facetGraphEmbedding_apply, facetGraphEmbedding_apply,
      coe_pathEdgesEquiv_apply, coe_pathEdgesEquiv_apply]
    simp only [Finset.Nonempty, mem_inter, mem_edge, ne_eq, Fin.ext_iff]
    refine ⟨fun ⟨hne, x, hx, hx'⟩ ↦ by omega, ?_⟩
    rintro (h | h)
    · exact ⟨by omega, i.succ, by simp, by simp [h]⟩
    · exact ⟨by omega, j.succ, by simp [h], by simp⟩

/-- The isomorphism sends `i` to the edge `{i, i + 1}`. -/
@[simp]
theorem pathGraphIsoFacetGraph_apply {n : ℕ} (i : Fin (n + 1)) :
    pathGraphIsoFacetGraph n i = pathEdgesEquiv n i :=
  (rfl)

/-- A path is a normal complex: in rank `2` it suffices that the facet graph is connected. -/
theorem isNormalComplex_pathEdges (n : ℕ) : (pathEdges n).IsNormalComplex :=
  (isNormalComplex_iff_preconnected_of_card_le_two fun _ h ↦
    (card_eq_two_of_mem_pathEdges h).le).2
      ((pathGraphIsoFacetGraph n).preconnected_iff.1 (preconnected_pathGraph _))

/-- The two end edges of the path on `n + 2` points are at distance `n`. -/
theorem facetGraph_pathEdges_dist (n : ℕ) :
    (pathEdges n).facetGraph.dist (pathEdgesEquiv n 0) (pathEdgesEquiv n (Fin.last n)) = n := by
  rw [← pathGraphIsoFacetGraph_apply, ← pathGraphIsoFacetGraph_apply,
    (pathGraphIsoFacetGraph n).dist_eq, dist_pathGraph]
  simp [Nat.dist]

/-- **The corridor bound is sharp for `d = 2`**: the two end edges of a path attain equality in
`Finset.sub_one_mul_facetGraph_dist_add_le_choose`. -/
example (n : ℕ) :
    (2 - 1) * (pathEdges n).facetGraph.dist (pathEdgesEquiv n 0)
      (pathEdgesEquiv n (Fin.last n)) + 2 = (#(univ : Finset (Fin (n + 2)))).choose (2 - 1) := by
  rw [facetGraph_pathEdges_dist]
  simp

/-! ### Two disjoint edges -/

/-- Two disjoint edges on four points. -/
def disjointEdges : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}

/-- The facet graph of two disjoint edges has no edges. -/
theorem facetGraph_disjointEdges : disjointEdges.facetGraph = ⊥ := by
  refine SimpleGraph.ext (funext₂ fun X Y ↦ propext ?_)
  rw [facetGraph_adj, bot_adj]
  revert X Y
  decide

instance : Nontrivial disjointEdges := ⟨⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, by decide⟩

/-- Two disjoint edges do not form a normal complex. -/
example : ¬ disjointEdges.IsNormalComplex := fun h ↦ by
  have := h.preconnected
  rw [facetGraph_disjointEdges, preconnected_bot_iff_subsingleton] at this
  exact not_subsingleton _ this

/-- The extended diameter of the facet graph of two disjoint edges is infinite, so the bound
`Finset.IsNormalComplex.two_mul_facetGraph_ediam_le` needs normality. -/
example : ¬ 2 * disjointEdges.facetGraph.ediam ≤
    ((#(univ : Finset (Fin 4)) - 1) * 2 ^ 2 : ℕ) := by
  rw [facetGraph_disjointEdges, ediam_bot, ENat.mul_top two_ne_zero]
  exact not_le.2 (ENat.natCast_lt_top _)

/-! ### A connected facet graph without normality -/

/-- Four triangles on five points, listed along the path that is their facet graph. -/
def triangleStrip : Fin 4 → Finset (Fin 5) := ![{0, 2, 4}, {0, 1, 2}, {0, 1, 3}, {1, 3, 4}]

/-- The complex of rank `3` with the four facets `triangleStrip i`. -/
def triangleStripFamily : Finset (Finset (Fin 5)) := univ.image triangleStrip

/-- The facets of `triangleStripFamily` are indexed by their position in the strip. -/
noncomputable def triangleStripEquiv : Fin 4 ≃ triangleStripFamily :=
  Equiv.ofBijective (fun i ↦ ⟨triangleStrip i, by revert i; decide⟩) (by decide)

/-- The facet with index `i` is `triangleStrip i`. -/
@[simp]
theorem coe_triangleStripEquiv_apply (i : Fin 4) :
    (triangleStripEquiv i : Finset (Fin 5)) = triangleStrip i :=
  (rfl)

/-- The facet graph of `triangleStripFamily` is a path on four vertices. -/
noncomputable def pathGraphIsoTriangleStrip : pathGraph 4 ≃g triangleStripFamily.facetGraph where
  toEquiv := triangleStripEquiv
  map_rel_iff' {i j} := by
    rw [facetGraph_adj, pathGraph_adj, coe_triangleStripEquiv_apply, coe_triangleStripEquiv_apply]
    revert i j
    decide

/-- The isomorphism sends `i` to the facet with index `i`. -/
@[simp]
theorem pathGraphIsoTriangleStrip_apply (i : Fin 4) :
    pathGraphIsoTriangleStrip i = triangleStripEquiv i :=
  (rfl)

/-- All members of `triangleStripFamily` have three elements. -/
example : ∀ X ∈ triangleStripFamily, #X = 3 := by decide

/-- The facet graph of `triangleStripFamily` is connected. -/
example : triangleStripFamily.facetGraph.Connected :=
  pathGraphIsoTriangleStrip.connected_iff.1 (connected_pathGraph_add_one 3)

/-- The two end triangles are at distance `3`, which exceeds `n - d = 5 - 3`. -/
example :
    triangleStripFamily.facetGraph.dist (triangleStripEquiv 0) (triangleStripEquiv 3) = 3 := by
  rw [← pathGraphIsoTriangleStrip_apply, ← pathGraphIsoTriangleStrip_apply,
    pathGraphIsoTriangleStrip.dist_eq, dist_pathGraph]
  decide

/-- The complex `triangleStripFamily` is not normal: the facets `{0, 2, 4}` and `{1, 3, 4}`
containing `4` are not adjacent, and no other facet contains `4`. So
`Finset.isNormalComplex_iff_preconnected_of_card_le_two` fails in rank `3`. -/
example : ¬ triangleStripFamily.IsNormalComplex := fun h ↦ by
  obtain ⟨p, hp⟩ := h.exists_walk (S := {4}) (X := ⟨{0, 2, 4}, by decide⟩)
    (Y := ⟨{1, 3, 4}, by decide⟩) (by decide) (by decide)
  have hadj := p.adj_snd (Walk.not_nil_of_ne (by decide))
  have hmem := hp p.snd (p.getVert_mem_support 1)
  rw [facetGraph_adj] at hadj
  generalize p.snd = v at hadj hmem
  revert v
  decide

/-! ### Degenerate complexes -/

/-- The empty family is normal, but the Kalai–Kleitman form of the diameter bound, here with `V = ∅`
and `d = 1`, needs a nonempty complex. -/
example : (∅ : Finset (Finset (Fin 0))).IsNormalComplex ∧
    ¬ ((∅ : Finset (Finset (Fin 0))).facetGraph.diam : ℝ) + 1 ≤
      (#(∅ : Finset (Fin 0)) : ℝ) ^ (Real.logb 2 (1 : ℕ) + 1) :=
  ⟨isNormalComplex_def.2 fun _ X ↦ absurd X.val.property (notMem_empty _), by
    norm_num [Real.logb_one]
    positivity⟩

/-- The complex `{∅}` of rank `0` is normal and nonempty, but on the empty ground set `V = ∅` the
Kalai–Kleitman form of the diameter bound fails for it: the bound needs `d ≥ 1`. -/
example : ({∅} : Finset (Finset (Fin 0))).IsNormalComplex ∧
    ¬ (({∅} : Finset (Finset (Fin 0))).facetGraph.diam : ℝ) + 1 ≤
      (#(∅ : Finset (Fin 0)) : ℝ) ^ (Real.logb 2 (0 : ℕ) + 1) :=
  ⟨by simpa using isNormalComplex_powersetCard (∅ : Finset (Fin 0)) 0, by
    norm_num
    positivity⟩

end TauCeti.NormalComplexExamples
