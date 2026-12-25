/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Homology

/-!
# The six-vertex projective plane is a combinatorial surface but not a combinatorial sphere

`K` is the six-vertex triangulation of the real projective plane on `Fin 6`, with `10`
triangles, every pair of vertices an edge. Every vertex link is a pentagon, a combinatorial
`1`-sphere obtained from a triangle by two stellar moves (`isCombinatorialSphere_link`), so `K` is
a combinatorial `2`-manifold (`isCombinatorialManifold`) without boundary
(`manifoldBoundary_eq_bot`).

It is not a combinatorial `2`-sphere (`not_isCombinatorialSphere`). The edge loop
`z = [12] + [23] - [13]` is a `1`-cycle, and the mod-`2` cocycle supported on the edges
`{0, 1}, {0, 2}, {1, 5}, {2, 3}, {3, 5}` vanishes on every boundary but takes the value `1` on
`z`, so `z` is not a boundary and the first ordered simplicial homology of `K` over `ℤ` is nonzero
(`not_isZero_orderedSimplicialHomology_one`). If `K` were a combinatorial `2`-sphere, the general
homology theorem for combinatorial spheres would force this group to vanish.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics 21,
  Springer (2008), Definition 2.22, pp. 13–14 (stellar subdivision), and §3.5.4, p. 54
  (simplicial chain complexes and simplicial homology).
-/

public section

open PreAbstractSimplicialComplex Finsupp TauCeti CategoryTheory CategoryTheory.Limits
  _root_.AbstractSimplicialComplex

namespace TauCeti.ProjectivePlane

/-- The `10` triangles of the six-vertex projective plane. -/
abbrev triangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}, {1, 2, 4}, {2, 3, 5}, {1, 3, 4},
    {2, 4, 5}, {1, 3, 5}}

/-- The six-vertex projective plane. -/
abbrev K : _root_.AbstractSimplicialComplex (Fin 6) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators (triangles : Set (Finset (Fin 6))) fun v => by
    simp only [Finset.mem_coe]
    revert v
    decide

theorem mem_K {σ : Finset (Fin 6)} :
    σ ∈ K.toPreAbstractSimplicialComplex ↔ σ.Nonempty ∧ ∃ t ∈ triangles, σ ⊆ t := by
  rw [TauCeti.AbstractSimplicialComplex.toPreAbstractSimplicialComplex_ofGenerators,
    TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators]
  simp only [Finset.mem_coe]

/-- A pentagon `a b c d e`, obtained from the triangle `a c d` by starring the edge `{a, c}` at
`b` and then the edge `{d, a}` at `e`, is a combinatorial `1`-sphere. -/
private theorem isCombinatorialSphere_of_eq_pentagon
    {L : _root_.PreAbstractSimplicialComplex (Fin 6)} {a b c d e : Fin 6}
    (hL : L = stellarSubdivision (stellarSubdivision (simplexBoundary {a, c, d}) {a, c} b) {d, a} e)
    (h₁ : ({a, c, d} : Finset (Fin 6)).card = 1 + 2)
    (h₂ : ({a, c} : Finset (Fin 6)) ∈ simplexBoundary {a, c, d})
    (h₃ : ({b} : Finset (Fin 6)) ∉ simplexBoundary {a, c, d})
    (h₄ : ({d, a} : Finset (Fin 6)) ∈ stellarSubdivision (simplexBoundary {a, c, d}) {a, c} b)
    (h₅ : ({e} : Finset (Fin 6)) ∉ stellarSubdivision (simplexBoundary {a, c, d}) {a, c} b) :
    IsCombinatorialSphere L 1 := by
  rw [hL]
  exact ((isCombinatorialSphere_simplexBoundary h₁).stellarSubdivision h₂ h₃).stellarSubdivision
    h₄ h₅

/-- **Every vertex link of the projective plane is a pentagon, a combinatorial `1`-sphere.** -/
theorem isCombinatorialSphere_link (v : Fin 6) :
    IsCombinatorialSphere (link K.toPreAbstractSimplicialComplex {v}) 1 := by
  fin_cases v
  · refine isCombinatorialSphere_of_eq_pentagon (a := 1) (b := 2) (c := 3) (d := 4) (e := 5)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 2) (c := 4) (d := 3) (e := 5)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 1) (c := 4) (d := 5) (e := 3)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 2) (c := 5) (d := 1) (e := 4)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 3) (c := 1) (d := 2) (e := 5)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide
  · refine isCombinatorialSphere_of_eq_pentagon (a := 0) (b := 1) (c := 3) (d := 2) (e := 4)
      (SetLike.ext fun τ => ?_) ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [mem_link, mem_K, mem_stellarSubdivision_iff, mem_simplexBoundary]) <;>
    (try revert τ) <;> decide

/-- **The six-vertex projective plane is a combinatorial `2`-manifold.** -/
theorem isCombinatorialManifold : IsCombinatorialManifold K.toPreAbstractSimplicialComplex 2 :=
  isCombinatorialManifold_succ_iff.mpr fun v _ => Or.inl (isCombinatorialSphere_link v)

/-- The six-vertex projective plane has no boundary. -/
theorem manifoldBoundary_eq_bot : manifoldBoundary K.toPreAbstractSimplicialComplex = ⊥ :=
  isCombinatorialManifold.manifoldBoundary_eq_bot_iff.mpr fun v _ => isCombinatorialSphere_link v

/-! ### A non-bounding edge loop -/

/-- Every pair of distinct vertices spans an edge of `K`. -/
theorem pair_mem {a b : Fin 6} (h : a ≠ b) :
    ({a, b} : Finset (Fin 6)) ∈ K.toPreAbstractSimplicialComplex :=
  mem_K.mpr (by revert h; revert b; revert a; decide)

/-- The edge `{a, b}` of `K`. -/
abbrev edge (a b : Fin 6) (h : a ≠ b := by decide) : RealizationCell K 1 :=
  ⟨⟨{a, b}, pair_mem h⟩, Finset.card_pair h⟩

@[simp]
theorem edge_val (a b : Fin 6) (h : a ≠ b) : (edge a b h).val.val = {a, b} := rfl

/-- The triangle `{a, b, c}` of `K`. -/
abbrev tri (a b c : Fin 6) (h : ({a, b, c} : Finset (Fin 6)) ∈ triangles := by decide)
    (hc : ({a, b, c} : Finset (Fin 6)).card = 3 := by decide) : RealizationCell K 2 :=
  ⟨⟨{a, b, c}, mem_K.mpr ⟨Finset.insert_nonempty _ _, _, h, subset_rfl⟩⟩, hc⟩

@[simp]
theorem tri_val (a b c : Fin 6) (h hc) : (tri a b c h hc).val.val = {a, b, c} := rfl

/-- The increasing vertex enumeration of an edge `{a, b}` with `a < b`. -/
theorem vertexEmbedding_edge {a b : Fin 6} (hab : a < b) :
    (edge a b hab.ne).vertexEmbedding 0 = a ∧ (edge a b hab.ne).vertexEmbedding 1 = b := by
  have key : ∀ a b x y : Fin 6, a < b → (x = a ∨ x = b) → (y = a ∨ y = b) → x < y →
      x = a ∧ y = b := by decide
  have m0 := (edge a b hab.ne).vertexEmbedding_mem 0
  have m1 := (edge a b hab.ne).vertexEmbedding_mem 1
  rw [edge_val, Finset.mem_insert, Finset.mem_singleton] at m0 m1
  exact key a b _ _ hab m0 m1
    ((edge a b hab.ne).strictMono_vertexEmbedding (show (0 : Fin 2) < 1 by decide))

/-- The boundary of the edge `{a, b}` with `a < b` is `[b] - [a]`. -/
theorem boundary_edge {a b : Fin 6} (hab : a < b) (r : ℤ) :
    OrderedSimplicialChain.boundary ℤ 0 (single (edge a b hab.ne) r) =
      single (RealizationCell.vertex K b) r - single (RealizationCell.vertex K a) r := by
  rw [OrderedSimplicialChain.boundary_single_edge, (vertexEmbedding_edge hab).1,
    (vertexEmbedding_edge hab).2]

/-- The boundary of a triangle `{a, b, c}` with `a < b < c` is `[bc] - [ac] + [ab]`. -/
theorem boundary_tri {a b c : Fin 6} (hab : a < b) (hbc : b < c) (h hc) (r : ℤ) :
    OrderedSimplicialChain.boundary ℤ 1 (single (tri a b c h hc) r) =
      single (edge b c hbc.ne) r - single (edge a c (hab.trans hbc).ne) r +
        single (edge a b hab.ne) r := by
  set t := tri a b c h hc
  have key : ∀ a b c x y w : Fin 6, a < b → b < c → x ∈ ({a, b, c} : Finset (Fin 6)) →
      y ∈ ({a, b, c} : Finset (Fin 6)) → w ∈ ({a, b, c} : Finset (Fin 6)) → x < y → y < w →
      x = a ∧ y = b ∧ w = c := by decide
  obtain ⟨e0, e1, e2⟩ := key a b c _ _ _ hab hbc (t.vertexEmbedding_mem 0)
    (t.vertexEmbedding_mem 1) (t.vertexEmbedding_mem 2)
    (t.strictMono_vertexEmbedding (show (0 : Fin 3) < 1 by decide))
    (t.strictMono_vertexEmbedding (show (1 : Fin 3) < 2 by decide))
  have erase : ∀ a b c : Fin 6, a < b → b < c →
      ({a, b, c} : Finset (Fin 6)).erase a = {b, c} ∧
        ({a, b, c} : Finset (Fin 6)).erase b = {a, c} ∧
          ({a, b, c} : Finset (Fin 6)).erase c = {a, b} := by decide
  obtain ⟨h0, h1, h2⟩ := erase a b c hab hbc
  have hf0 : t.face 0 = edge b c hbc.ne := RealizationCell.ext (by
    rw [RealizationCell.face_val, e0, edge_val, tri_val, h0])
  have hf1 : t.face 1 = edge a c (hab.trans hbc).ne := RealizationCell.ext (by
    rw [RealizationCell.face_val, e1, edge_val, tri_val, h1])
  have hf2 : t.face 2 = edge a b hab.ne := RealizationCell.ext (by
    rw [RealizationCell.face_val, e2, edge_val, tri_val, h2])
  rw [OrderedSimplicialChain.boundary_single_triangle]
  rw [hf0, hf1, hf2]

/-- Every `2`-cell of `K` spans one of its ten listed triangles. -/
theorem val_mem_triangles (t : RealizationCell K 2) : t.val.val ∈ triangles := by
  obtain ⟨-, T, hT, htT⟩ := mem_K.mp t.val.property
  have htT' : t.val.val = T := Finset.eq_of_subset_of_card_le htT (by
    rw [t.property]
    clear htT
    revert hT
    revert T
    decide)
  exact htT' ▸ hT

/-- The edge loop `[12] + [23] - [13]`, which bounds no triangle of `K`. -/
noncomputable abbrev z : OrderedSimplicialChain K ℤ 1 :=
  single (edge 1 2) 1 + single (edge 2 3) 1 - single (edge 1 3) 1

/-- The edge loop is a cycle. -/
theorem boundary_z : OrderedSimplicialChain.boundary ℤ 0 z = 0 := by
  rw [map_sub, map_add, boundary_edge (by decide), boundary_edge (by decide),
    boundary_edge (by decide)]
  abel

/-- The mod-`2` cochain: `1` on the edges `{0, 1}, {0, 2}, {1, 5}, {2, 3}, {3, 5}`. -/
def edgeCocycle (s : Finset (Fin 6)) : ZMod 2 :=
  if s ∈ ({{0, 1}, {0, 2}, {1, 5}, {2, 3}, {3, 5}} : Finset (Finset (Fin 6))) then 1 else 0

/-- The support characterization of the mod-`2` edge cocycle. -/
@[simp]
theorem edgeCocycle_eq_one_iff (s : Finset (Fin 6)) :
    edgeCocycle s = 1 ↔
      s ∈ ({{0, 1}, {0, 2}, {1, 5}, {2, 3}, {3, 5}} : Finset (Finset (Fin 6))) := by
  unfold edgeCocycle
  split_ifs <;> simp_all

/-- Evaluation of the mod-`2` cochain on integral `1`-chains. -/
noncomputable def cocycleEval : OrderedSimplicialChain K ℤ 1 →+ ZMod 2 :=
  Finsupp.liftAddHom fun c =>
    (AddMonoidHom.mulRight (edgeCocycle c.val.val)).comp (Int.castAddHom (ZMod 2))

@[simp]
theorem cocycleEval_single (c : _root_.AbstractSimplicialComplex.RealizationCell K 1) (a : ℤ) :
    cocycleEval (single c a) = (a : ZMod 2) * edgeCocycle c.val.val := by
  simp [cocycleEval]

/-- The cochain is a cocycle: it vanishes on the boundary of every triangle. -/
theorem cocycleEval_boundary_single
    (t : _root_.AbstractSimplicialComplex.RealizationCell K 2) (a : ℤ) :
    cocycleEval (OrderedSimplicialChain.boundary ℤ 1 (single t a)) = 0 := by
  have hcocycle : ∀ T ∈ triangles, ∑ v ∈ T, edgeCocycle (T.erase v) = 0 := by decide
  rw [OrderedSimplicialChain.boundary_single, map_sum]
  simp only [smul_single, smul_eq_mul, cocycleEval_single, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, ZMod.neg_eq_self_mod_two, one_pow, one_mul,
    _root_.AbstractSimplicialComplex.RealizationCell.face_val]
  rw [← Finset.mul_sum]
  have hsum : ∑ j : Fin 3, edgeCocycle (t.val.val.erase (t.vertexEmbedding j)) =
      ∑ v ∈ t.val.val, edgeCocycle (t.val.val.erase v) := by
    rw [← t.image_vertexEmbedding, Finset.sum_image fun i _ j _ hij =>
      t.vertexEmbedding.injective hij]
  rw [hsum, hcocycle t.val.val (val_mem_triangles t), mul_zero]

@[simp]
theorem cocycleEval_boundary (y : OrderedSimplicialChain K ℤ 2) :
    cocycleEval (OrderedSimplicialChain.boundary ℤ 1 y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single t a => exact cocycleEval_boundary_single t a

@[simp]
theorem cocycleEval_z : cocycleEval z = 1 := by
  rw [map_sub, map_add, cocycleEval_single, cocycleEval_single, cocycleEval_single]
  decide

/-- **The edge loop is not a boundary.** -/
theorem not_exists_boundary_eq_z : ¬ ∃ y, OrderedSimplicialChain.boundary ℤ 1 y = z := by
  rintro ⟨y, hy⟩
  have h := cocycleEval_boundary y
  rw [hy, cocycleEval_z] at h
  exact one_ne_zero h

/-- **The first ordered simplicial homology of the projective plane is nonzero.** -/
theorem not_isZero_orderedSimplicialHomology_one :
    ¬ IsZero ((orderedSimplicialChainComplex K ℤ).homology 1) := by
  intro hZ
  have hex := (HomologicalComplex.exactAt_iff_isZero_homology _ 1).mpr hZ
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)] at hex
  have hall := (exact_orderedSimplicialChainComplex_d_iff ℤ (n := 1)
    (g := (orderedSimplicialChainComplex K ℤ).d 1 0)
    (HomologicalComplex.d_comp_d _ _ _ _) (eqToIso (orderedSimplicialChainComplex_X ℤ 0))
    (g' := OrderedSimplicialChain.boundary ℤ 0) (by simp)).mp hex
  exact not_exists_boundary_eq_z (hall z boundary_z)

/-! ### Not a combinatorial sphere -/

/-- If the projective plane were a combinatorial `2`-sphere, its first ordered simplicial
homology would vanish by the general homology theorem for combinatorial spheres. -/
theorem isZero_orderedSimplicialHomology_one_of_isCombinatorialSphere
    (h : IsCombinatorialSphere K.toPreAbstractSimplicialComplex 2) :
    IsZero ((orderedSimplicialChainComplex K ℤ).homology 1) :=
  h.isZero_orderedSimplicialHomology_one ℤ (by decide)

/-- **The six-vertex projective plane is not a combinatorial `2`-sphere.** -/
theorem not_isCombinatorialSphere : ¬ IsCombinatorialSphere K.toPreAbstractSimplicialComplex 2 :=
  fun h => not_isZero_orderedSimplicialHomology_one
    (isZero_orderedSimplicialHomology_one_of_isCombinatorialSphere h)

end TauCeti.ProjectivePlane
