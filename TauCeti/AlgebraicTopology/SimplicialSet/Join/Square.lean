/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Square
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.CompStruct
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.One
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The square as a cone and as a cocone

The square `Δ[1] ⊗ Δ[1]` is the cone `Δ[0] ⋆ Λ[2, 2]` on the cospan `Λ[2, 2]`, with cone point the
initial vertex `(0, 0)`, and it is the cocone `Λ[2, 0] ⋆ Δ[0]` on the span `Λ[2, 0]`, with cone
point the final vertex `(1, 1)`. These identifications are how a square in a quasicategory is read
as a cone over a cospan, to ask whether it is a pullback square, and as a cocone under a span, to
ask whether it is a pushout square.

All three simplicial sets embed into `Δ[3]` as the union of the faces opposite to the vertices
`1` and `2`: the square through `(a, b) ↦ a + 2 b`, the cone through `Δ[0] ⋆ Δ[2] ≅ Δ[3]` and
the cocone through `Δ[2] ⋆ Δ[0] ≅ Δ[3]`.

## Main definitions

* `SSet.square.coneIso`: the isomorphism `Δ[0] ⋆ Λ[2, 2] ≅ Δ[1] ⊗ Δ[1]`.
* `SSet.square.coconeIso`: the isomorphism `Λ[2, 0] ⋆ Δ[0] ≅ Δ[1] ⊗ Δ[1]`.
* `SSet.square.spanIso`, `SSet.square.cospanIso`: the isomorphisms `Δ[0] ⋆ ∂Δ[1] ≅ Λ[2, 0]` and
  `∂Δ[1] ⋆ Δ[0] ≅ Λ[2, 2]`.
* `SSet.square.underIso`: the isomorphism `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0] ≅ Δ[1] ⊗ Δ[1]`.
* `SSet.square.point`: the point `(a, b)` of `Δ[1] ⊗ Δ[1]`.
* `SSet.square.diagonal f`: the diagonal square `(a, b) ↦ f (a ⊓ b)` of an edge `f`, whose edges
  into `(1, 1)` are `f` and whose edges out of `(0, 0)` are identities
  (`SSet.square.edgeFst_diagonal_one_edge`, `SSet.square.edgeFst_diagonal_zero_edge` and their
  `edgeSnd` analogues).

## Main results

* `SSet.square.inl_comp_coneIso_hom`, `SSet.square.ι_zero_comp_inr_comp_coneIso_hom`,
  `SSet.square.ι_one_comp_inr_comp_coneIso_hom`: the cone point is the vertex `(0, 0)`, and the
  edges of the cospan from `1` and from `0` to `2` are the edges of the square from `(0, 1)` and
  from `(1, 0)` to `(1, 1)`.
* `SSet.square.inr_comp_coconeIso_hom`, `SSet.square.ι_two_comp_inl_comp_coconeIso_hom`,
  `SSet.square.ι_one_comp_inl_comp_coconeIso_hom`: the cone point is the vertex `(1, 1)`, and the
  edges of the span from `0` to `1` and to `2` are the edges of the square from `(0, 0)` to
  `(1, 0)` and to `(0, 1)`.
* `SSet.square.stdSimplexIso_inv_comp_map_comp_coneIso_hom`: the edge of the cone from the cone
  point to the vertex `0` of the cospan is the edge of the square from `(0, 0)` to `(1, 0)`; it is
  computed on vertices, which determine edges of the square (`SSet.square.hom_ext_stdSimplex_one`).
* `SSet.square.map_spanIso_hom_comp_coconeIso_hom`: the two descriptions of the square, as the
  cocone `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]` and as the cone `Δ[0] ⋆ (∂Δ[1] ⋆ Δ[0])`, correspond under the
  associator of the join.
* `SSet.square.inr_comp_spanIso_hom_comp_inl_comp_coconeIso_hom`: under these descriptions, `∂Δ[1]`
  consists of the vertices `(1, 0)` and `(0, 1)`.
* `SSet.square.inl_comp_inl_comp_underIso_hom`, `SSet.square.inr_comp_underIso_hom`,
  `SSet.square.ι_one_comp_inr_comp_inl_comp_underIso_hom`: the vertices `(0, 0)`, `(1, 1)` and
  `(1, 0)` of the square in `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]`.
* `SSet.square.stdSimplexIso_inv_comp_map_const_comp_coconeIso_hom`: the edge of the cocone from the
  vertex `2` of the span to the cone point is the edge of the square from `(0, 1)` to `(1, 1)`.
* `SSet.square.app_point`: the vertex `(a, b)` of a square is its value at the point `(a, b)`.
* `SSet.square.braiding_hom_app_point`: interchanging the coordinates sends the point `(a, b)` to
  `(b, a)`.
* `SSet.square.inr_comp_coneIso_hom_app_vertex`: the vertices of the base `Λ[2, 2]` of the cone are
  the points `(1, 0)`, `(0, 1)` and `(1, 1)`.
* `SSet.square.vertex_flip`, `SSet.square.edgeFst_flip_edge`, `SSet.square.edgeSnd_flip_edge`:
  transposing a square interchanges the coordinates of its vertices and its edges in the two
  directions.
* `SSet.square.edgeFst_snd_comp_edge`, `SSet.square.edgeSnd_snd_comp_edge`: the edges of a square
  which is constant in the horizontal direction.
* `SSet.square.edgeFst_opIso_inv_comp_edge`: the horizontal edges of the opposite square.
* `SSet.square.δ_rev_tensorHom_id_comp_eq_iff`: two squares agree along sides with fixed first
  coordinate exactly when their edges along these sides are equal.
* `SSet.square.edgeFst_zero_edge_eq_δ`, `SSet.square.edgeSnd_one_edge_eq_δ`,
  `SSet.square.edgeSnd_zero_edge_eq_δ`, `SSet.square.edgeFst_one_edge_eq_δ`: the edges of a square
  are faces of its two triangles.
* `SSet.Edge.CompStruct.exists_square`: two `2`-simplices with the same long edge are the halves of
  a square.
* `SSet.square.homMk_comp_homMk_eq_of_edge_eq`: a square commutes in the homotopy category.

## Implementation notes

The three embeddings into `Δ[3]` are monomorphisms with the same image, which gives the
isomorphisms (`SSet.Subcomplex.isoOfRangeEq`). The image of the cone contains the two faces
because the cone on a face of `Λ[2, 2]` is a face of `Δ[3]`; it contains nothing else because a
simplex of the cone meeting both `1` and `2` would contain an edge of `Λ[2, 2]` from `0` to `1`,
and dually for the cocone.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.8 and §4.4.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

namespace square

/-! ### The square inside `Δ[3]` -/

/-- The vertex `(a, b)` of the square is the vertex `a + 2 b` of `Δ[3]`. -/
private def vertexMap : Fin 2 × Fin 2 →o Fin 4 where
  toFun x := ⟨x.1 + 2 * x.2, by omega⟩
  monotone' x y h := by
    simp only [Prod.le_def, Fin.le_def] at h
    simp only [Fin.le_def]
    omega

private lemma val_vertexMap (x : Fin 2 × Fin 2) : (vertexMap x : ℕ) = x.1 + 2 * x.2 :=
  (rfl)

private lemma vertexMap_injective : Function.Injective vertexMap := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h' := congrArg Fin.val h
  rw [val_vertexMap, val_vertexMap] at h'
  ext <;> simp only at h' ⊢ <;> omega

/-- The embedding of the square into `Δ[3]`, sending `(a, b)` to `a + 2 b`. -/
private noncomputable def toStdSimplex : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[3] :=
  (prodStdSimplex.isoNerve 1 1).hom ≫
    nerveMap (Monotone.functor
      (f := fun x : ULift.{u} (Fin 2 × Fin 2) ↦ ULift.up (vertexMap x.down))
      fun _ _ h ↦ vertexMap.monotone h) ≫ (stdSimplex.isoNerve 3).inv

-- Each of the three maps composing `toStdSimplex` acts on a simplex by composing its vertex map
-- with a monotone map: the nerve isomorphisms are identities on vertex maps and `nerveMap` composes
-- with `vertexMap`. The vertex formula therefore holds by definitional unfolding, which is the
-- intended route; the same holds for `yonedaEquiv_lift_comp_toStdSimplex_apply` below.
private lemma toStdSimplex_app_apply {n : ℕ} (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋n⦌)
    (i : Fin (n + 1)) :
    toStdSimplex.app _ x i = vertexMap (prodStdSimplex.objEquiv x i) :=
  (rfl)

private instance : Mono (toStdSimplex.{u}) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨n⟩
  induction n using SimplexCategory.rec with | _ n
  rw [mono_iff_injective]
  intro x y h
  apply prodStdSimplex.objEquiv.injective
  refine OrderHom.ext _ _ (funext fun i ↦ vertexMap_injective ?_)
  have h' := congrArg (fun z : (Δ[3] : SSet.{u}) _⦋n⦌ ↦ z i) h
  simpa only [toStdSimplex_app_apply] using h'

/-- The union of the faces of `Δ[3]` opposite to the vertices `1` and `2`. -/
private def image : (Δ[3] : SSet.{u}).Subcomplex :=
  stdSimplex.face {1}ᶜ ⊔ stdSimplex.face {2}ᶜ

private lemma mem_image_iff {n : ℕ} (x : (Δ[3] : SSet.{u}) _⦋n⦌) :
    x ∈ image.obj _ ↔ (∀ i, x i ≠ 1) ∨ ∀ i, x i ≠ 2 := by
  simp [image]

/-- A map to `Δ[3]` taking no edge to the edge from `1` to `2` has its range in the union of the
faces opposite to `1` and to `2`: a simplex meeting both `1` and `2` would contain that edge. -/
private lemma range_le_image {Y : SSet.{u}} (f : Y ⟶ Δ[3])
    (hf : ∀ s : Y _⦋1⦌, f.app _ s ≠ stdSimplex.edge 3 1 2 (by decide)) :
    Subcomplex.range f ≤ image := by
  rintro ⟨n⟩ x ⟨s, rfl⟩
  induction n using SimplexCategory.rec with | _ n
  rw [mem_image_iff]
  by_contra! h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  have hij : i ≤ j := by
    by_contra! hji
    have := stdSimplex.monotone_apply (f.app _ s) hji.le
    dsimp only at this
    rw [hi, hj] at this
    exact absurd this (by decide)
  exact hf (Y.map (SimplexCategory.mkOfLe i j hij).op s)
    (stdSimplex.ext _ _ fun t ↦ by
      rw [NatTrans.naturality_apply]
      fin_cases t
      · exact hi
      · exact hj)

private lemma range_toStdSimplex : Subcomplex.range toStdSimplex.{u} = image := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n
  constructor
  · rintro ⟨y, rfl⟩
    rw [mem_image_iff]
    by_contra! h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    rw [toStdSimplex_app_apply] at hi hj
    have hmono := (prodStdSimplex.objEquiv y).monotone
    rcases le_total i j with hij | hij <;>
    · have := hmono hij
      simp only [Fin.ext_iff, val_vertexMap, Prod.le_def, Fin.le_def] at hi hj this
      omega
  · intro hx
    rw [mem_image_iff] at hx
    -- The vertex `k` of `Δ[3]` is the vertex `(k mod 2, k / 2)` of the square.
    let f : Fin (n + 1) →o Fin 2 × Fin 2 :=
      { toFun i := (⟨x i % 2, by omega⟩, ⟨x i / 2, by omega⟩)
        monotone' i j hij := by
          have h := stdSimplex.monotone_apply x hij
          simp only [Prod.mk_le_mk, Fin.le_def] at h ⊢
          rcases hx with hx | hx
          · have hi : (x i : ℕ) ≠ 1 := fun h ↦ hx i (Fin.ext h)
            have hj : (x j : ℕ) ≠ 1 := fun h ↦ hx j (Fin.ext h)
            omega
          · have hj : (x j : ℕ) ≠ 2 := fun h ↦ hx j (Fin.ext h)
            omega }
    refine ⟨(prodStdSimplex.objEquiv.symm f : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋n⦌),
      stdSimplex.ext _ _ fun i ↦ ?_⟩
    refine (toStdSimplex_app_apply _ i).trans (Fin.ext ?_)
    rw [val_vertexMap]
    exact Nat.mod_add_div _ _

/-! ### The cone `Δ[0] ⋆ Λ[2, 2]` inside `Δ[3]` -/

/-- The embedding of the cone `Δ[0] ⋆ Λ[2, 2]` into `Δ[0] ⋆ Δ[2] ≅ Δ[3]`. -/
private noncomputable def coneMap : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ Δ[3] :=
  join.map (𝟙 _) Λ[2, 2].ι ≫ (join.stdSimplexIso 0 2).hom

private instance : Mono (coneMap.{u}) := by
  unfold coneMap
  infer_instance

/-- A simplex of the cone all of whose vertices go to vertices other than `0` of `Δ[3]` lies in
the cospan `Λ[2, 2]`. -/
private lemma mem_joinFiber_one_of_coneMap {n : ℕ} (s : (join Δ[0] (Λ[2, 2] : SSet.{u})) _⦋n⦌)
    (h : ∀ t, coneMap.app _ s t ≠ 0) : s ∈ (joinFiber (join.univ _ _).p 1).obj _ := by
  rw [mem_joinFiber_iff, join.univ_p]
  intro t
  have hπ : join.π Δ[0] (Λ[2, 2] : SSet.{u}) =
      coneMap ≫ (join.stdSimplexIso 0 2).inv ≫ join.π _ _ := by
    simp [coneMap, join.map_π]
  have key : (join.π _ _).app _ s =
      ((join.stdSimplexIso 0 2).inv ≫ join.π _ _).app _ (coneMap.app _ s) := by
    rw [hπ, NatTrans.comp_app_apply]
  rw [key, stdSimplex.hom_app_apply]
  have ht := h t
  -- `Δ[3]` is `Δ[0 + 2 + 1]` only up to definitional unfolding, so the vertex formula for the
  -- inverse of `stdSimplexIso` is applied by `Eq.trans` rather than by rewriting.
  exact (join.yonedaEquiv_stdSimplexIso_inv_comp_π (n := 0) (m := 2) _).trans
    (ite_eq_right (by simp only [ne_eq, Fin.ext_iff, Fin.val_zero] at ht; omega))

private lemma coneMap_inr_app_apply {n : ℕ} (s : (Λ[2, 2] : SSet.{u}) _⦋n⦌) (t : Fin (n + 1)) :
    (coneMap.app _ ((join.inr _ _).app _ s) t : ℕ) = 1 + s.val t := by
  have h : join.inr Δ[0] (Λ[2, 2] : SSet.{u}) ≫ coneMap =
      Λ[2, 2].ι ≫ join.inr _ _ ≫ (join.stdSimplexIso 0 2).hom := by
    simp [coneMap]
  have key : coneMap.app _ ((join.inr _ _).app _ s) =
      (join.inr Δ[0] Δ[2] ≫ (join.stdSimplexIso 0 2).hom).app _ s.val := by
    rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply, Subfunctor.ι_app,
      TypeCat.ofHom_apply]
  rw [key, stdSimplex.hom_app_apply]
  -- As above, the vertex formula for `stdSimplexIso` is applied by `Eq.trans`.
  exact (congrArg Fin.val (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := 2) _)).trans
    (by simp)

/-- No simplex of the cone `Δ[0] ⋆ Λ[2, 2]` goes to the edge of `Δ[3]` from `1` to `2`. -/
private lemma coneMap_app_ne {s : (join Δ[0] (Λ[2, 2] : SSet.{u})) _⦋1⦌}
    (hs : coneMap.app _ s = stdSimplex.edge 3 1 2 (by decide)) : False := by
  have hs' : s ∈ (joinFiber (join.univ _ _).p 1).obj _ :=
    mem_joinFiber_one_of_coneMap s fun t ↦ by fin_cases t <;> simp [hs]
  rw [← join.inr_app_univ_right_app s hs'] at hs
  set s' := (join.univ _ _).right.app _ ⟨s, hs'⟩
  have h0 := coneMap_inr_app_apply s' 0
  have h1 := coneMap_inr_app_apply s' 1
  rw [hs] at h0 h1
  obtain ⟨j, hj, hjs⟩ := (mem_horn_iff_notMem_range _ _).1 s'.property
  apply hjs
  fin_cases j
  · exact ⟨0, Fin.ext (by simp at h0 ⊢; omega)⟩
  · exact ⟨1, Fin.ext (by simp at h1 ⊢; omega)⟩
  · exact absurd rfl hj

private lemma range_coneMap_le : Subcomplex.range coneMap.{u} ≤ image :=
  range_le_image _ fun _ ↦ coneMap_app_ne

/-- The cone on the face of `Λ[2, 2]` opposite to the vertex `j` is the face of `Δ[3]` opposite to
the vertex `j + 1`. -/
private lemma coneIso_inv_comp_map_ι_comp_coneMap (j : Fin 3) (hj : j ≠ 2) :
    (join.coneIso 1).inv ≫ join.map (𝟙 _) (horn.ι 2 j hj) ≫ coneMap.{u} =
      stdSimplex.map (SimplexCategory.δ j.succ) := by
  have h := join.map_comp_coneIso_hom.{u} (SimplexCategory.δ j)
  rw [join.coneIso_hom_eq 2, eqToHom_refl, Category.comp_id] at h
  rw [Iso.inv_comp_eq, coneMap, ← join.map_comp_assoc, Category.comp_id, horn.ι_ι,
    ← SimplexCategory.vertexJoin_map_δ]
  exact h

private lemma image_le_range_coneMap : image ≤ Subcomplex.range coneMap.{u} := by
  have h (j : Fin 3) (hj : j ≠ 2) :
      stdSimplex.face {j.succ}ᶜ ≤ Subcomplex.range coneMap.{u} := by
    rw [← stdSimplex.ofSimplex_yonedaEquiv_δ, Subcomplex.ofSimplex_le_iff]
    exact ⟨yonedaEquiv ((join.coneIso 1).inv ≫ join.map (𝟙 _) (horn.ι 2 j hj)), by
      rw [← yonedaEquiv_comp, Category.assoc, coneIso_inv_comp_map_ι_comp_coneMap,
        CosimplicialObject.δ]⟩
  exact sup_le (h 0 (by decide)) (h 1 (by decide))

/-! ### The cocone `Λ[2, 0] ⋆ Δ[0]` inside `Δ[3]` -/

/-- The embedding of the cocone `Λ[2, 0] ⋆ Δ[0]` into `Δ[2] ⋆ Δ[0] ≅ Δ[3]`. -/
private noncomputable def coconeMap : join (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ Δ[3] :=
  join.map Λ[2, 0].ι (𝟙 _) ≫ (join.stdSimplexIso 2 0).hom

private instance : Mono (coconeMap.{u}) := by
  unfold coconeMap
  infer_instance

/-- A simplex of the cocone all of whose vertices go to vertices other than `3` of `Δ[3]` lies in
the span `Λ[2, 0]`. -/
private lemma mem_joinFiber_zero_of_coconeMap {n : ℕ}
    (s : (join (Λ[2, 0] : SSet.{u}) Δ[0]) _⦋n⦌) (h : ∀ t, coconeMap.app _ s t ≠ 3) :
    s ∈ (joinFiber (join.univ _ _).p 0).obj _ := by
  rw [mem_joinFiber_iff, join.univ_p]
  intro t
  have hπ : join.π (Λ[2, 0] : SSet.{u}) Δ[0] =
      coconeMap ≫ (join.stdSimplexIso 2 0).inv ≫ join.π _ _ := by
    simp [coconeMap, join.map_π]
  have key : (join.π _ _).app _ s =
      ((join.stdSimplexIso 2 0).inv ≫ join.π _ _).app _ (coconeMap.app _ s) := by
    rw [hπ, NatTrans.comp_app_apply]
  rw [key, stdSimplex.hom_app_apply]
  have ht := h t
  -- `Δ[3]` is `Δ[2 + 0 + 1]` only up to definitional unfolding, so the vertex formula for the
  -- inverse of `stdSimplexIso` is applied by `Eq.trans` rather than by rewriting.
  exact (join.yonedaEquiv_stdSimplexIso_inv_comp_π (n := 2) (m := 0) _).trans
    (ite_eq_left_iff.2 fun h' ↦ absurd (by
      have := (coconeMap.app _ s t).isLt
      rw [Fin.ext_iff]
      simp only [Fin.coe_ofNat_eq_mod]
      omega) ht)

private lemma coconeMap_inl_app_apply {n : ℕ} (s : (Λ[2, 0] : SSet.{u}) _⦋n⦌) (t : Fin (n + 1)) :
    (coconeMap.app _ ((join.inl _ _).app _ s) t : ℕ) = s.val t := by
  have h : join.inl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ coconeMap =
      Λ[2, 0].ι ≫ join.inl _ _ ≫ (join.stdSimplexIso 2 0).hom := by
    simp [coconeMap]
  have key : coconeMap.app _ ((join.inl _ _).app _ s) =
      (join.inl Δ[2] Δ[0] ≫ (join.stdSimplexIso 2 0).hom).app _ s.val := by
    rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply, Subfunctor.ι_app,
      TypeCat.ofHom_apply]
  rw [key, stdSimplex.hom_app_apply]
  -- As above, the vertex formula for `stdSimplexIso` is applied by `Eq.trans`.
  exact (congrArg Fin.val (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 2) (m := 0) _)).trans
    (by simp)

/-- No simplex of the cocone `Λ[2, 0] ⋆ Δ[0]` goes to the edge of `Δ[3]` from `1` to `2`. -/
private lemma coconeMap_app_ne {s : (join (Λ[2, 0] : SSet.{u}) Δ[0]) _⦋1⦌}
    (hs : coconeMap.app _ s = stdSimplex.edge 3 1 2 (by decide)) : False := by
  have hs' : s ∈ (joinFiber (join.univ _ _).p 0).obj _ :=
    mem_joinFiber_zero_of_coconeMap s fun t ↦ by fin_cases t <;> simp [hs]
  rw [← join.inl_app_univ_left_app s hs'] at hs
  set s' := (join.univ _ _).left.app _ ⟨s, hs'⟩
  have h0 := coconeMap_inl_app_apply s' 0
  have h1 := coconeMap_inl_app_apply s' 1
  rw [hs] at h0 h1
  obtain ⟨j, hj, hjs⟩ := (mem_horn_iff_notMem_range _ _).1 s'.property
  apply hjs
  fin_cases j
  · exact absurd rfl hj
  · exact ⟨0, Fin.ext (by simp at h0 ⊢; omega)⟩
  · exact ⟨1, Fin.ext (by simp at h1 ⊢; omega)⟩

private lemma range_coconeMap_le : Subcomplex.range coconeMap.{u} ≤ image :=
  range_le_image _ fun _ ↦ coconeMap_app_ne

/-- The cocone on the face of `Λ[2, 0]` opposite to the vertex `j` is the face of `Δ[3]` opposite
to the vertex `j`. -/
private lemma map_ι_comp_coconeMap (j : Fin 3) (hj : j ≠ 0) :
    join.map (horn.ι 0 j hj) (𝟙 _) ≫ coconeMap.{u} =
      (join.stdSimplexIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.δ j.castSucc) := by
  rw [coconeMap, ← join.map_comp_assoc, Category.comp_id, horn.ι_ι]
  refine join.hom_ext_stdSimplex ?_ ?_
  · rw [join.inl_map_assoc]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ ?_
    -- The vertex formulas for `stdSimplexIso` are applied by `Eq.trans`, since `Δ[3]` is
    -- `Δ[2 + 0 + 1]` only up to definitional unfolding.
    refine (stdSimplex.yonedaEquiv_comp_apply _ _ t).trans (Eq.trans ?_
      (stdSimplex.yonedaEquiv_comp_apply (join.inl Δ[1] Δ[0] ≫ (join.stdSimplexIso 1 0).hom)
        (stdSimplex.map (SimplexCategory.δ j.castSucc)) t).symm)
    rw [join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 2) (m := 0),
      join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 1) (m := 0),
      stdSimplex.yonedaEquiv_map_apply]
    fin_cases j <;> fin_cases t <;> rfl
  · rw [join.inr_map_assoc, Category.id_comp]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ ?_
    refine Eq.trans ?_ (stdSimplex.yonedaEquiv_comp_apply
      (join.inr Δ[1] Δ[0] ≫ (join.stdSimplexIso 1 0).hom)
        (stdSimplex.map (SimplexCategory.δ j.castSucc)) t).symm
    rw [join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 2) (m := 0),
      join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 1) (m := 0),
      stdSimplex.yonedaEquiv_map_apply]
    fin_cases j <;> fin_cases t <;> rfl

private lemma image_le_range_coconeMap : image ≤ Subcomplex.range coconeMap.{u} := by
  have h (j : Fin 3) (hj : j ≠ 0) :
      stdSimplex.face {j.castSucc}ᶜ ≤ Subcomplex.range coconeMap.{u} := by
    rw [← stdSimplex.ofSimplex_yonedaEquiv_δ, Subcomplex.ofSimplex_le_iff]
    exact ⟨yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫ join.map (horn.ι 0 j hj) (𝟙 _)), by
      rw [← yonedaEquiv_comp, Category.assoc, map_ι_comp_coconeMap, Iso.inv_hom_id_assoc,
        CosimplicialObject.δ]⟩
  exact sup_le (h 1 (by decide)) (h 2 (by decide))

/-! ### The isomorphisms -/

/-- **The square is a cone on a cospan**: `Δ[1] ⊗ Δ[1]` is the cone `Δ[0] ⋆ Λ[2, 2]`, with cone
point the vertex `(0, 0)` (`SSet.square.inl_comp_coneIso_hom`) and with the cospan
`(1, 0) ⟶ (1, 1) ⟵ (0, 1)` as its base (`SSet.square.ι_one_comp_inr_comp_coneIso_hom`,
`SSet.square.ι_zero_comp_inr_comp_coneIso_hom`). -/
noncomputable def coneIso : join Δ[0] (Λ[2, 2] : SSet.{u}) ≅ Δ[1] ⊗ Δ[1] :=
  Subcomplex.isoOfRangeEq coneMap toStdSimplex
    ((le_antisymm range_coneMap_le image_le_range_coneMap).trans range_toStdSimplex.symm)

/-- **The square is a cocone on a span**: `Δ[1] ⊗ Δ[1]` is the cocone `Λ[2, 0] ⋆ Δ[0]`, with cone
point the vertex `(1, 1)` (`SSet.square.inr_comp_coconeIso_hom`) and with the span
`(1, 0) ⟵ (0, 0) ⟶ (0, 1)` as its base (`SSet.square.ι_two_comp_inl_comp_coconeIso_hom`,
`SSet.square.ι_one_comp_inl_comp_coconeIso_hom`). -/
noncomputable def coconeIso : join (Λ[2, 0] : SSet.{u}) Δ[0] ≅ Δ[1] ⊗ Δ[1] :=
  Subcomplex.isoOfRangeEq coconeMap toStdSimplex
    ((le_antisymm range_coconeMap_le image_le_range_coconeMap).trans range_toStdSimplex.symm)

private lemma coneIso_hom_comp_toStdSimplex : coneIso.{u}.hom ≫ toStdSimplex = coneMap :=
  Subcomplex.isoOfRangeEq_hom_comp _ _ _

private lemma coconeIso_hom_comp_toStdSimplex : coconeIso.{u}.hom ≫ toStdSimplex = coconeMap :=
  Subcomplex.isoOfRangeEq_hom_comp _ _ _

private lemma yonedaEquiv_lift_comp_toStdSimplex_apply {n : ℕ} (f g : Δ[n] ⟶ (Δ[1] : SSet.{u}))
    (t : Fin (n + 1)) :
    yonedaEquiv (CartesianMonoidalCategory.lift f g ≫ toStdSimplex) t =
      vertexMap (yonedaEquiv f t, yonedaEquiv g t) :=
  (rfl)

private lemma inl_comp_coneMap :
    join.inl _ _ ≫ coneMap.{u} = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) := by
  rw [coneMap, join.inl_map_assoc, Category.id_comp, join.inl_comp_stdSimplexIso_hom]

private lemma inr_comp_coneMap : join.inr _ _ ≫ coneMap.{u} = Λ[2, 2].ι ≫ stdSimplex.δ 0 := by
  rw [coneMap, join.inr_map_assoc, ← join.inr_comp_coneIso_hom, join.coneIso_hom_eq,
    eqToHom_refl, Category.comp_id]

private lemma inl_comp_coconeMap : join.inl _ _ ≫ coconeMap.{u} =
    Λ[2, 0].ι ≫ join.inl _ _ ≫ (join.stdSimplexIso 2 0).hom := by
  rw [coconeMap, join.inl_map_assoc]

private lemma inr_comp_coconeMap : join.inr _ _ ≫ coconeMap.{u} =
    join.inr _ _ ≫ (join.stdSimplexIso 2 0).hom := by
  rw [coconeMap, join.inr_map_assoc, Category.id_comp]

/-- The cone point of `Δ[0] ⋆ Λ[2, 2]` is the vertex `(0, 0)` of the square. -/
@[reassoc (attr := simp)]
lemma inl_comp_coneIso_hom : join.inl _ _ ≫ coneIso.{u}.hom =
    CartesianMonoidalCategory.lift (stdSimplex.δ 1) (stdSimplex.δ 1) := by
  rw [← cancel_mono toStdSimplex, Category.assoc, coneIso_hom_comp_toStdSimplex, inl_comp_coneMap]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [yonedaEquiv_lift_comp_toStdSimplex_apply, stdSimplex.yonedaEquiv_map_apply]
  fin_cases t
  rfl

/-- The edge of the cospan `Λ[2, 2]` from `1` to `2` is the edge of the square from `(0, 1)` to
`(1, 1)`. -/
@[reassoc (attr := simp)]
lemma ι_zero_comp_inr_comp_coneIso_hom :
    horn.ι 2 0 (by decide) ≫ join.inr _ _ ≫ coneIso.{u}.hom =
      CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 1 _)) := by
  rw [← cancel_mono toStdSimplex, Category.assoc, Category.assoc, coneIso_hom_comp_toStdSimplex,
    inr_comp_coneMap, horn.ι_ι_assoc]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [yonedaEquiv_lift_comp_toStdSimplex_apply, stdSimplex.yonedaEquiv_comp_apply]
  fin_cases t <;> rfl

/-- The edge of the cospan `Λ[2, 2]` from `0` to `2` is the edge of the square from `(1, 0)` to
`(1, 1)`. -/
@[reassoc (attr := simp)]
lemma ι_one_comp_inr_comp_coneIso_hom :
    horn.ι 2 1 (by decide) ≫ join.inr _ _ ≫ coneIso.{u}.hom =
      CartesianMonoidalCategory.lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) := by
  rw [← cancel_mono toStdSimplex, Category.assoc, Category.assoc, coneIso_hom_comp_toStdSimplex,
    inr_comp_coneMap, horn.ι_ι_assoc]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [yonedaEquiv_lift_comp_toStdSimplex_apply, stdSimplex.yonedaEquiv_comp_apply]
  fin_cases t <;> rfl

/-- Maps `Δ[1] ⟶ Δ[1] ⊗ Δ[1]`, the edges of the square, are determined by their two vertices. -/
lemma hom_ext_stdSimplex_one {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h₀ : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) (h₁ : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g) :
    f = g := by
  -- Through `Δ[0] ⋆ Δ[0] ≅ Δ[1]`, the two vertices are the two factors of the join.
  refine (cancel_epi (join.stdSimplexIso.{u} 0 0).hom (g := f) (h := g)).1 ?_
  refine CartesianMonoidalCategory.hom_ext _ _ (join.hom_ext_stdSimplex ?_ ?_)
    (join.hom_ext_stdSimplex ?_ ?_) <;>
  simp only [← join.δ_one_comp_stdSimplexIso_inv, ← join.δ_zero_comp_stdSimplexIso_inv,
    Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h₀, reassoc_of% h₁]

/-- The edge of `Δ[0] ⋆ Λ[2, 2]` from the cone point to the vertex `0` of the cospan is the edge
of the square from `(0, 0)` to `(1, 0)`. -/
lemma stdSimplexIso_inv_comp_map_comp_coneIso_hom :
    (join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ 1 ≫ horn₂₂.ι₀₂) ≫
      coneIso.{u}.hom =
    CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) := by
  refine hom_ext_stdSimplex_one ?_ ?_
  · rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc]
    simp [stdSimplex.const_const_eq_δ_rev]
  · rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc]
    simp [stdSimplex.const_const_eq_δ_rev]

/-- The cone point of `Λ[2, 0] ⋆ Δ[0]` is the vertex `(1, 1)` of the square. -/
@[reassoc (attr := simp)]
lemma inr_comp_coconeIso_hom : join.inr _ _ ≫ coconeIso.{u}.hom =
    CartesianMonoidalCategory.lift (stdSimplex.δ 0) (stdSimplex.δ 0) := by
  rw [← cancel_mono toStdSimplex, Category.assoc, coconeIso_hom_comp_toStdSimplex,
    inr_comp_coconeMap]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [yonedaEquiv_lift_comp_toStdSimplex_apply]
  -- `Δ[3]` is `Δ[2 + 0 + 1]` only up to definitional unfolding, so the vertex formula for
  -- `stdSimplexIso` is applied by `Eq.trans`.
  refine (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 2) (m := 0) t).trans ?_
  fin_cases t
  rfl

/-- The edge of the span `Λ[2, 0]` from `0` to `1` is the edge of the square from `(0, 0)` to
`(1, 0)`. -/
@[reassoc (attr := simp)]
lemma ι_two_comp_inl_comp_coconeIso_hom :
    horn.ι 0 2 (by decide) ≫ join.inl _ _ ≫ coconeIso.{u}.hom =
      CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) := by
  rw [← cancel_mono toStdSimplex, Category.assoc, Category.assoc, coconeIso_hom_comp_toStdSimplex,
    inl_comp_coconeMap, horn.ι_ι_assoc]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [yonedaEquiv_lift_comp_toStdSimplex_apply, stdSimplex.yonedaEquiv_comp_apply]
  -- As above, the vertex formula for `stdSimplexIso` is applied by `Eq.trans`.
  refine (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 2) (m := 0) _).trans ?_
  fin_cases t <;> rfl

/-- The edge of the span `Λ[2, 0]` from `0` to `2` is the edge of the square from `(0, 0)` to
`(0, 1)`. -/
@[reassoc (attr := simp)]
lemma ι_one_comp_inl_comp_coconeIso_hom :
    horn.ι 0 1 (by decide) ≫ join.inl _ _ ≫ coconeIso.{u}.hom =
      CartesianMonoidalCategory.lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) := by
  rw [← cancel_mono toStdSimplex, Category.assoc, Category.assoc, coconeIso_hom_comp_toStdSimplex,
    inl_comp_coconeMap, horn.ι_ι_assoc]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [yonedaEquiv_lift_comp_toStdSimplex_apply, stdSimplex.yonedaEquiv_comp_apply]
  refine (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 2) (m := 0) _).trans ?_
  fin_cases t <;> rfl

/-! ### The square as a cocone under a cone on two points

The span `Λ[2, 0]` is the cone `Δ[0] ⋆ ∂Δ[1]` on its two outer vertices, and the cospan `Λ[2, 2]` is
the cocone `∂Δ[1] ⋆ Δ[0]` under them. The square is therefore the double join
`(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]`, read as a cocone under a span, and `Δ[0] ⋆ (∂Δ[1] ⋆ Δ[0])`, read as a cone
over a cospan; the associator of the join compares the two readings. -/

/-- The cone `Δ[0] ⋆ ∂Δ[1]` is glued from its two legs along the cone point. -/
private lemma isPushout_map_id_ι :
    IsPushout (join.map (𝟙 Δ[0]) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
      (join.map (𝟙 Δ[0]) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
      (join.map (𝟙 Δ[0]) (boundary.ι (n := 0) 1)) (join.map (𝟙 Δ[0]) (boundary.ι 0)) :=
  join.isPushout_map_id_left _ boundary.isPushout_ι_one_ι_zero

/-- The span `Λ[2, 0]` is glued from its two edges along the vertex `0`, where the edges are written
as joins of points. -/
private lemma isPushout_stdSimplexIso_hom_comp_ι :
    IsPushout (join.map (𝟙 Δ[0]) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
      (join.map (𝟙 Δ[0]) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
      ((join.stdSimplexIso 0 0).hom ≫ horn₂₀.ι₀₁) ((join.stdSimplexIso 0 0).hom ≫ horn₂₀.ι₀₂) := by
  have := join.isIso_inl (K := (Δ[0] : SSet.{u})) (Subcomplex.not_nonempty_bot (X := Δ[0]))
  have h : stdSimplex.δ 1 ≫ (join.stdSimplexIso.{u} 0 0).inv =
      join.inl _ _ ≫ join.map (𝟙 Δ[0]) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
    rw [join.δ_one_comp_stdSimplexIso_inv, join.inl_map, Category.id_comp]
  exact horn₂₀.isPushout.of_iso (asIso (join.inl _ _)) (join.stdSimplexIso 0 0).symm
    (join.stdSimplexIso 0 0).symm (Iso.refl _) h h (by simp) (by simp)

/-- **The span is a cone on two points**: `Λ[2, 0]` is the cone `Δ[0] ⋆ ∂Δ[1]`, with cone point the
vertex `0`. -/
noncomputable def spanIso : join Δ[0] (∂Δ[1] : SSet.{u}) ≅ Λ[2, 0] :=
  isPushout_map_id_ι.isoIsPushout _ _ isPushout_stdSimplexIso_hom_comp_ι

/-- **The cospan is a cocone under two points**: `Λ[2, 2]` is the cocone `∂Δ[1] ⋆ Δ[0]`, with cone
point the vertex `2`. -/
noncomputable def cospanIso : join (∂Δ[1] : SSet.{u}) Δ[0] ≅ Λ[2, 2] :=
  asIso (Subcomplex.toRange (join.map ∂Δ[1].ι (𝟙 Δ[0]))) ≪≫
    Subcomplex.isoOfPreimageEq (join.stdSimplexIso 1 0) (join.preimage_range_map_boundary_ι_id 1)

/-- Read in `Δ[2]`, the isomorphism `SSet.square.cospanIso` is `SSet.join.stdSimplexIso`. -/
@[reassoc]
lemma cospanIso_hom_ι : cospanIso.{u}.hom ≫ Λ[2, 2].ι =
    join.map ∂Δ[1].ι (𝟙 Δ[0]) ≫ (join.stdSimplexIso 1 0).hom := by
  rw [cospanIso, Iso.trans_hom, asIso_hom, Category.assoc]
  -- The horn `Λ[2, 2]` is `Λ[1 + 0 + 1, Fin.last _]` only up to definitional unfolding.
  exact (congrArg _ (Subcomplex.isoOfPreimageEq_hom_ι _ _)).trans
    (Subcomplex.toRange_ι_assoc _ _)

/-- The leg of the span through the vertex of `∂Δ[1]` opposite to `i` is the edge of `Λ[2, 0]`
opposite to `i + 1`. -/
@[reassoc]
lemma stdSimplexIso_inv_comp_map_ι_comp_spanIso_hom (i : Fin 2) :
    (join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 Δ[0]) (boundary.ι i) ≫ spanIso.{u}.hom =
      horn.ι 0 i.succ i.succ_ne_zero := by
  rw [Iso.inv_comp_eq, spanIso]
  fin_cases i
  · exact isPushout_map_id_ι.inr_isoIsPushout_hom _ _ _
  · exact isPushout_map_id_ι.inl_isoIsPushout_hom _ _ _

/-- Read in `Δ[2]`, the isomorphism `SSet.square.spanIso` is `SSet.join.stdSimplexIso`. -/
@[reassoc]
lemma spanIso_hom_ι : spanIso.{u}.hom ≫ Λ[2, 0].ι =
    join.map (𝟙 Δ[0]) ∂Δ[1].ι ≫ (join.stdSimplexIso 0 1).hom := by
  have h : (join.coneIso.{u} 1).hom = (join.stdSimplexIso 0 1).hom := by
    rw [join.coneIso_hom_eq, eqToHom_refl, Category.comp_id]
  have key (i : Fin 2) : join.map (𝟙 Δ[0]) (boundary.ι i) ≫ spanIso.{u}.hom ≫ Λ[2, 0].ι =
      join.map (𝟙 Δ[0]) (boundary.ι i) ≫ join.map (𝟙 Δ[0]) ∂Δ[1].ι ≫
        (join.stdSimplexIso 0 1).hom := by
    rw [← cancel_epi (join.stdSimplexIso 0 0).inv,
      stdSimplexIso_inv_comp_map_ι_comp_spanIso_hom_assoc, horn.ι_ι, ← join.map_comp_assoc,
      Category.id_comp, boundary.ι_ι, ← h, ← join.coneIso_zero,
      ← join.δ_succ_comp_coneIso_inv_assoc, Iso.inv_hom_id, Category.comp_id]
  exact isPushout_map_id_ι.hom_ext (key 1) (key 0)

/-- The leg of the cospan through the vertex of `∂Δ[1]` opposite to `i` is the edge of `Λ[2, 2]`
opposite to `i`. -/
@[reassoc]
lemma stdSimplexIso_inv_comp_map_ι_comp_cospanIso_hom (i : Fin 2) :
    (join.stdSimplexIso 0 0).inv ≫ join.map (boundary.ι i) (𝟙 Δ[0]) ≫ cospanIso.{u}.hom =
      horn.ι 2 i.castSucc i.castSucc_ne_last := by
  rw [← cancel_mono Λ[2, 2].ι, horn.ι_ι, Category.assoc, Category.assoc, cospanIso_hom_ι,
    ← join.map_comp_assoc, Category.id_comp, boundary.ι_ι,
    ← join.δ_castSucc_comp_stdSimplexIso_inv_assoc, Iso.inv_hom_id, Category.comp_id]

private lemma inl_comp_inl_comp_stdSimplexIso_hom :
    join.inl Δ[0] Δ[1] ≫ (join.stdSimplexIso 0 1).hom ≫ join.inl Δ[2] Δ[0] ≫
      (join.stdSimplexIso.{u} 2 0).hom = join.inl Δ[0] Δ[2] ≫ (join.stdSimplexIso 0 2).hom := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ Fin.ext ?_)
  have h₁ := join.val_yonedaEquiv_comp_inl_comp_stdSimplexIso_hom (n := 2) (m := 0)
    (join.inl Δ[0] Δ[1] ≫ (join.stdSimplexIso.{u} 0 1).hom) t
  have h₂ := join.val_yonedaEquiv_inl_comp_stdSimplexIso_hom.{u} (n := 0) (m := 1) t
  have h₃ := join.val_yonedaEquiv_inl_comp_stdSimplexIso_hom.{u} (n := 0) (m := 2) t
  rw [Category.assoc] at h₁
  exact h₁.trans (h₂.trans h₃.symm)

private lemma inr_comp_inl_comp_stdSimplexIso_hom :
    join.inr Δ[0] Δ[1] ≫ (join.stdSimplexIso 0 1).hom ≫ join.inl Δ[2] Δ[0] ≫
      (join.stdSimplexIso.{u} 2 0).hom = join.inl Δ[1] Δ[0] ≫ (join.stdSimplexIso 1 0).hom ≫
        join.inr Δ[0] Δ[2] ≫ (join.stdSimplexIso 0 2).hom := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ Fin.ext ?_)
  have h₁ := join.val_yonedaEquiv_comp_inl_comp_stdSimplexIso_hom (n := 2) (m := 0)
    (join.inr Δ[0] Δ[1] ≫ (join.stdSimplexIso.{u} 0 1).hom) t
  have h₂ := join.val_yonedaEquiv_inr_comp_stdSimplexIso_hom.{u} (n := 0) (m := 1) t
  have h₃ := join.val_yonedaEquiv_comp_inr_comp_stdSimplexIso_hom (n := 0) (m := 2)
    (join.inl Δ[1] Δ[0] ≫ (join.stdSimplexIso.{u} 1 0).hom) t
  have h₄ := join.val_yonedaEquiv_inl_comp_stdSimplexIso_hom.{u} (n := 1) (m := 0) t
  rw [Category.assoc] at h₁ h₃
  exact h₁.trans (h₂.trans ((h₃.trans (congrArg (0 + 1 + ·) h₄)).symm))

private lemma inr_comp_stdSimplexIso_hom :
    join.inr Δ[2] Δ[0] ≫ (join.stdSimplexIso.{u} 2 0).hom =
      join.inr Δ[1] Δ[0] ≫ (join.stdSimplexIso 1 0).hom ≫
        join.inr Δ[0] Δ[2] ≫ (join.stdSimplexIso 0 2).hom := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ Fin.ext ?_)
  have h₁ := join.val_yonedaEquiv_inr_comp_stdSimplexIso_hom.{u} (n := 2) (m := 0) t
  have h₃ := join.val_yonedaEquiv_comp_inr_comp_stdSimplexIso_hom (n := 0) (m := 2)
    (join.inr Δ[1] Δ[0] ≫ (join.stdSimplexIso.{u} 1 0).hom) t
  have h₄ := join.val_yonedaEquiv_inr_comp_stdSimplexIso_hom.{u} (n := 1) (m := 0) t
  rw [Category.assoc] at h₃
  exact h₁.trans ((h₃.trans (congrArg (0 + 1 + ·) h₄)).trans (by omega)).symm

/-- The two readings of the square, as the cocone `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]` under a span and as the
cone `Δ[0] ⋆ (∂Δ[1] ⋆ Δ[0])` over a cospan, correspond under the associator of the join. -/
@[reassoc]
lemma map_spanIso_hom_comp_coconeIso_hom :
    join.map spanIso.hom (𝟙 _) ≫ coconeIso.{u}.hom =
      (join.associator Δ[0] ∂Δ[1] Δ[0]).hom ≫ join.map (𝟙 _) cospanIso.hom ≫ coneIso.hom := by
  rw [← cancel_mono toStdSimplex]
  simp only [Category.assoc, coconeIso_hom_comp_toStdSimplex, coneIso_hom_comp_toStdSimplex,
    coconeMap, coneMap, ← join.map_comp_assoc, spanIso_hom_ι, cospanIso_hom_ι]
  -- Both sides extend to the double join `(Δ[0] ⋆ Δ[1]) ⋆ Δ[0]`, where they agree on vertices.
  have key : join.map (join.stdSimplexIso.{u} 0 1).hom (𝟙 _) ≫ (join.stdSimplexIso 2 0).hom =
      (join.associator Δ[0] Δ[1] Δ[0]).hom ≫ join.map (𝟙 _) (join.stdSimplexIso 1 0).hom ≫
        (join.stdSimplexIso 0 2).hom := by
    refine join.hom_ext_stdSimplex (join.hom_ext_stdSimplex ?_ ?_) ?_
    · simpa only [join.inl_map_assoc, join.inl_inl_associator_hom_assoc, Category.id_comp] using
        inl_comp_inl_comp_stdSimplexIso_hom
    · simpa only [join.inl_map_assoc, join.inr_inl_associator_hom_assoc, join.inr_map_assoc] using
        inr_comp_inl_comp_stdSimplexIso_hom
    · simpa only [join.inr_map_assoc, join.inr_associator_hom_assoc, Category.id_comp] using
        inr_comp_stdSimplexIso_hom
  have key' := join.map (join.map (𝟙 Δ[0]) ∂Δ[1].ι) (𝟙 Δ[0]) ≫= key
  rw [join.map_associator_hom_assoc, ← join.map_comp_assoc, ← join.map_comp_assoc] at key'
  exact key'

/-- The base `∂Δ[1]` of the cone `Δ[0] ⋆ ∂Δ[1] ≅ Λ[2, 0]` consists of the corners `(1, 0)` and
`(0, 1)` of the square. -/
@[reassoc]
lemma inr_comp_spanIso_hom_comp_inl_comp_coconeIso_hom :
    join.inr _ _ ≫ spanIso.hom ≫ join.inl _ _ ≫ coconeIso.{u}.hom =
      boundary.descOne
        (yonedaEquiv (CartesianMonoidalCategory.lift (stdSimplex.δ 0) (stdSimplex.δ 1)))
        (yonedaEquiv (CartesianMonoidalCategory.lift (stdSimplex.δ 1) (stdSimplex.δ 0))) := by
  refine boundary.hom_ext fun j ↦ ?_
  rw [← cancel_mono toStdSimplex]
  simp only [Category.assoc, coconeIso_hom_comp_toStdSimplex, inl_comp_coconeMap,
    spanIso_hom_ι_assoc, join.inr_map_assoc, boundary.ι_ι_assoc, boundary.ι_descOne_assoc]
  have h₁ := join.val_yonedaEquiv_comp_inl_comp_stdSimplexIso_hom (n := 2) (m := 0)
    (stdSimplex.δ j ≫ join.inr Δ[0] Δ[1] ≫ (join.stdSimplexIso.{u} 0 1).hom) 0
  have h₂ := join.val_yonedaEquiv_comp_inr_comp_stdSimplexIso_hom.{u} (n := 0) (m := 1)
    (stdSimplex.δ j) 0
  simp only [Category.assoc] at h₁
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ Fin.ext ?_)
  obtain rfl : t = 0 := Fin.fin_one_eq_zero t
  refine h₁.trans (h₂.trans ?_)
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [yonedaEquiv_lift_comp_toStdSimplex_apply, val_vertexMap]
    -- Evaluate the face of Δ[1] and the two-entry vertex map.
    rfl
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
    rw [yonedaEquiv_lift_comp_toStdSimplex_apply, val_vertexMap]
    -- Evaluate the face of Δ[1] and the two-entry vertex map.
    rfl

/-- The square as the cocone `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]` under its span, the cone `Δ[0] ⋆ ∂Δ[1]`
on the corners `(1, 0)` and `(0, 1)`. -/
noncomputable def underIso : join (join Δ[0] ∂Δ[1]) Δ[0] ≅ (Δ[1] ⊗ Δ[1] : SSet.{u}) :=
  { hom := join.map spanIso.hom (𝟙 _)
    inv := join.map spanIso.inv (𝟙 _)
    hom_inv_id := by simp [← join.map_comp]
    inv_hom_id := by simp [← join.map_comp] } ≪≫ coconeIso

/-- `SSet.square.underIso` is `SSet.square.coconeIso`, read along `SSet.square.spanIso`. -/
@[reassoc]
lemma underIso_hom : underIso.{u}.hom = join.map spanIso.hom (𝟙 _) ≫ coconeIso.hom :=
  (rfl)

/-- The innermost cone point of `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]` is the vertex `(0, 0)` of the square. -/
@[reassoc (attr := simp)]
lemma inl_comp_inl_comp_underIso_hom : join.inl _ _ ≫ join.inl _ _ ≫ underIso.hom =
    CartesianMonoidalCategory.lift (stdSimplex.δ 1) (stdSimplex.{u}.δ 1) := by
  have h := join.inl _ _ ≫= join.inl _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  rw [← underIso_hom] at h
  simpa only [join.inl_inl_associator_hom_assoc, join.inl_map_assoc, Category.id_comp,
    inl_comp_coneIso_hom] using h

/-- The final cone point of `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]` is the vertex `(1, 1)` of the square. -/
@[reassoc (attr := simp)]
lemma inr_comp_underIso_hom : join.inr _ _ ≫ underIso.hom =
    CartesianMonoidalCategory.lift (stdSimplex.δ 0) (stdSimplex.{u}.δ 0) := by
  rw [underIso_hom, join.inr_map_assoc, Category.id_comp, inr_comp_coconeIso_hom]

/-- The vertex `0` of `∂Δ[1]` in `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]` is the vertex `(1, 0)` of the square. -/
@[reassoc (attr := simp)]
lemma ι_one_comp_inr_comp_inl_comp_underIso_hom :
    boundary.ι 1 ≫ join.inr _ _ ≫ join.inl _ _ ≫ underIso.hom =
      CartesianMonoidalCategory.lift (stdSimplex.δ 0) (stdSimplex.{u}.δ 1) := by
  have h := boundary.ι 1 ≫= inr_comp_spanIso_hom_comp_inl_comp_coconeIso_hom.{u}
  rw [boundary.ι_one_comp_descOne, Equiv.symm_apply_apply] at h
  rw [underIso_hom, join.inl_map_assoc, h]

open CartesianMonoidalCategory in
/-- The edge of the cocone `Λ[2, 0] ⋆ Δ[0]` from the vertex `2` of the span to the cone point is the
edge of the square from `(0, 1)` to `(1, 1)`. -/
@[reassoc]
lemma stdSimplexIso_inv_comp_map_const_comp_coconeIso_hom :
    (join.stdSimplexIso 0 0).inv ≫
      join.map (const (horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)))) (𝟙 _) ≫
        coconeIso.{u}.hom = lift (𝟙 Δ[1]) (const (stdSimplex.const 1 1 _)) := by
  -- A map from `Δ[1]` to the square is determined by its restrictions to the two vertices.
  have key {a b : (Δ[1] : SSet.{u}) ⟶ Δ[1]} (h₁ : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b)
      (h₀ : stdSimplex.δ 0 ≫ a = stdSimplex.δ 0 ≫ b) : a = b := by
    refine yonedaEquiv.injective (congrArg Edge.edge (Subsingleton.elim
      (Edge.mk (yonedaEquiv a) rfl rfl) (Edge.mk (yonedaEquiv b) ?_ ?_)))
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h₁]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h₀]
  suffices ∀ {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}, stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g →
      stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g → f = g by
    apply this
    · rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc, ← const_comp,
        Category.assoc, ι_one_comp_inl_comp_coconeIso_hom]
      simp only [comp_lift, Category.comp_id, comp_const]
      exact congrArg (lift · _) (stdSimplex.const_const_eq_δ_rev 0)
    · rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc, Category.id_comp,
        inr_comp_coconeIso_hom, comp_lift, Category.comp_id, comp_const]
      exact congrArg (lift _ ·) (stdSimplex.const_const_eq_δ_rev 1).symm
  intro f g h₁ h₀
  apply CartesianMonoidalCategory.hom_ext
  · exact key (by simpa using congrArg (· ≫ fst _ _) h₁) (by simpa using congrArg (· ≫ fst _ _) h₀)
  · exact key (by simpa using congrArg (· ≫ snd _ _) h₁) (by simpa using congrArg (· ≫ snd _ _) h₀)

variable {C : SSet.{u}}

/-! ### Vertices and edges of a square -/

/-- The vertex `(a, b)` of a square. The face `δ i` of `Δ[1]` is the vertex opposite to `i`. -/
noncomputable def vertex (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) : C _⦋0⦌ :=
  yonedaEquiv (CartesianMonoidalCategory.lift (stdSimplex.δ a.rev) (stdSimplex.δ b.rev) ≫ τ)

/-- The vertex `(a, b)` of a square, as the restriction of the square to a point. -/
lemma vertex_def (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) : vertex τ a b =
    yonedaEquiv (CartesianMonoidalCategory.lift (stdSimplex.δ a.rev) (stdSimplex.δ b.rev) ≫ τ) :=
  (rfl)

/-- The point `(a, b)` of the square `Δ[1] ⊗ Δ[1]`. -/
noncomputable def point (a b : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b)

/-- The point `(a, b)` is the pair of the vertices `a` and `b` of `Δ[1]`. -/
lemma point_def (a b : Fin 2) : point.{u} a b =
    ((stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) :
      (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :=
  (rfl)

/-- Interchanging the coordinates of the square sends the point `(a, b)` to `(b, a)`. -/
lemma braiding_hom_app_point (a b : Fin 2) :
    (β_ Δ[1] Δ[1]).hom.app _ (point.{u} a b) = point b a := by
  rw [point_def, point_def, Functor.Monoidal.braiding_hom_app_apply]

/-- The face of `Δ[1]` opposite to the vertex `a.rev` is the vertex `a`. -/
lemma yonedaEquiv_δ_rev (a : Fin 2) :
    yonedaEquiv (stdSimplex.δ.{u} a.rev) = stdSimplex.obj₀Equiv.symm a := by
  ext i
  fin_cases i
  fin_cases a <;> rfl

/-- The vertex `(a, b)` of a square is its value at the point `(a, b)`. -/
lemma app_point (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) :
    τ.app _ (point a b) = vertex τ a b := by
  rw [vertex_def, yonedaEquiv_comp]
  exact congrArg (τ.app _) (Prod.ext (yonedaEquiv_δ_rev a).symm (yonedaEquiv_δ_rev b).symm)

/-- The point `(a, b)` is the pair of the faces of `Δ[1]` opposite to the other vertices. -/
lemma yonedaEquiv_lift_δ_rev (a b : Fin 2) :
    yonedaEquiv (CartesianMonoidalCategory.lift (stdSimplex.δ.{u} a.rev) (stdSimplex.δ b.rev)) =
      point a b := by
  have h := (vertex_def (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) a b).symm.trans (app_point (𝟙 _) a b).symm
  rwa [Category.comp_id, NatTrans.id_app, ConcreteCategory.id_apply] at h

/-- The point `(a, b)` lies on the side of the square with second coordinate `b`. -/
lemma lift_id_const_app_vertex (a b : Fin 2) :
    (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const.{u} 1 b _))).app _
      (stdSimplex.obj₀Equiv.symm a) = point a b :=
  Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ stdSimplex.const_app_apply b
    (stdSimplex.obj₀Equiv.{u}.symm a) j)

/-- The point `(a, b)` lies on the side of the square with first coordinate `a`. -/
lemma lift_const_id_app_vertex (a b : Fin 2) :
    (CartesianMonoidalCategory.lift (const (stdSimplex.const.{u} 1 a _)) (𝟙 Δ[1])).app _
      (stdSimplex.obj₀Equiv.symm b) = point a b :=
  Prod.ext (stdSimplex.ext _ _ fun j ↦ stdSimplex.const_app_apply a
    (stdSimplex.obj₀Equiv.{u}.symm b) j) rfl

/-- The vertices of the base of the cone `Δ[0] ⋆ Λ[2, 2]` are the points `(1, 0)`, `(0, 1)` and
`(1, 1)` of the square. -/
lemma inr_comp_coneIso_hom_app_vertex (w : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    (join.inr _ _ ≫ coneIso.hom).app _ w = ![point 1 0, point 0 1, point 1 1] (w.val 0) := by
  have h₁ (a : Fin 2) : (join.inr _ _ ≫ coneIso.hom).app _ ((horn.ι 2 1 (by decide)).app _
      (stdSimplex.obj₀Equiv.symm a)) = point.{u} 1 a := by
    rw [← NatTrans.comp_app_apply, ι_one_comp_inr_comp_coneIso_hom, lift_const_id_app_vertex]
  have h₀ (a : Fin 2) : (join.inr _ _ ≫ coneIso.hom).app _ ((horn.ι 2 0 (by decide)).app _
      (stdSimplex.obj₀Equiv.symm a)) = point.{u} a 1 := by
    rw [← NatTrans.comp_app_apply, ι_zero_comp_inr_comp_coneIso_hom, lift_id_const_app_vertex]
  have hw (i : Fin 3) (z : (Λ[2, 2] : SSet.{u}) _⦋0⦌) (hz : z.val 0 = i) (hi : w.val 0 = i) :
      w = z := by
    apply Subtype.ext
    ext j
    obtain rfl := Fin.fin_one_eq_zero j
    exact congrArg Fin.val (hi.trans hz.symm)
  generalize hi : w.val 0 = i
  fin_cases i
  · exact (congrArg _ (hw 0 _ (by rfl) hi)).trans (h₁ 0)
  · exact (congrArg _ (hw 1 _ (by rfl) hi)).trans (h₀ 0)
  · exact (congrArg _ (hw 2 _ (by rfl) hi)).trans (h₁ 1)

/-- Transposing a square interchanges its two vertex coordinates. -/
@[simp]
lemma vertex_flip (σ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) :
    vertex ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) a b = vertex σ b a := by
  rw [vertex_def, vertex_def, ← Category.assoc]
  rw [CartesianMonoidalCategory.lift_braiding_hom]

/-- The edge of a square from the vertex `(0, b)` to the vertex `(1, b)`. -/
noncomputable def edgeFst (τ : Δ[1] ⊗ Δ[1] ⟶ C) (b : Fin 2) :
    C.Edge (vertex τ 0 b) (vertex τ 1 b) :=
  Edge.mk (yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 b _)) ≫ τ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
        Category.comp_id, comp_const,
        stdSimplex.const_const_eq_δ_rev, vertex_def]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
        Category.comp_id, comp_const,
        stdSimplex.const_const_eq_δ_rev, vertex_def]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rfl)

/-- The simplex underlying `SSet.square.edgeFst`. -/
lemma edgeFst_edge (τ : Δ[1] ⊗ Δ[1] ⟶ C) (b : Fin 2) : (edgeFst τ b).edge = yonedaEquiv
    (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 b _)) ≫ τ) :=
  (rfl)

/-- The edge of a square from the vertex `(a, 0)` to the vertex `(a, 1)`. -/
noncomputable def edgeSnd (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a : Fin 2) :
    C.Edge (vertex τ a 0) (vertex τ a 1) :=
  Edge.mk (yonedaEquiv
      (CartesianMonoidalCategory.lift (const (stdSimplex.const 1 a _)) (𝟙 Δ[1]) ≫ τ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
        Category.comp_id, comp_const,
        stdSimplex.const_const_eq_δ_rev, vertex_def]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
        Category.comp_id, comp_const,
        stdSimplex.const_const_eq_δ_rev, vertex_def]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rfl)

/-- The simplex underlying `SSet.square.edgeSnd`. -/
lemma edgeSnd_edge (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a : Fin 2) : (edgeSnd τ a).edge = yonedaEquiv
    (CartesianMonoidalCategory.lift (const (stdSimplex.const 1 a _)) (𝟙 Δ[1]) ≫ τ) :=
  (rfl)

/-- Transposing a square interchanges its edges in the two directions. -/
@[simp]
lemma edgeSnd_flip_edge (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a : Fin 2) :
    (edgeSnd ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ τ) a).edge = (edgeFst τ a).edge := by
  rw [edgeSnd_edge, edgeFst_edge, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]

/-- Transposing a square interchanges its edges in the two directions. -/
@[simp]
lemma edgeFst_flip_edge (τ : Δ[1] ⊗ Δ[1] ⟶ C) (b : Fin 2) :
    (edgeFst ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ τ) b).edge = (edgeSnd τ b).edge := by
  rw [edgeFst_edge, edgeSnd_edge, ← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]

open CartesianMonoidalCategory in
/-- The horizontal edges of a square which is constant in the horizontal direction are the
identities of the vertices of its vertical edge. -/
@[simp]
lemma edgeFst_snd_comp_edge (e : Δ[1] ⟶ C) (b : Fin 2) :
    (edgeFst (snd Δ[1] Δ[1] ≫ e) b).edge = (Edge.id (C.δ b.rev (yonedaEquiv e))).edge := by
  rw [edgeFst_edge, lift_snd_assoc, ← stdSimplex.yonedaEquiv_δ_comp,
    ← stdSimplex.const_const_eq_δ_rev, const_comp, const_comp, yonedaEquiv_const,
    yonedaEquiv_const_one]

open CartesianMonoidalCategory in
/-- The vertical edges of a square which is constant in the horizontal direction are the given
edge. -/
@[simp]
lemma edgeSnd_snd_comp_edge (e : Δ[1] ⟶ C) (a : Fin 2) :
    (edgeSnd (snd Δ[1] Δ[1] ≫ e) a).edge = yonedaEquiv e := by
  rw [edgeSnd_edge, lift_snd_assoc, Category.id_comp]

open CartesianMonoidalCategory in
/-- Reversing both coordinates of a square, read in the opposite simplicial set, exchanges its two
horizontal edges and reverses their direction. -/
@[simp]
lemma edgeFst_opIso_inv_comp_edge (τ : Δ[1] ⊗ Δ[1] ⟶ C) (b : Fin 2) :
    (edgeFst ((prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map τ) b).edge =
      C.opObjEquiv.symm (edgeFst τ b.rev).edge := by
  have h : lift (𝟙 (Δ[1] : SSet.{u})) (const (stdSimplex.const 1 b _)) ≫
      (prodStdSimplex.opIso 1 1).inv = (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (lift (𝟙 Δ[1]) (const (stdSimplex.const 1 b.rev _))) := by
    rw [← cancel_mono (prodStdSimplex.opIso 1 1).hom, Category.assoc, Iso.inv_hom_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp [← CategoryTheory.Functor.map_comp_assoc]
    · simp only [Category.assoc, prodStdSimplex.opIso_hom_snd, Category.comp_id, lift_snd,
        ← CategoryTheory.Functor.map_comp_assoc]
      rw [stdSimplex.opFunctor_map_const_comp_opIso_hom, Fin.rev_rev, comp_const]
  rw [edgeFst_edge, reassoc_of% h, ← CategoryTheory.Functor.map_comp,
    stdSimplex.yonedaEquiv_opIso_inv_comp_opFunctor_map, edgeFst_edge]

/-! The triangles `prodStdSimplex₁.ι 1` and `prodStdSimplex₁.ι 0` of a square pass through the
vertices `(1, 0)` and `(0, 1)`. Its four edges are faces of them. -/

/-- The edge from `(0, 0)` to `(1, 0)` is the first edge of the triangle through `(1, 0)`. -/
lemma edgeFst_zero_edge_eq_δ (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    (edgeFst τ 0).edge = C.δ 2 (yonedaEquiv (prodStdSimplex₁.ι 1 ≫ τ)) := by
  rw [edgeFst_edge, ← stdSimplex.yonedaEquiv_δ_comp, prodStdSimplex₁.δ_two_ι_one_eq_lift_assoc,
    ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
  -- Fin.rev exchanges the two vertices of Δ[1] by definition.
  rfl

/-- The edge from `(1, 0)` to `(1, 1)` is the last edge of the triangle through `(1, 0)`. -/
lemma edgeSnd_one_edge_eq_δ (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    (edgeSnd τ 1).edge = C.δ 0 (yonedaEquiv (prodStdSimplex₁.ι 1 ≫ τ)) := by
  rw [edgeSnd_edge, ← stdSimplex.yonedaEquiv_δ_comp, prodStdSimplex₁.δ_zero_ι_one_eq_lift_assoc,
    ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
  -- Fin.rev exchanges the two vertices of Δ[1] by definition.
  rfl

/-- The edge from `(0, 0)` to `(0, 1)` is the first edge of the triangle through `(0, 1)`. -/
lemma edgeSnd_zero_edge_eq_δ (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    (edgeSnd τ 0).edge = C.δ 2 (yonedaEquiv (prodStdSimplex₁.ι 0 ≫ τ)) := by
  rw [edgeSnd_edge, ← stdSimplex.yonedaEquiv_δ_comp, prodStdSimplex₁.δ_two_ι_zero_eq_lift_assoc,
    ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
  -- Fin.rev exchanges the two vertices of Δ[1] by definition.
  rfl

/-- The edge from `(0, 1)` to `(1, 1)` is the last edge of the triangle through `(0, 1)`. -/
lemma edgeFst_one_edge_eq_δ (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    (edgeFst τ 1).edge = C.δ 0 (yonedaEquiv (prodStdSimplex₁.ι 0 ≫ τ)) := by
  rw [edgeFst_edge, ← stdSimplex.yonedaEquiv_δ_comp, prodStdSimplex₁.δ_zero_ι_zero_eq_lift_assoc,
    ← comp_const (stdSimplex.σ 0), stdSimplex.const_const_eq_δ_rev]
  -- Fin.rev exchanges the two vertices of Δ[1] by definition.
  rfl

/-- The side of the square with first coordinate `a` factors through its projection to the second
coordinate. -/
lemma δ_rev_tensorHom_id (a : Fin 2) :
    stdSimplex.δ a.rev ⊗ₘ 𝟙 (Δ[1] : SSet.{u}) = CartesianMonoidalCategory.snd _ _ ≫
      CartesianMonoidalCategory.lift (const (stdSimplex.const 1 a _)) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.tensorHom_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
      comp_const, ← stdSimplex.const_const_eq_δ_rev, comp_const]
  · simp

/-- Two squares agree along the sides with first coordinates `a` and `b` exactly when the edges
of the squares along these sides are equal. -/
lemma δ_rev_tensorHom_id_comp_eq_iff (σ τ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) :
    (stdSimplex.δ a.rev ⊗ₘ 𝟙 Δ[1]) ≫ σ = (stdSimplex.δ b.rev ⊗ₘ 𝟙 Δ[1]) ≫ τ ↔
      (edgeSnd σ a).edge = (edgeSnd τ b).edge := by
  have : IsSplitEpi (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[1]) :=
    ⟨⟨{ section_ := CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
        id := CartesianMonoidalCategory.lift_snd _ _ }⟩⟩
  rw [δ_rev_tensorHom_id, δ_rev_tensorHom_id, Category.assoc, Category.assoc, cancel_epi,
    edgeSnd_edge, edgeSnd_edge, yonedaEquiv.apply_eq_iff_eq]

/-! ### Squares with given corners -/

/-- The corners `(1, 0)` and `(0, 1)` of a square. -/
noncomputable def corners (τ : Δ[1] ⊗ Δ[1] ⟶ C) : (∂Δ[1] : SSet.{u}) ⟶ C :=
  boundary.descOne (vertex τ 1 0) (vertex τ 0 1)

/-- The corners of a square are its vertices `(1, 0)` and `(0, 1)`. -/
lemma corners_def (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    corners τ = boundary.descOne (vertex τ 1 0) (vertex τ 0 1) :=
  (rfl)

/-- The corners of a square are `a` and `b` exactly when its vertices `(1, 0)` and `(0, 1)` are. -/
lemma corners_eq_descOne_iff {τ : Δ[1] ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌} :
    corners τ = boundary.descOne a b ↔ vertex τ 1 0 = a ∧ vertex τ 0 1 = b := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [corners_def, ha, hb]⟩
  rw [corners_def] at h
  have h₁ := congr(boundary.ι 1 ≫ $h)
  have h₀ := congr(boundary.ι 0 ≫ $h)
  rw [boundary.ι_one_comp_descOne, boundary.ι_one_comp_descOne] at h₁
  rw [boundary.ι_zero_comp_descOne, boundary.ι_zero_comp_descOne] at h₀
  exact ⟨yonedaEquiv.symm.injective h₁, yonedaEquiv.symm.injective h₀⟩

/-! ### The diagonal square of an edge -/

/-- The *diagonal square* `(a, b) ↦ f (a ⊓ b)` of an edge `f : y ⟶ x`, the composite of `f` with
the contraction `SSet.stdSimplex.contraction 1` of `Δ[1]`. Its edges into `(1, 1)` are `f`, and its
edges out of `(0, 0)` are the identity of `y`. -/
noncomputable def diagonal (f : Δ[1] ⟶ C) : Δ[1] ⊗ Δ[1] ⟶ C :=
  (stdSimplex.contraction 1).h ≫ f

lemma diagonal_def (f : Δ[1] ⟶ C) : diagonal f = (stdSimplex.contraction 1).h ≫ f :=
  (rfl)

/-- The edge of the diagonal square of `f` from `(0, 1)` to `(1, 1)` is `f`. -/
@[simp]
lemma edgeFst_diagonal_one_edge (f : Δ[1] ⟶ C) : (edgeFst (diagonal f) 1).edge = yonedaEquiv f := by
  -- The side `b = 1` of the square is the end `ι₁` of the contraction, where it is the identity.
  rw [edgeFst_edge, diagonal_def, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_one_eq_comp_ι₁,
    Category.id_comp, Homotopy.h₁_assoc, Category.id_comp]

/-- The edge of the diagonal square of `f` from `(0, 0)` to `(1, 0)` is the identity of the source
of `f`. -/
@[simp]
lemma edgeFst_diagonal_zero_edge (f : Δ[1] ⟶ C) :
    (edgeFst (diagonal f) 0).edge = C.σ 0 (C.δ 1 (yonedaEquiv f)) := by
  -- The side `b = 0` of the square is the end `ι₀` of the contraction, where it is constant at `0`.
  rw [edgeFst_edge, diagonal_def, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_zero_eq_comp_ι₀,
    Category.id_comp, Homotopy.h₀_assoc]
  simp only [σ_zero_eq_yonedaEquiv_const, ← stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const]

/-- The edge of the diagonal square of `f` from `(1, 0)` to `(1, 1)` is `f`. -/
@[simp]
lemma edgeSnd_diagonal_one_edge (f : Δ[1] ⟶ C) : (edgeSnd (diagonal f) 1).edge = yonedaEquiv f := by
  rw [edgeSnd_edge, diagonal_def, ← stdSimplex.obj₀Equiv_symm_apply,
    stdSimplex.lift_const_one_contraction_h_assoc, Category.id_comp]

/-- The edge of the diagonal square of `f` from `(0, 0)` to `(0, 1)` is the identity of the source
of `f`. -/
@[simp]
lemma edgeSnd_diagonal_zero_edge (f : Δ[1] ⟶ C) :
    (edgeSnd (diagonal f) 0).edge = C.σ 0 (C.δ 1 (yonedaEquiv f)) := by
  rw [edgeSnd_edge, diagonal_def, ← stdSimplex.obj₀Equiv_symm_apply,
    stdSimplex.lift_const_zero_contraction_h_assoc]
  simp only [σ_zero_eq_yonedaEquiv_const, ← stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const]

/-- A square commutes in the homotopy category: the two composites of its edges from the vertex
`(0, 0)` to the vertex `(1, 1)` are equal. The edges are given by their `1`-simplices, so that
their endpoints need not be written as vertices of the square. -/
lemma homMk_comp_homMk_eq_of_edge_eq (τ : Δ[1] ⊗ Δ[1] ⟶ C) {x y z w : C _⦋0⦌}
    {f : C.Edge x y} {g : C.Edge y w} {f' : C.Edge x z} {g' : C.Edge z w}
    (hf : (edgeFst τ 0).edge = f.edge) (hg : (edgeSnd τ 1).edge = g.edge)
    (hf' : (edgeSnd τ 0).edge = f'.edge) (hg' : (edgeFst τ 1).edge = g'.edge) :
    HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g =
      HomotopyCategory.homMk f' ≫ HomotopyCategory.homMk g' := by
  -- Transport the commutative square of the edge `ι` of `Δ[1]` with itself along `τ`.
  let v (a : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.const 1 a _
  have hv (a : Fin 2) : yonedaEquiv (stdSimplex.δ a.rev) = v a := by
    rw [← stdSimplex.const_const_eq_δ_rev, yonedaEquiv_const]
  let ι : (Δ[1] : SSet.{u}).Edge (v 0) (v 1) := Edge.mk (yonedaEquiv (𝟙 _))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]; exact hv 0)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]; exact hv 1)
  have hι : ι.edge = yonedaEquiv (𝟙 _) := Edge.mk_edge _ _ _
  have hfst (b : Fin 2) : ((ι.tensor (.id (v b))).map τ).edge = (edgeFst τ b).edge := by
    rw [edgeFst_edge, yonedaEquiv_comp, ← Category.id_comp (CartesianMonoidalCategory.lift _ _),
      yonedaEquiv_comp, lift_id_const_app_one, Edge.map_edge, Edge.tensor_edge, hι]
  have hsnd (a : Fin 2) : (((Edge.id (v a)).tensor ι).map τ).edge = (edgeSnd τ a).edge := by
    rw [edgeSnd_edge, yonedaEquiv_comp, ← Category.id_comp (CartesianMonoidalCategory.lift _ _),
      yonedaEquiv_comp, lift_const_id_app_one, Edge.map_edge, Edge.tensor_edge, hι]
  replace hf := (hfst 0).trans hf
  replace hg := (hsnd 1).trans hg
  replace hf' := (hsnd 0).trans hf'
  replace hg' := (hfst 1).trans hg'
  obtain rfl : _ = x := by rw [← f.src_eq, ← hf, Edge.src_eq]
  obtain rfl : _ = y := by rw [← f.tgt_eq, ← hf, Edge.tgt_eq]
  obtain rfl : _ = z := by rw [← f'.tgt_eq, ← hf', Edge.tgt_eq]
  obtain rfl : _ = w := by rw [← g.tgt_eq, ← hg, Edge.tgt_eq]
  rw [← Edge.ext hf, ← Edge.ext hg, ← Edge.ext hf', ← Edge.ext hg']
  -- Truncating a product of edges gives the product of the truncated edges, by definition.
  have sq : HomotopyCategory.homMk (ι.tensor (.id (v 0))) ≫
      HomotopyCategory.homMk ((Edge.id (v 1)).tensor ι) =
        HomotopyCategory.homMk ((Edge.id (v 0)).tensor ι) ≫
          HomotopyCategory.homMk (ι.tensor (.id (v 1))) :=
    Truncated.HomotopyCategory.BinaryProduct.square ι.toTruncated ι.toTruncated
  simpa only [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_obj_mk] using
    congrArg (mapHomotopyCategory τ).map sq

end square

/-- Two `2`-simplices with the same long edge are the halves of a square: the first is its triangle
through the vertex `(1, 0)`, and the second is its triangle through the vertex `(0, 1)`. The edges
of the square are the other edges of the two `2`-simplices. -/
lemma Edge.CompStruct.exists_square {C : SSet.{u}} {x y z w : C _⦋0⦌} {f : C.Edge x y}
    {g : C.Edge y w} {f' : C.Edge x z} {g' : C.Edge z w} {d : C.Edge x w} (s : CompStruct f g d)
    (s' : CompStruct f' g' d) :
    ∃ τ : Δ[1] ⊗ Δ[1] ⟶ C, yonedaEquiv (prodStdSimplex₁.ι 1 ≫ τ) = s.simplex ∧
      yonedaEquiv (prodStdSimplex₁.ι 0 ≫ τ) = s'.simplex ∧
      (square.edgeFst τ 0).edge = f.edge ∧ (square.edgeSnd τ 1).edge = g.edge ∧
      (square.edgeSnd τ 0).edge = f'.edge ∧ (square.edgeFst τ 1).edge = g'.edge := by
  let τ := prodStdSimplex₁.squareDesc (yonedaEquiv.symm s'.simplex) (yonedaEquiv.symm s.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁, s'.d₁])
  have h₁ : yonedaEquiv (prodStdSimplex₁.ι 1 ≫ τ) = s.simplex := by
    rw [prodStdSimplex₁.ι_one_squareDesc, Equiv.apply_symm_apply]
  have h₀ : yonedaEquiv (prodStdSimplex₁.ι 0 ≫ τ) = s'.simplex := by
    rw [prodStdSimplex₁.ι_zero_squareDesc, Equiv.apply_symm_apply]
  exact ⟨τ, h₁, h₀, by rw [square.edgeFst_zero_edge_eq_δ, h₁, s.d₂],
    by rw [square.edgeSnd_one_edge_eq_δ, h₁, s.d₀],
    by rw [square.edgeSnd_zero_edge_eq_δ, h₀, s'.d₂],
    by rw [square.edgeFst_one_edge_eq_δ, h₀, s'.d₀]⟩

end SSet
