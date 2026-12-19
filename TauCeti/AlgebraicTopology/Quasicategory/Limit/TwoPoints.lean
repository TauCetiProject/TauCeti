/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.ZeroVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout

/-!
# Cones over two points and cocones under two points

A pair of vertices `x` and `y` of a simplicial set `C` is a diagram
`SSet.boundary.descOne x y : ∂Δ[1] ⟶ C`. If `y` is terminal, then a cone over this pair is as good
as its leg to `x`: the projection from cones over the pair to cones over `x` is a trivial
fibration (`SSet.slice.rlp_map_ι_one_descOne`), so that cones over the pair with the same leg to
`x` are isomorphic in the homotopy category of cones (`SSet.slice.nonempty_iso_of_leg_edge_eq`).
If `x` is terminal as well, then also the projection from cones over the pair to their cone points
is a trivial fibration (`SSet.slice.rlp_π_descOne`). The dual statements hold for cocones and
initial vertices.

For an arbitrary pair `p : ∂Δ[1] ⟶ C`, the join `Y ⋆ ∂Δ[1]` is the union of two copies of
`Y ⋆ Δ[0]` along `Y`. So a vertex of the slice over `p` is a pair of edges with a common source
(`SSet.slice.exists_leg_edge_eq`), and an edge of the slice is a pair of `2`-simplices with a
common first edge (`SSet.slice.exists_edge_map_π_eq`). Dually for the coslice
(`SSet.coslice.exists_leg_edge_eq`, `SSet.coslice.exists_edge_map_π_eq`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and §1.2.12.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} {x y : C _⦋0⦌}

namespace slice

/-- If `y` is terminal, then the projection from cones over the pair `x`, `y` to cones over `x` is
a trivial fibration. -/
lemma rlp_map_ι_one_descOne (x : C _⦋0⦌) (hy : C.IsTerminalVertex y) :
    (monomorphisms SSet.{u}).rlp (slice.map (p := boundary.descOne x y) (q := yonedaEquiv.symm x)
      (boundary.ι 1) (𝟙 C)
      (by rw [Category.comp_id, boundary.ι_one_comp_descOne])) := by
  have hx' : boundary.ι 1 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm x := by
    rw [Category.comp_id, boundary.ι_one_comp_descOne]
  have hy' : boundary.ι 0 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm y := by
    rw [Category.comp_id, boundary.ι_zero_comp_descOne]
  let q := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm x
  have sq := slice.isPullback_map_of_isPushout boundary.isPushout_ι_one_ι_zero
    hx' hy' (pA := q) (by simp [q]) (Subcomplex.isInitialBot.hom_ext _ _)
  have := slice.isIso_π q Subcomplex.not_nonempty_bot
  refine (monomorphisms SSet.{u}).rlp.of_isPullback sq.flip ?_
  rw [← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ (slice.π q), slice.map_π,
    Category.comp_id]
  exact (isTerminalVertex_iff_rlp_monomorphisms_π y).1 hy

/-- If `x` and `y` are terminal, then the projection from cones over the pair `x`, `y` to their
cone points is a trivial fibration. -/
lemma rlp_π_descOne (hx : C.IsTerminalVertex x) (hy : C.IsTerminalVertex y) :
    (monomorphisms SSet.{u}).rlp (slice.π (boundary.descOne x y)) := by
  rw [← Category.comp_id (slice.π _), ← slice.map_π (q := yonedaEquiv.symm x) (boundary.ι 1) (𝟙 C)
    (by rw [Category.comp_id, boundary.ι_one_comp_descOne])]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_map_ι_one_descOne x hy)
    ((isTerminalVertex_iff_rlp_monomorphisms_π x).1 hx)

/-- If `y` is terminal, then two cones over the pair `x`, `y` with the same leg at `x` are
isomorphic in the homotopy category of cones. -/
lemma nonempty_iso_of_leg_edge_eq (hy : C.IsTerminalVertex y)
    {a b : (slice (boundary.descOne x y)) _⦋0⦌}
    (h : (leg a (yonedaEquiv (boundary.ι 1))).edge = (leg b (yonedaEquiv (boundary.ι 1))).edge) :
    Nonempty (mk a ≅ mk b) := by
  have h₁ := map_id_comp_objEquiv a (yonedaEquiv (boundary.ι 1))
  have h₂ := map_id_comp_objEquiv b (yonedaEquiv (boundary.ι 1))
  rw [Equiv.symm_apply_apply] at h₁ h₂
  have w : boundary.ι 1 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm x := by
    rw [Category.comp_id, boundary.ι_one_comp_descOne]
  have key : (slice.map _ _ w).app _ a = (slice.map _ _ w).app _ b := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, Category.comp_id, Category.comp_id]
    exact h₁.trans ((by rw [h] : _ = _).trans h₂.symm)
  exact nonempty_iso_mk_of_rlp_monomorphisms (rlp_map_ι_one_descOne x hy) key

end slice

namespace coslice

/-- If `y` is initial, then the projection from cocones under the pair `x`, `y` to cocones under
`x` is a trivial fibration. -/
lemma rlp_map_ι_one_descOne (x : C _⦋0⦌) (hy : C.IsInitialVertex y) :
    (monomorphisms SSet.{u}).rlp (coslice.map (p := boundary.descOne x y) (q := yonedaEquiv.symm x)
      (boundary.ι 1) (𝟙 C)
      (by rw [Category.comp_id, boundary.ι_one_comp_descOne])) := by
  have hx' : boundary.ι 1 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm x := by
    rw [Category.comp_id, boundary.ι_one_comp_descOne]
  have hy' : boundary.ι 0 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm y := by
    rw [Category.comp_id, boundary.ι_zero_comp_descOne]
  let q := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm x
  have sq := coslice.isPullback_map_of_isPushout boundary.isPushout_ι_one_ι_zero
    hx' hy' (pA := q) (by simp [q]) (Subcomplex.isInitialBot.hom_ext _ _)
  have := coslice.isIso_π q Subcomplex.not_nonempty_bot
  refine (monomorphisms SSet.{u}).rlp.of_isPullback sq.flip ?_
  rw [← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ (coslice.π q), coslice.map_π,
    Category.comp_id]
  exact (isInitialVertex_iff_rlp_monomorphisms_π y).1 hy

/-- If `x` and `y` are initial, then the projection from cocones under the pair `x`, `y` to their
cone points is a trivial fibration. -/
lemma rlp_π_descOne (hx : C.IsInitialVertex x) (hy : C.IsInitialVertex y) :
    (monomorphisms SSet.{u}).rlp (coslice.π (boundary.descOne x y)) := by
  rw [← Category.comp_id (coslice.π _),
    ← coslice.map_π (q := yonedaEquiv.symm x) (boundary.ι 1) (𝟙 C)
    (by rw [Category.comp_id, boundary.ι_one_comp_descOne])]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_map_ι_one_descOne x hy)
    ((isInitialVertex_iff_rlp_monomorphisms_π x).1 hx)

/-- If `y` is initial, then two cocones under the pair `x`, `y` with the same leg at `x` are
isomorphic in the homotopy category of cocones. -/
lemma nonempty_iso_of_leg_edge_eq (hy : C.IsInitialVertex y)
    {a b : (coslice (boundary.descOne x y)) _⦋0⦌}
    (h : (leg a (yonedaEquiv (boundary.ι 1))).edge = (leg b (yonedaEquiv (boundary.ι 1))).edge) :
    Nonempty (mk a ≅ mk b) := by
  have h₁ := map_id_comp_objEquiv a (yonedaEquiv (boundary.ι 1))
  have h₂ := map_id_comp_objEquiv b (yonedaEquiv (boundary.ι 1))
  rw [Equiv.symm_apply_apply] at h₁ h₂
  have w : boundary.ι 1 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm x := by
    rw [Category.comp_id, boundary.ι_one_comp_descOne]
  have key : (coslice.map _ _ w).app _ a = (coslice.map _ _ w).app _ b := by
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, Category.comp_id,
      Category.comp_id]
    exact h₁.trans ((by rw [h] : _ = _).trans h₂.symm)
  exact nonempty_iso_mk_of_rlp_monomorphisms (rlp_map_ι_one_descOne x hy) key

end coslice

/-! ### Vertices and edges of cones over two points -/

section Gluing

variable {p : (∂Δ[1] : SSet.{u}) ⟶ C}

namespace slice

/-- Two edges with a common source `w` to the two points of `p` are the legs of a cone over `p`
with cone point `w`. -/
lemma exists_leg_edge_eq (w : C _⦋0⦌)
    (f : ∀ i : Fin 2, C.Edge w (p.app _ (yonedaEquiv (boundary.ι i)))) :
    ∃ x : (slice p) _⦋0⦌, (π p).app _ x = w ∧
      ∀ i : Fin 2, (leg x (yonedaEquiv (boundary.ι i))).edge = (f i).edge := by
  let g (i : Fin 2) : join Δ[0] Δ[0] ⟶ C :=
    (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (f i).edge
  have hinl (i : Fin 2) : join.inl _ _ ≫ g i = yonedaEquiv.symm w := by
    simp [g, join.inl_comp_stdSimplexIso_zero_zero_hom_assoc]
  have hinr (i : Fin 2) : join.inr _ _ ≫ g i = boundary.ι i ≫ p := by
    rw [← Equiv.symm_apply_apply yonedaEquiv (boundary.ι i ≫ p), yonedaEquiv_comp]
    simp [g, join.inr_comp_stdSimplexIso_zero_zero_hom_assoc, -yonedaEquiv_symm_zero]
  obtain ⟨F, hF⟩ := join.exists_map_id_boundary_ι_comp_eq Δ[0] g ((hinl 0).trans (hinl 1).symm)
  have hp : join.inr _ _ ≫ F = p := boundary.hom_ext fun i ↦ by
    rw [← join.inr_map_assoc (𝟙 Δ[0]), hF, hinr]
  have hw : join.inl _ _ ≫ F = yonedaEquiv.symm w := by
    rw [← hinl 0, ← hF, join.inl_map_assoc, Category.id_comp]
  exact ⟨objEquiv.symm ⟨F, hp⟩, by simp [hw, yonedaEquiv_const], fun i ↦ by simp [leg_edge, hF, g]⟩

/-- Two `2`-simplices with a common first edge `e`, whose last vertices are the two points of `p`,
glue to a map `Δ[1] ⋆ ∂Δ[1] ⟶ C` extending `p`, with the given faces. -/
private lemma exists_join_map_of_compStruct {x x' : (slice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x'))
    (h : ∀ i : Fin 2, Edge.CompStruct e (leg x' (yonedaEquiv (boundary.ι i)))
      (leg x (yonedaEquiv (boundary.ι i)))) :
    ∃ F : join Δ[1] ∂Δ[1] ⟶ C, join.inr _ _ ≫ F = p ∧
      join.inl _ _ ≫ F = yonedaEquiv.symm e.edge ∧ ∀ i j : Fin 2,
        join.map (stdSimplex.δ j) (𝟙 Δ[0]) ≫ join.map (𝟙 Δ[1]) (boundary.ι i) ≫ F =
          (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (C.δ j.castSucc (h i).simplex) := by
  let g (i : Fin 2) : join Δ[1] Δ[0] ⟶ C :=
    (join.stdSimplexIso 1 0).hom ≫ yonedaEquiv.symm (h i).simplex
  have hinl (i : Fin 2) : join.inl _ _ ≫ g i = yonedaEquiv.symm e.edge := by
    rw [← join.δ_last_comp_stdSimplexIso_inv_assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (h i).d₂
  -- The faces of the two `2`-simplices opposite to the vertices of `Δ[1]`.
  have hδ (i : Fin 2) (j : Fin 2) :
      join.map (stdSimplex.δ j) (𝟙 Δ[0]) ≫ g i = (join.stdSimplexIso 0 0).hom ≫
        yonedaEquiv.symm (C.δ j.castSucc (h i).simplex) := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← Iso.inv_comp_eq,
      ← join.δ_castSucc_comp_stdSimplexIso_inv_assoc, Iso.inv_hom_id_assoc]
  have hinr (i : Fin 2) : join.inr _ _ ≫ g i = boundary.ι i ≫ p := by
    rw [← Category.id_comp (join.inr _ _), ← join.inr_map (stdSimplex.δ 0), Category.assoc, hδ,
      ← Equiv.symm_apply_apply yonedaEquiv (boundary.ι i ≫ p), yonedaEquiv_comp]
    simp [join.inr_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (h i).d₀, -yonedaEquiv_symm_zero]
  obtain ⟨F, hF⟩ := join.exists_map_id_boundary_ι_comp_eq Δ[1] g ((hinl 0).trans (hinl 1).symm)
  refine ⟨F, boundary.hom_ext fun i ↦ by rw [← join.inr_map_assoc (𝟙 Δ[1]), hF, hinr], ?_,
    fun i j ↦ by rw [hF, hδ]⟩
  rw [← hinl 0, ← hF, join.inl_map_assoc, Category.id_comp]

/-- An edge `e` between the cone points of two cones `x` and `x'` over two points, together with
`2`-simplices exhibiting the legs of `x` as the composites of `e` with the legs of `x'`, is the
image of an edge from `x` to `x'` of the slice. -/
lemma exists_edge_map_π_eq {x x' : (slice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x'))
    (h : ∀ i : Fin 2, Edge.CompStruct e (leg x' (yonedaEquiv (boundary.ι i)))
      (leg x (yonedaEquiv (boundary.ι i)))) :
    ∃ η : (slice p).Edge x x', η.map (π p) = e := by
  obtain ⟨F, hp, hinl, hδ⟩ := exists_join_map_of_compStruct e h
  -- The faces of the simplex `objEquiv.symm ⟨F, hp⟩` are the cones `x` and `x'`.
  have hface (j : Fin 2) (y : (slice p) _⦋0⦌)
      (hy : ∀ i : Fin 2,
        C.δ j.castSucc (h i).simplex = (leg y (yonedaEquiv (boundary.ι i))).edge) :
      (slice p).δ j (objEquiv.symm ⟨F, hp⟩) = y :=
    objEquiv.injective (Subtype.ext (join.hom_ext_map_id_boundary_ι fun i ↦ by
      have hy' := map_id_comp_objEquiv y (yonedaEquiv (boundary.ι i))
      rw [Equiv.symm_apply_apply] at hy'
      rw [hy', ← hy, objEquiv_δ_coe, Equiv.apply_symm_apply, ← join.map_id_comp_id_map_assoc,
        hδ]))
  refine ⟨Edge.mk _ (hface 1 x fun i ↦ (h i).d₁) (hface 0 x' fun i ↦ (h i).d₀), Edge.ext ?_⟩
  -- `rw [Edge.mk_edge]` would elaborate the default arguments of `Edge.mk` as goals, so the
  -- underlying simplex of the edge is read off by `change`.
  rw [Edge.map_edge]
  change (π p).app _ (objEquiv.symm ⟨F, hp⟩) = e.edge
  simp [hinl]

end slice

namespace coslice

/-- Two edges with a common target `w` from the two points of `p` are the legs of a cocone under
`p` with cone point `w`. -/
lemma exists_leg_edge_eq (w : C _⦋0⦌)
    (f : ∀ i : Fin 2, C.Edge (p.app _ (yonedaEquiv (boundary.ι i))) w) :
    ∃ x : (coslice p) _⦋0⦌, (π p).app _ x = w ∧
      ∀ i : Fin 2, (leg x (yonedaEquiv (boundary.ι i))).edge = (f i).edge := by
  let g (i : Fin 2) : join Δ[0] Δ[0] ⟶ C :=
    (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (f i).edge
  have hinr (i : Fin 2) : join.inr _ _ ≫ g i = yonedaEquiv.symm w := by
    simp [g, join.inr_comp_stdSimplexIso_zero_zero_hom_assoc]
  have hinl (i : Fin 2) : join.inl _ _ ≫ g i = boundary.ι i ≫ p := by
    rw [← Equiv.symm_apply_apply yonedaEquiv (boundary.ι i ≫ p), yonedaEquiv_comp]
    simp [g, join.inl_comp_stdSimplexIso_zero_zero_hom_assoc, -yonedaEquiv_symm_zero]
  obtain ⟨F, hF⟩ := join.exists_map_boundary_ι_id_comp_eq Δ[0] g ((hinr 0).trans (hinr 1).symm)
  have hp : join.inl _ _ ≫ F = p := boundary.hom_ext fun i ↦ by
    rw [← join.inl_map_assoc (boundary.ι i) (𝟙 Δ[0]), hF, hinl]
  have hw : join.inr _ _ ≫ F = yonedaEquiv.symm w := by
    rw [← hinr 0, ← hF, join.inr_map_assoc, Category.id_comp]
  exact ⟨objEquiv.symm ⟨F, hp⟩, by simp [hw, yonedaEquiv_const], fun i ↦ by simp [leg_edge, hF, g]⟩

/-- Two `2`-simplices with a common last edge `e`, whose first vertices are the two points of `p`,
glue to a map `∂Δ[1] ⋆ Δ[1] ⟶ C` extending `p`, with the given faces. -/
private lemma exists_join_map_of_compStruct {x x' : (coslice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x'))
    (h : ∀ i : Fin 2, Edge.CompStruct (leg x (yonedaEquiv (boundary.ι i))) e
      (leg x' (yonedaEquiv (boundary.ι i)))) :
    ∃ F : join ∂Δ[1] Δ[1] ⟶ C, join.inl _ _ ≫ F = p ∧
      join.inr _ _ ≫ F = yonedaEquiv.symm e.edge ∧ ∀ i j : Fin 2,
        join.map (𝟙 Δ[0]) (stdSimplex.δ j) ≫ join.map (boundary.ι i) (𝟙 Δ[1]) ≫ F =
          (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (C.δ j.succ (h i).simplex) := by
  let g (i : Fin 2) : join Δ[0] Δ[1] ⟶ C :=
    (join.coneIso 1).hom ≫ yonedaEquiv.symm (h i).simplex
  have hinr (i : Fin 2) : join.inr _ _ ≫ g i = yonedaEquiv.symm e.edge := by
    rw [join.inr_comp_coneIso_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (h i).d₀
  -- The faces of the two `2`-simplices opposite to the vertices of `Δ[1]`.
  have hδ (i : Fin 2) (j : Fin 2) :
      join.map (𝟙 Δ[0]) (stdSimplex.δ j) ≫ g i = (join.stdSimplexIso 0 0).hom ≫
        yonedaEquiv.symm (C.δ j.succ (h i).simplex) := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← join.coneIso_zero, ← Iso.inv_comp_eq,
      ← join.δ_succ_comp_coneIso_inv_assoc, Iso.inv_hom_id_assoc]
  have hinl (i : Fin 2) : join.inl _ _ ≫ g i = boundary.ι i ≫ p := by
    rw [← Category.id_comp (join.inl _ _), ← join.inl_map _ (stdSimplex.δ 1), Category.assoc, hδ,
      ← Equiv.symm_apply_apply yonedaEquiv (boundary.ι i ≫ p), yonedaEquiv_comp]
    simp [join.inl_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (h i).d₂, -yonedaEquiv_symm_zero]
  obtain ⟨F, hF⟩ := join.exists_map_boundary_ι_id_comp_eq Δ[1] g ((hinr 0).trans (hinr 1).symm)
  refine ⟨F, boundary.hom_ext fun i ↦ by
      rw [← join.inl_map_assoc (boundary.ι i) (𝟙 Δ[1]), hF, hinl], ?_,
    fun i j ↦ by rw [hF, hδ]⟩
  rw [← hinr 0, ← hF, join.inr_map_assoc, Category.id_comp]

/-- An edge `e` between the cone points of two cocones `x` and `x'` under two points, together with
`2`-simplices exhibiting the legs of `x'` as the composites of the legs of `x` with `e`, is the
image of an edge from `x` to `x'` of the coslice. -/
lemma exists_edge_map_π_eq {x x' : (coslice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x'))
    (h : ∀ i : Fin 2, Edge.CompStruct (leg x (yonedaEquiv (boundary.ι i))) e
      (leg x' (yonedaEquiv (boundary.ι i)))) :
    ∃ η : (coslice p).Edge x x', η.map (π p) = e := by
  obtain ⟨F, hp, hinr, hδ⟩ := exists_join_map_of_compStruct e h
  -- The faces of the simplex `objEquiv.symm ⟨F, hp⟩` are the cocones `x` and `x'`.
  have hface (j : Fin 2) (y : (coslice p) _⦋0⦌)
      (hy : ∀ i : Fin 2, C.δ j.succ (h i).simplex = (leg y (yonedaEquiv (boundary.ι i))).edge) :
      (coslice p).δ j (objEquiv.symm ⟨F, hp⟩) = y :=
    objEquiv.injective (Subtype.ext (join.hom_ext_map_boundary_ι_id fun i ↦ by
      have hy' := map_id_comp_objEquiv y (yonedaEquiv (boundary.ι i))
      rw [Equiv.symm_apply_apply] at hy'
      rw [hy', ← hy, objEquiv_δ_coe, Equiv.apply_symm_apply, join.map_id_comp_id_map_assoc,
        hδ]))
  refine ⟨Edge.mk _ (hface 1 x fun i ↦ (h i).d₂) (hface 0 x' fun i ↦ (h i).d₁), Edge.ext ?_⟩
  -- `rw [Edge.mk_edge]` would elaborate the default arguments of `Edge.mk` as goals, so the
  -- underlying simplex of the edge is read off by `change`.
  rw [Edge.map_edge]
  change (π p).app _ (objEquiv.symm ⟨F, hp⟩) = e.edge
  simp [hinr]

end coslice

end Gluing

namespace HomotopyCategory

variable [Quasicategory C]

/-- The homotopy category of cones over two terminal vertices of a quasicategory is equivalent to
the homotopy category of the quasicategory. -/
lemma isEquivalence_mapHomotopyCategory_slice_π {x y : C _⦋0⦌} (hx : C.IsTerminalVertex x)
    (hy : C.IsTerminalVertex y) :
    (mapHomotopyCategory (slice.π (boundary.descOne x y))).IsEquivalence :=
  (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨slice (boundary.descOne x y), slice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (slice.π _))
    (slice.rlp_π_descOne hx hy)).isEquivalence_mapHomotopyCategory

/-- The homotopy category of cocones under two initial vertices of a quasicategory is equivalent
to the homotopy category of the quasicategory. -/
lemma isEquivalence_mapHomotopyCategory_coslice_π {x y : C _⦋0⦌} (hx : C.IsInitialVertex x)
    (hy : C.IsInitialVertex y) :
    (mapHomotopyCategory (coslice.π (boundary.descOne x y))).IsEquivalence :=
  (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨coslice (boundary.descOne x y), coslice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (coslice.π _))
    (coslice.rlp_π_descOne hx hy)).isEquivalence_mapHomotopyCategory

end HomotopyCategory

end SSet
