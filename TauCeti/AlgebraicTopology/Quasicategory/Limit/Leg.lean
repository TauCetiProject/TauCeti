/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Legs of cones and cocones

Let `p : K ⟶ C` be a map of simplicial sets and `k` a vertex of `K`. A cone `x` over `p`, that is,
a vertex of the slice `SSet.slice p`, has a leg `SSet.slice.leg x k` from its cone point to `p k`,
the restriction of `x` along `Δ[0] ⋆ Δ[0] ⟶ Δ[0] ⋆ K`. Dually a cocone `z` under `p` has a leg
`SSet.coslice.leg z k` from `p k` to its cone point.

For an edge `e : k ⟶ k'` of `K`, the leg of a cone at `k` and the image of `e` compose to the leg
at `k'` (`SSet.slice.legMapCompStruct`). Dually the image of `e` and the leg of a cocone at `k'`
compose to the leg at `k` (`SSet.coslice.legMapCompStruct`).

An edge of cones is compatible with the legs up to a given `2`-simplex, so the legs at `k` form a
commutative triangle with any morphism in the homotopy category of the slice
(`SSet.slice.mapHomotopyCategory_map_comp_homMk_leg`,
`SSet.coslice.homMk_leg_comp_mapHomotopyCategory_map`).

If `K` is a point, then the leg determines the cone, so that any edge into the point of the diagram
is the leg of a cone (`SSet.Edge.exists_slice_leg_edge_eq_of_vertex`), and an edge between the cone
points of two cones lifts to an edge between the cones as soon as some `2`-simplex exhibits it as
compatible with the legs (`SSet.Edge.exists_slice_edge_map_π_eq_of_vertex`). So for a quasicategory
every object over `p k` in the homotopy category is the leg of a cone
(`CategoryTheory.Over.exists_eq_mk_homMk_slice_leg`), and every morphism over `p k` between legs
comes from the homotopy category of the slice
(`CategoryTheory.Over.Hom.exists_map_slice_π_eq_left`). Dually for cocones
(`SSet.Edge.exists_coslice_leg_edge_eq_of_vertex`,
`SSet.Edge.exists_coslice_edge_map_π_eq_of_vertex`,
`CategoryTheory.Under.exists_eq_mk_homMk_coslice_leg`,
`CategoryTheory.Under.Hom.exists_map_coslice_π_eq_right`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {K C : SSet.{u}} {p : K ⟶ C}

/-! ### Legs of cones -/

namespace slice

/-- The leg at the vertex `k` of a cone `x` over `p : K ⟶ C`, from the cone point to `p k`. -/
noncomputable def leg (x : (slice p) _⦋0⦌) (k : K _⦋0⦌) :
    C.Edge ((slice.π p).app _ x) (p.app _ k) :=
  Edge.mk (yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 _) (yonedaEquiv.symm k) ≫
      (slice.objEquiv x).val))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_one_comp_stdSimplexIso_inv,
      join.inl_map_assoc, Category.id_comp, slice.π_app])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv,
      join.inr_map_assoc, (slice.objEquiv x).property, yonedaEquiv_comp,
      Equiv.apply_symm_apply])

/-- The simplex underlying `SSet.slice.leg`. -/
lemma leg_edge (x : (slice p) _⦋0⦌) (k : K _⦋0⦌) : (leg x k).edge =
    yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 _) (yonedaEquiv.symm k) ≫
      (slice.objEquiv x).val) :=
  (rfl)

/-- The restriction of a cone to a vertex is determined by the leg at this vertex. -/
lemma map_id_comp_objEquiv (x : (slice p) _⦋0⦌) (k : K _⦋0⦌) :
    join.map (𝟙 _) (yonedaEquiv.symm k) ≫ (slice.objEquiv x).val =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (leg x k).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

private lemma δ_legCompStruct_aux (σ : (slice p) _⦋1⦌) (k : K _⦋0⦌) (i : Fin 2) :
    C.δ i.castSucc (yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm k) ≫ (slice.objEquiv σ).val)) =
    (leg ((slice p).δ i σ) k).edge := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_castSucc_comp_stdSimplexIso_inv_assoc, leg_edge]
  rw [slice.objEquiv_δ_coe, ← join.map_comp_assoc, ← join.map_comp_assoc]
  simp only [Category.id_comp, Category.comp_id]

/-- The legs of two cones at a vertex form a triangle with an edge between the cones. -/
noncomputable def legCompStruct {x x' : (slice p) _⦋0⦌} (η : (slice p).Edge x x') (k : K _⦋0⦌) :
    Edge.CompStruct (η.map (slice.π p)) (leg x' k) (leg x k) :=
  Edge.CompStruct.mk (yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm k) ≫ (slice.objEquiv η.edge).val))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg yonedaEquiv (join.δ_last_comp_stdSimplexIso_inv_assoc 1 _)).trans ?_
      rw [join.inl_map_assoc, Category.id_comp, Edge.map_edge, slice.π_app])
    ((δ_legCompStruct_aux η.edge k 0).trans (by rw [η.tgt_eq]))
    ((δ_legCompStruct_aux η.edge k 1).trans (by rw [η.src_eq]))

/-- The leg of a cone at `k` and the image of an edge `k ⟶ k'` of the diagram compose to the leg at
`k'`. -/
noncomputable def legMapCompStruct (d : (slice p) _⦋0⦌)
    {k k' : K _⦋0⦌} (e : K.Edge k k') :
    Edge.CompStruct (slice.leg d k) (e.map p) (slice.leg d k') :=
  have key (i : Fin 2) : C.δ i.succ (yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm e.edge) ≫ (slice.objEquiv d).val)) =
      (slice.leg d (K.δ i e.edge)).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_succ_comp_coneIso_inv_assoc, slice.leg_edge,
      join.coneIso_zero, ← join.map_comp_assoc, Category.id_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm]
  Edge.CompStruct.mk (yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm e.edge) ≫ (slice.objEquiv d).val))
    ((key 1).trans (by rw [e.src_eq]))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_zero_comp_coneIso_inv_assoc,
        join.inr_map_assoc, (slice.objEquiv d).property, yonedaEquiv_comp, Equiv.apply_symm_apply,
        Edge.map_edge])
    ((key 0).trans (by rw [e.tgt_eq]))

/-- The simplex underlying `SSet.slice.legMapCompStruct`. -/
lemma legMapCompStruct_simplex (d : (slice p) _⦋0⦌) {k k' : K _⦋0⦌} (e : K.Edge k k') :
    (legMapCompStruct d e).simplex = yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm e.edge) ≫ (slice.objEquiv d).val) :=
  (rfl)

/-- A morphism of cones is compatible with the legs. -/
@[reassoc]
lemma mapHomotopyCategory_map_comp_homMk_leg {x x' : (slice p) _⦋0⦌}
    (φ : mk x ⟶ mk x') (k : K _⦋0⦌) :
    (mapHomotopyCategory (slice.π p)).map φ ≫ homMk (leg x' k) = homMk (leg x k) := by
  -- The statement for arbitrary objects, to argue by induction on morphisms.
  suffices ∀ {a b : (slice p).HomotopyCategory} (φ : a ⟶ b),
      (mapHomotopyCategory (slice.π p)).map φ ≫ homMk (leg (HomotopyCategory.objEquiv b) k) =
        homMk (leg (HomotopyCategory.objEquiv a) k) from this φ
  intro a b φ
  induction φ with
  | homMk η => exact homMk_comp_homMk (legCompStruct η k)
  | comp f g hf hg =>
    exact (congrArg (· ≫ _) (Functor.map_comp _ f g)).trans
      ((Category.assoc _ _ _).trans ((congrArg _ hg).trans hf))

section Vertex

variable {p : Δ[0] ⟶ C} {k : Δ[0] _⦋0⦌}

/-- An edge `w ⟶ p k` to the point of a diagram `p : Δ[0] ⟶ C` is the leg of a cone over `p` with
cone point `w`. -/
lemma _root_.SSet.Edge.exists_slice_leg_edge_eq_of_vertex {w : C _⦋0⦌} (f : C.Edge w (p.app _ k)) :
    ∃ x : (slice p) _⦋0⦌, (π p).app _ x = w ∧ (leg x k).edge = f.edge := by
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  let τ := (join.coneEdgeEquiv _ _).symm f
  have hp : join.inr _ _ ≫ τ.val = p := by
    rw [τ.property.2, ← yonedaEquiv_symm_zero, ← yonedaEquiv_symm_comp, hk, Category.id_comp]
  refine ⟨objEquiv.symm ⟨τ.val, hp⟩, ?_, ?_⟩
  · rw [π_app, Equiv.apply_symm_apply, τ.property.1, yonedaEquiv_const]
  · rw [leg_edge, Equiv.apply_symm_apply, hk, join.map_id, Category.id_comp,
      ← join.coneEdgeEquiv_apply_edge, Equiv.apply_symm_apply]

/-- An edge `e` between the cone points of two cones `x` and `x'` over a point is the image of an
edge from `x` to `x'` of the slice, if some `2`-simplex exhibits the leg of `x` as the composite of
`e` with the leg of `x'`. -/
lemma _root_.SSet.Edge.exists_slice_edge_map_π_eq_of_vertex {x x' : (slice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x')) (h : Edge.CompStruct e (leg x' k) (leg x k)) :
    ∃ η : (slice p).Edge x x', η.map (π p) = e := by
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨F, hinl, hinr, h₁, h₀⟩ := h.exists_join_map_left
  have hp : join.inr _ _ ≫ F = p := by rw [hinr, ← yonedaEquiv_symm_comp, hk, Category.id_comp]
  have hface (j : Fin 2) (y : (slice p) _⦋0⦌) (hy : join.map (stdSimplex.δ j) (𝟙 _) ≫ F =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (leg y k).edge) :
      (slice p).δ j (objEquiv.symm ⟨F, hp⟩) = y :=
    objEquiv.injective (Subtype.ext (by
      rw [objEquiv_δ_coe, Equiv.apply_symm_apply, hy, ← map_id_comp_objEquiv, hk, join.map_id,
        Category.id_comp]))
  refine ⟨Edge.mk _ (hface 1 x h₁) (hface 0 x' h₀), Edge.ext ?_⟩
  -- `rw [Edge.mk_edge]` would elaborate the default arguments of `Edge.mk` as goals, so the
  -- underlying simplex of the edge is read off by `change`.
  rw [Edge.map_edge]
  change (π p).app _ (objEquiv.symm ⟨F, hp⟩) = e.edge
  simp [hinl]

/-- An object over the class of `p k` in the homotopy category is given by the leg of a cone over
the diagram `p` on a point. -/
lemma _root_.CategoryTheory.Over.exists_eq_mk_homMk_slice_leg [Quasicategory C]
    (X : Over (HomotopyCategory.mk (p.app _ k))) :
    ∃ x : (slice p) _⦋0⦌, X = Over.mk (homMk (leg x k)) := by
  obtain ⟨W, b, rfl⟩ := Over.mk_surjective X
  induction W with | mk w
  obtain ⟨f, rfl⟩ := homMk_surjective (x := w) (y := p.app _ k) b
  obtain ⟨x, rfl, hx⟩ := f.exists_slice_leg_edge_eq_of_vertex
  exact ⟨x, by rw [Edge.ext hx]⟩

/-- A morphism over the class of `p k` in the homotopy category is the image of a morphism of the
homotopy category of the slice over `p`. -/
lemma _root_.CategoryTheory.Over.Hom.exists_map_slice_π_eq_left [Quasicategory C]
    {x x' : (slice p) _⦋0⦌}
    (a : Over.mk (homMk (leg x k)) ⟶ Over.mk (homMk (leg x' k))) :
    ∃ φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x',
      (mapHomotopyCategory (π p)).map φ = a.left := by
  obtain ⟨α, hα⟩ := homMk_surjective (x := (π p).app _ x) (y := (π p).app _ x') a.left
  obtain ⟨t⟩ := (homMk_comp_homMk_eq_iff α (leg x' k) (leg x k)).1
    ((congrArg (· ≫ _) hα).trans (Over.w a))
  obtain ⟨η, rfl⟩ := α.exists_slice_edge_map_π_eq_of_vertex t
  exact ⟨homMk η, (mapHomotopyCategory_map_homMk _ _).trans hα⟩

end Vertex

end slice

namespace coslice

/-- The leg at the vertex `k` of a cocone `z` under `p : K ⟶ C`, from `p k` to the cone point. -/
noncomputable def leg (z : (coslice p) _⦋0⦌) (k : K _⦋0⦌) :
    C.Edge (p.app _ k) ((coslice.π p).app _ z) :=
  Edge.mk (yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ join.map (yonedaEquiv.symm k) (𝟙 _) ≫
      (coslice.objEquiv z).val))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_one_comp_stdSimplexIso_inv,
      join.inl_map_assoc, (coslice.objEquiv z).property, yonedaEquiv_comp,
      Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv,
      join.inr_map_assoc, Category.id_comp, coslice.π_app])

/-- The simplex underlying `SSet.coslice.leg`. -/
lemma leg_edge (z : (coslice p) _⦋0⦌) (k : K _⦋0⦌) : (leg z k).edge =
    yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ join.map (yonedaEquiv.symm k) (𝟙 _) ≫
      (coslice.objEquiv z).val) :=
  (rfl)

/-- The restriction of a cocone to a vertex is determined by the leg at this vertex. -/
lemma map_id_comp_objEquiv (z : (coslice p) _⦋0⦌) (k : K _⦋0⦌) :
    join.map (yonedaEquiv.symm k) (𝟙 _) ≫ (coslice.objEquiv z).val =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (leg z k).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

private lemma δ_legCompStruct_aux (σ : (coslice p) _⦋1⦌) (k : K _⦋0⦌) (i : Fin 2) :
    C.δ i.succ (yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (yonedaEquiv.symm k) (𝟙 _) ≫ (coslice.objEquiv σ).val)) =
    (leg ((coslice p).δ i σ) k).edge := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_succ_comp_coneIso_inv_assoc, leg_edge,
    join.coneIso_zero]
  rw [coslice.objEquiv_δ_coe, ← join.map_comp_assoc, ← join.map_comp_assoc]
  simp only [Category.id_comp, Category.comp_id]

/-- The legs of two cocones at a vertex form a triangle with an edge between the cocones. -/
noncomputable def legCompStruct {z z' : (coslice p) _⦋0⦌} (η : (coslice p).Edge z z')
    (k : K _⦋0⦌) : Edge.CompStruct (leg z k) (η.map (coslice.π p)) (leg z' k) :=
  Edge.CompStruct.mk (yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (yonedaEquiv.symm k) (𝟙 _) ≫ (coslice.objEquiv η.edge).val))
    ((δ_legCompStruct_aux η.edge k 1).trans (by rw [η.src_eq]))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_zero_comp_coneIso_inv_assoc,
        join.inr_map_assoc, Category.id_comp, Edge.map_edge, coslice.π_app])
    ((δ_legCompStruct_aux η.edge k 0).trans (by rw [η.tgt_eq]))

/-- The image of an edge `k ⟶ k'` of the diagram and the leg of a cocone at `k'` compose to the leg
at `k`. -/
noncomputable def legMapCompStruct (z : (coslice p) _⦋0⦌)
    {k k' : K _⦋0⦌} (e : K.Edge k k') :
    Edge.CompStruct (e.map p) (coslice.leg z k') (coslice.leg z k) :=
  have key (i : Fin 2) : C.δ i.castSucc (yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
      join.map (yonedaEquiv.symm e.edge) (𝟙 _) ≫ (coslice.objEquiv z).val)) =
      (coslice.leg z (K.δ i e.edge)).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_castSucc_comp_stdSimplexIso_inv_assoc,
      coslice.leg_edge, ← join.map_comp_assoc, Category.id_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm]
  Edge.CompStruct.mk (yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
      join.map (yonedaEquiv.symm e.edge) (𝟙 _) ≫ (coslice.objEquiv z).val))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg yonedaEquiv (join.δ_last_comp_stdSimplexIso_inv_assoc 1 _)).trans ?_
      rw [join.inl_map_assoc, (coslice.objEquiv z).property, yonedaEquiv_comp,
        Equiv.apply_symm_apply, Edge.map_edge])
    ((key 0).trans (by rw [e.tgt_eq]))
    ((key 1).trans (by rw [e.src_eq]))

/-- The simplex underlying `SSet.coslice.legMapCompStruct`. -/
lemma legMapCompStruct_simplex (z : (coslice p) _⦋0⦌) {k k' : K _⦋0⦌} (e : K.Edge k k') :
    (legMapCompStruct z e).simplex = yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
      join.map (yonedaEquiv.symm e.edge) (𝟙 _) ≫ (coslice.objEquiv z).val) :=
  (rfl)

/-- A morphism of cocones is compatible with the legs. -/
@[reassoc]
lemma homMk_leg_comp_mapHomotopyCategory_map {z z' : (coslice p) _⦋0⦌}
    (φ : mk z ⟶ mk z') (k : K _⦋0⦌) :
    homMk (leg z k) ≫ (mapHomotopyCategory (coslice.π p)).map φ = homMk (leg z' k) := by
  -- The statement for arbitrary objects, to argue by induction on morphisms.
  suffices ∀ {a b : (coslice p).HomotopyCategory} (φ : a ⟶ b),
      homMk (leg (HomotopyCategory.objEquiv a) k) ≫ (mapHomotopyCategory (coslice.π p)).map φ =
        homMk (leg (HomotopyCategory.objEquiv b) k) from this φ
  intro a b φ
  induction φ with
  | homMk η => exact homMk_comp_homMk (legCompStruct η k)
  | comp f g hf hg =>
    exact (congrArg (homMk _ ≫ ·) (Functor.map_comp _ f g)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans hg))

section Vertex

variable {p : Δ[0] ⟶ C} {k : Δ[0] _⦋0⦌}

/-- An edge `p k ⟶ w` from the point of a diagram `p : Δ[0] ⟶ C` is the leg of a cocone under `p`
with cone point `w`. -/
lemma _root_.SSet.Edge.exists_coslice_leg_edge_eq_of_vertex {w : C _⦋0⦌}
    (f : C.Edge (p.app _ k) w) :
    ∃ x : (coslice p) _⦋0⦌, (π p).app _ x = w ∧ (leg x k).edge = f.edge := by
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  let τ := (join.coneEdgeEquiv _ _).symm f
  have hp : join.inl _ _ ≫ τ.val = p := by
    rw [τ.property.1, ← yonedaEquiv_symm_zero, ← yonedaEquiv_symm_comp, hk, Category.id_comp]
  refine ⟨objEquiv.symm ⟨τ.val, hp⟩, ?_, ?_⟩
  · rw [π_app, Equiv.apply_symm_apply, τ.property.2, yonedaEquiv_const]
  · rw [leg_edge, Equiv.apply_symm_apply, hk, join.map_id, Category.id_comp,
      ← join.coneEdgeEquiv_apply_edge, Equiv.apply_symm_apply]

/-- An edge `e` between the cone points of two cocones `x` and `x'` under a point is the image of an
edge from `x` to `x'` of the coslice, if some `2`-simplex exhibits the leg of `x'` as the composite
of the leg of `x` with `e`. -/
lemma _root_.SSet.Edge.exists_coslice_edge_map_π_eq_of_vertex {x x' : (coslice p) _⦋0⦌}
    (e : C.Edge ((π p).app _ x) ((π p).app _ x')) (h : Edge.CompStruct (leg x k) e (leg x' k)) :
    ∃ η : (coslice p).Edge x x', η.map (π p) = e := by
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨F, hinr, hinl, h₁, h₀⟩ := h.exists_join_map_right
  have hp : join.inl _ _ ≫ F = p := by rw [hinl, ← yonedaEquiv_symm_comp, hk, Category.id_comp]
  have hface (j : Fin 2) (y : (coslice p) _⦋0⦌) (hy : join.map (𝟙 _) (stdSimplex.δ j) ≫ F =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (leg y k).edge) :
      (coslice p).δ j (objEquiv.symm ⟨F, hp⟩) = y :=
    objEquiv.injective (Subtype.ext (by
      rw [objEquiv_δ_coe, Equiv.apply_symm_apply, hy, ← map_id_comp_objEquiv, hk, join.map_id,
        Category.id_comp]))
  refine ⟨Edge.mk _ (hface 1 x h₁) (hface 0 x' h₀), Edge.ext ?_⟩
  -- `rw [Edge.mk_edge]` would elaborate the default arguments of `Edge.mk` as goals, so the
  -- underlying simplex of the edge is read off by `change`.
  rw [Edge.map_edge]
  change (π p).app _ (objEquiv.symm ⟨F, hp⟩) = e.edge
  simp [hinr]

/-- An object under the class of `p k` in the homotopy category is given by the leg of a cocone
under the diagram `p` on a point. -/
lemma _root_.CategoryTheory.Under.exists_eq_mk_homMk_coslice_leg [Quasicategory C]
    (X : Under (HomotopyCategory.mk (p.app _ k))) :
    ∃ x : (coslice p) _⦋0⦌, X = Under.mk (homMk (leg x k)) := by
  obtain ⟨W, b, rfl⟩ := Under.mk_surjective X
  induction W with | mk w
  obtain ⟨f, rfl⟩ := homMk_surjective (x := p.app _ k) (y := w) b
  obtain ⟨x, rfl, hx⟩ := f.exists_coslice_leg_edge_eq_of_vertex
  exact ⟨x, by rw [Edge.ext hx]⟩

/-- A morphism under the class of `p k` in the homotopy category is the image of a morphism of the
homotopy category of the coslice under `p`. -/
lemma _root_.CategoryTheory.Under.Hom.exists_map_coslice_π_eq_right [Quasicategory C]
    {x x' : (coslice p) _⦋0⦌}
    (a : Under.mk (homMk (leg x k)) ⟶ Under.mk (homMk (leg x' k))) :
    ∃ φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x',
      (mapHomotopyCategory (π p)).map φ = a.right := by
  obtain ⟨α, hα⟩ :=
    homMk_surjective (x := (π p).app _ x) (y := (π p).app _ x') a.right
  obtain ⟨t⟩ := (homMk_comp_homMk_eq_iff (leg x k) α (leg x' k)).1
    ((congrArg (homMk _ ≫ ·) hα).trans (Under.w a))
  obtain ⟨η, rfl⟩ := α.exists_coslice_edge_map_π_eq_of_vertex t
  exact ⟨homMk η, (mapHomotopyCategory_map_homMk _ _).trans hα⟩

end Vertex

end coslice

end SSet
