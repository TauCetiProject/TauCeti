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

An edge of cones is compatible with the legs up to a given `2`-simplex, so the legs at `k` form a
commutative triangle with any morphism in the homotopy category of the slice
(`SSet.slice.mapHomotopyCategory_map_comp_homMk_leg`,
`SSet.coslice.homMk_leg_comp_mapHomotopyCategory_map`).

If `K` is a point, then the leg determines the cone, so that any edge into the point of the diagram
is the leg of a cone (`SSet.slice.exists_leg_edge_eq_of_vertex`), and a `2`-simplex on the legs of
two cones is an edge between them (`SSet.slice.exists_edge_map_π_eq_of_vertex`). Dually for cocones
(`SSet.coslice.exists_leg_edge_eq_of_vertex`, `SSet.coslice.exists_edge_map_π_eq_of_vertex`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {K C : SSet.{u}} {p : K ⟶ C}

/-! ### Edges and triangles as maps out of joins -/

section Triangle

variable {a b c : C _⦋0⦌} {e : C.Edge a b} {f : C.Edge b c} {g : C.Edge a c}

/-- A `2`-simplex with edges `e`, `f` and `g ∼ e ≫ f` is a map `Δ[1] ⋆ Δ[0] ⟶ C` which is `e` on
`Δ[1]`, and whose restrictions to the cones on the two vertices of `Δ[1]` are `g` and `f`. -/
lemma Edge.CompStruct.exists_join_map_left (h : Edge.CompStruct e f g) :
    ∃ F : join Δ[1] Δ[0] ⟶ C, join.inl _ _ ≫ F = yonedaEquiv.symm e.edge ∧
      join.inr _ _ ≫ F = yonedaEquiv.symm c ∧
      join.map (stdSimplex.δ 1) (𝟙 _) ≫ F =
        (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm g.edge ∧
      join.map (stdSimplex.δ 0) (𝟙 _) ≫ F =
        (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f.edge := by
  have hδ (j : Fin 2) : join.map (stdSimplex.δ j) (𝟙 Δ[0]) ≫ (join.stdSimplexIso 1 0).hom ≫
      yonedaEquiv.symm h.simplex =
        (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (C.δ j.castSucc h.simplex) := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← Iso.inv_comp_eq,
      ← join.δ_castSucc_comp_stdSimplexIso_inv_assoc, Iso.inv_hom_id_assoc]
  have h₀ := (hδ 0).trans (congrArg (_ ≫ yonedaEquiv.symm ·) h.d₀)
  refine ⟨(join.stdSimplexIso 1 0).hom ≫ yonedaEquiv.symm h.simplex, ?_, ?_,
    (hδ 1).trans (congrArg (_ ≫ yonedaEquiv.symm ·) h.d₁), h₀⟩
  · rw [← join.δ_last_comp_stdSimplexIso_inv_assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ h.d₂
  · rw [← Category.id_comp (join.inr _ _), ← join.inr_map (stdSimplex.δ 0), Category.assoc, h₀,
      join.inr_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      f.tgt_eq]

/-- A `2`-simplex with edges `e`, `f` and `g ∼ e ≫ f` is a map `Δ[0] ⋆ Δ[1] ⟶ C` which is `f` on
`Δ[1]`, and whose restrictions to the cones on the two vertices of `Δ[1]` are `e` and `g`. -/
lemma Edge.CompStruct.exists_join_map_right (h : Edge.CompStruct e f g) :
    ∃ F : join Δ[0] Δ[1] ⟶ C, join.inr _ _ ≫ F = yonedaEquiv.symm f.edge ∧
      join.inl _ _ ≫ F = yonedaEquiv.symm a ∧
      join.map (𝟙 _) (stdSimplex.δ 1) ≫ F =
        (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm e.edge ∧
      join.map (𝟙 _) (stdSimplex.δ 0) ≫ F =
        (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm g.edge := by
  have hδ (j : Fin 2) : join.map (𝟙 Δ[0]) (stdSimplex.δ j) ≫ (join.coneIso 1).hom ≫
      yonedaEquiv.symm h.simplex =
        (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (C.δ j.succ h.simplex) := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← join.coneIso_zero, ← Iso.inv_comp_eq,
      ← join.δ_succ_comp_coneIso_inv_assoc, Iso.inv_hom_id_assoc]
  have h₁ := (hδ 1).trans (congrArg (_ ≫ yonedaEquiv.symm ·) h.d₂)
  refine ⟨(join.coneIso 1).hom ≫ yonedaEquiv.symm h.simplex, ?_, ?_, h₁,
    (hδ 0).trans (congrArg (_ ≫ yonedaEquiv.symm ·) h.d₁)⟩
  · rw [join.inr_comp_coneIso_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ h.d₀
  · rw [← Category.id_comp (join.inl _ _), ← join.inl_map _ (stdSimplex.δ 1), Category.assoc, h₁,
      join.inl_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      e.src_eq]

end Triangle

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
lemma exists_leg_edge_eq_of_vertex {w : C _⦋0⦌} (f : C.Edge w (p.app _ k)) :
    ∃ x : (slice p) _⦋0⦌, (π p).app _ x = w ∧ (leg x k).edge = f.edge := by
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp : join.inr _ _ ≫ (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f.edge = p := by
    rw [join.inr_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      f.tgt_eq, ← yonedaEquiv_symm_comp, hk, Category.id_comp]
  refine ⟨objEquiv.symm ⟨_, hp⟩, ?_, ?_⟩
  · rw [π_app, Equiv.apply_symm_apply, join.inl_comp_stdSimplexIso_zero_zero_hom_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq, Equiv.apply_symm_apply]
  · rw [leg_edge, Equiv.apply_symm_apply, hk, join.map_id, Category.id_comp,
      Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- An edge `e` between the cone points of two cones `x` and `x'` over a point, together with a
`2`-simplex exhibiting the leg of `x` as the composite of `e` with the leg of `x'`, is the image of
an edge from `x` to `x'` of the slice. -/
lemma exists_edge_map_π_eq_of_vertex {x x' : (slice p) _⦋0⦌}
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
lemma exists_leg_edge_eq_of_vertex {w : C _⦋0⦌} (f : C.Edge (p.app _ k) w) :
    ∃ x : (coslice p) _⦋0⦌, (π p).app _ x = w ∧ (leg x k).edge = f.edge := by
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp : join.inl _ _ ≫ (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f.edge = p := by
    rw [join.inl_comp_stdSimplexIso_zero_zero_hom_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      f.src_eq, ← yonedaEquiv_symm_comp, hk, Category.id_comp]
  refine ⟨objEquiv.symm ⟨_, hp⟩, ?_, ?_⟩
  · rw [π_app, Equiv.apply_symm_apply, join.inr_comp_stdSimplexIso_zero_zero_hom_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq, Equiv.apply_symm_apply]
  · rw [leg_edge, Equiv.apply_symm_apply, hk, join.map_id, Category.id_comp,
      Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- An edge `e` between the cone points of two cocones `x` and `x'` under a point, together with a
`2`-simplex exhibiting the leg of `x'` as the composite of the leg of `x` with `e`, is the image of
an edge from `x` to `x'` of the coslice. -/
lemma exists_edge_map_π_eq_of_vertex {x x' : (coslice p) _⦋0⦌}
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

end Vertex

end coslice

end SSet
