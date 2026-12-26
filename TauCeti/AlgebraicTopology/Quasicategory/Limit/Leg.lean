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

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {K C : SSet.{u}} {p : K ⟶ C}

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
  have h : (slice.objEquiv ((slice p).δ i σ)).val = join.map (stdSimplex.δ i) (𝟙 K) ≫
      (slice.objEquiv σ).val := slice.objEquiv_map_coe (SimplexCategory.δ i).op σ
  rw [h, ← join.map_comp_assoc, ← join.map_comp_assoc]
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
  have h : (coslice.objEquiv ((coslice p).δ i σ)).val = join.map (𝟙 K) (stdSimplex.δ i) ≫
      (coslice.objEquiv σ).val := coslice.objEquiv_map_coe (SimplexCategory.δ i).op σ
  rw [h, ← join.map_comp_assoc, ← join.map_comp_assoc]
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

end coslice

end SSet
