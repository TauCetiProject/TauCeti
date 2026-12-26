/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Basic

/-!
# The bisimplicial set of cartesian grids

Allowing the two dimensions of a cartesian grid to vary independently gives the
bisimplicial set `cartesianBiNerve C E₁ E₂`. The isomorphism `cartesianNerveIsoDiagonal`
exhibits the cartesian nerve as its ordinary diagonal, in the form needed for
`restrictedDiagonalMap`. Restricting a square grid to the compactification bisimplex
retains precisely its rectangular subgrids above the diagonal.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Introduction and Definition 4.26.
-/

public section

open CategoryTheory Opposite

universe u v

namespace TauCeti

variable (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- The bisimplicial set whose `(p, q)`-bisimplices are cartesian grids
`[p] × [q] ⥤ C` with morphisms in `E₁` in the first direction and `E₂` in the second. -/
@[expose]
def cartesianBiNerve : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type (max u v) where
  obj pq := {F : Fin (pq.1.unop.len + 1) × Fin (pq.2.unop.len + 1) ⥤ C //
    IsCartesianGrid E₁ E₂ F}
  map θ := TypeCat.ofHom fun F =>
    ⟨θ.1.unop.toOrderHom.monotone.functor.prod θ.2.unop.toOrderHom.monotone.functor ⋙ F.val,
      F.property.prod_comp θ.1.unop.toOrderHom.monotone θ.2.unop.toOrderHom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cartesian nerve is the diagonal of the bisimplicial set of cartesian grids,
written as maps from the bisimplices `Δ^{n,n}`. -/
def cartesianNerveIsoDiagonal :
    cartesianNerve C E₁ E₂ ≅ bisimplex.op ⋙ yoneda.obj (cartesianBiNerve C E₁ E₂) :=
  (bisimplexOpCompYonedaObjIso (cartesianBiNerve C E₁ E₂)).symm

variable {C E₁ E₂} {n : SimplexCategoryᵒᵖ} {pq pq' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}

@[simp]
lemma cartesianBiNerve_map_apply_coe (θ : pq ⟶ pq')
    (F : (cartesianBiNerve C E₁ E₂).obj pq) :
    ((cartesianBiNerve C E₁ E₂).map θ F).val =
      θ.1.unop.toOrderHom.monotone.functor.prod θ.2.unop.toOrderHom.monotone.functor ⋙ F.val :=
  (rfl)

lemma cartesianNerveIsoDiagonal_hom_app_apply (F : (cartesianNerve C E₁ E₂).obj n) :
    (cartesianNerveIsoDiagonal C E₁ E₂).hom.app n F =
      (bisimplexHomEquiv (cartesianBiNerve C E₁ E₂) n.unop).symm F :=
  bisimplexOpCompYonedaObjIso_inv_app_apply (cartesianBiNerve C E₁ E₂) (n := n) F

@[simp]
lemma cartesianNerveIsoDiagonal_inv_app_apply
    (τ : bisimplex.obj n.unop ⟶ cartesianBiNerve C E₁ E₂) :
    (cartesianNerveIsoDiagonal C E₁ E₂).inv.app n τ =
      τ.app (n, n) (bisimplex.objEquiv.symm (𝟙 n.unop, 𝟙 n.unop)) :=
  (bisimplexOpCompYonedaObjIso_hom_app_apply _ τ).trans (bisimplexHomEquiv_apply _ _ τ)

/-- The map represented by a grid evaluates a pair of monotone maps by reindexing
independently along the two coordinates. -/
@[simp]
lemma cartesianNerveIsoDiagonal_hom_app_app_coe (F : (cartesianNerve C E₁ E₂).obj n)
    (x : (bisimplex.{max u v}.obj n.unop).obj pq) :
    (((cartesianNerveIsoDiagonal C E₁ E₂).hom.app n F).app pq x).val =
      (bisimplex.objEquiv x).1.toOrderHom.monotone.functor.prod
        (bisimplex.objEquiv x).2.toOrderHom.monotone.functor ⋙ F.val := by
  rw [cartesianNerveIsoDiagonal_hom_app_apply]
  exact congrArg Subtype.val (bisimplexHomEquiv_symm_apply_app (cartesianBiNerve C E₁ E₂)
    n.unop F pq x)

/-- The restricted diagonal retains the subgrids for which every first coordinate
is at most every second coordinate. -/
lemma cartesianNerveIsoDiagonal_restrictedDiagonalMap_app_app_coe
    (F : (cartesianNerve C E₁ E₂).obj n)
    (x : (compactificationBisimplex.{max u v}.obj n.unop).obj pq) :
    ((((cartesianNerveIsoDiagonal C E₁ E₂).hom ≫ restrictedDiagonalMap _).app n F).app pq x).val =
      (compactificationBisimplex.objEquiv x).val.1.toOrderHom.monotone.functor.prod
        (compactificationBisimplex.objEquiv x).val.2.toOrderHom.monotone.functor ⋙ F.val := by
  rw [NatTrans.comp_app, types_comp_apply, restrictedDiagonalMap_app_apply,
    NatTrans.comp_app, types_comp_apply, cartesianNerveIsoDiagonal_hom_app_app_coe,
    bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app]

end TauCeti
