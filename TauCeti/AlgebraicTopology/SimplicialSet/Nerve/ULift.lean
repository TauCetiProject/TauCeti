/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift

/-!
# Universe lifts of nerves

The nerve of `AsSmall.{w} C` is canonically isomorphic to the universe lift
`SSet.uliftFunctor.obj (nerve C)` (`CategoryTheory.nerve.asSmallIso`).

## Main declarations

* `CategoryTheory.nerve.asSmallIso`: isomorphism
  `nerve (AsSmall.{w} C) ≅ SSet.uliftFunctor.{w, max u v}.obj (nerve C)`.
* `CategoryTheory.nerve.asSmallIso_hom_app`, `CategoryTheory.nerve.asSmallIso_inv_app`,
  `CategoryTheory.nerve.asSmallIso_inv_app_ulift_nerveEquiv_symm`: action on simplices and
  `0`-simplices.
* `CategoryTheory.nerve.asSmallZeroIso`: the isomorphism `nerve (AsSmall.{0} C) ≅ nerve C`, for the
  universe lift that does not change the universe of the nerve.
* `CategoryTheory.nerve.asSmallIso_hom_naturality`: the isomorphism is natural in functors.
-/

public section

open CategoryTheory Opposite Simplicial

universe w v u

namespace CategoryTheory.nerve

/-- The nerve of `AsSmall.{w} C` is isomorphic to the universe lift of `nerve C`. -/
def asSmallIso (C : Type u) [Category.{v} C] :
    nerve (AsSmall.{w} C) ≅ SSet.uliftFunctor.{w, max u v}.obj (nerve C) where
  hom := { app m := ↾fun s ↦ ULift.up ((AsSmall.down.mapComposableArrows m.unop.len).obj s) }
  inv := { app m := ↾fun s ↦ (AsSmall.up.mapComposableArrows m.unop.len).obj s.down }

@[simp] lemma asSmallIso_hom_app {C : Type u} [Category.{v} C] {n : ℕ}
    (s : (nerve (AsSmall.{w} C)) _⦋n⦌) :
    (asSmallIso.{w} C).hom.app (op ⦋n⦌) s =
      (nerve C).uliftFunctorObjEquiv (op ⦋n⦌)
        (objEquiv.symm ((AsSmall.down.mapComposableArrows n).obj (objEquiv s))) := by
  rw [objEquiv_eq, objEquiv_symm_eq]
  exact ULift.ext ((nerve C).uliftFunctorObjEquiv_down _ _).symm

@[simp] lemma asSmallIso_inv_app {C : Type u} [Category.{v} C] {n : ℕ}
    (s : (SSet.uliftFunctor.{w, max u v}.obj (nerve C)) _⦋n⦌) :
    (asSmallIso.{w} C).inv.app (op ⦋n⦌) s =
      objEquiv.symm ((AsSmall.up.mapComposableArrows n).obj
        (objEquiv (((nerve C).uliftFunctorObjEquiv (op ⦋n⦌)).symm s))) := by
  rw [SSet.uliftFunctorObjEquiv_symm_eq_down, objEquiv_eq, objEquiv_symm_eq]
  -- Unfolds `asSmallIso.inv` (`TypeCat.ofHom_apply`) to
  -- `(AsSmall.up.mapComposableArrows n).obj s.down`.
  rfl

-- Not `@[simp]`: `asSmallIso_inv_app` already simplifies the LHS (`simpNF`).
lemma asSmallIso_inv_app_ulift_nerveEquiv_symm (C : Type u) [Category.{v} C] (X : C) :
    (asSmallIso.{w} C).inv.app (op ⦋0⦌)
        ((nerve C).uliftFunctorObjEquiv (op ⦋0⦌) (nerveEquiv.symm X)) =
      nerveEquiv.symm ((AsSmall.up : C ⥤ AsSmall.{w} C).obj X) := by
  rw [← objEquiv_symm_eq (nerveEquiv.symm X), asSmallIso_inv_app, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Functor.mapComposableArrows_obj_nerveEquiv_symm, objEquiv_symm_eq]

/-- The category `AsSmall.{0} C` has its objects and its morphisms in the universe of `nerve C`, and
its nerve is isomorphic to `nerve C`. -/
def asSmallZeroIso (C : Type u) [Category.{v} C] : nerve (AsSmall.{0} C) ≅ nerve C :=
  asSmallIso.{0} C ≪≫ SSet.uliftFunctorTrivial.{max u v, 0}.app (nerve C)

/-- The isomorphism `nerve (AsSmall.{0} C) ≅ nerve C` applies `AsSmall.down` to strings. -/
@[simp]
lemma objEquiv_asSmallZeroIso_hom_app {C : Type u} [Category.{v} C] {n : ℕ}
    (s : (nerve (AsSmall.{0} C)) _⦋n⦌) :
    objEquiv ((asSmallZeroIso C).hom.app (op ⦋n⦌) s) =
      (AsSmall.down.mapComposableArrows n).obj (objEquiv s) := by
  rw [asSmallZeroIso, Iso.trans_hom, NatTrans.comp_app_apply, Iso.app_hom, asSmallIso_hom_app]
  refine (congrArg objEquiv (SSet.uliftFunctorTrivial_hom_app_app_apply _ _ _)).trans ?_
  rw [SSet.uliftFunctorObjEquiv_down, Equiv.apply_symm_apply]

/-- The isomorphism `nerve (AsSmall.{0} C) ≅ nerve C` sends the edge of a morphism `g` to the edge
of `AsSmall.down.map g`. -/
lemma edgeMk_map_asSmallZeroIso_hom_edge {C : Type u} [Category.{v} C] {X Y : AsSmall.{0} C}
    (g : X ⟶ Y) :
    ((edgeMk g).map (asSmallZeroIso C).hom).edge = (edgeMk (AsSmall.down.map g)).edge := by
  refine objEquiv.injective ((objEquiv_asSmallZeroIso_hom_app _).trans ?_)
  rw [objEquiv_eq, objEquiv_eq]
  exact AsSmall.down.mapComposableArrows_obj_mk₁ g

/-- The inverse of `nerve (AsSmall.{0} C) ≅ nerve C` applies `AsSmall.up` to strings. -/
@[simp]
lemma objEquiv_asSmallZeroIso_inv_app {C : Type u} [Category.{v} C] {n : ℕ}
    (s : (nerve C) _⦋n⦌) :
    objEquiv ((asSmallZeroIso C).inv.app (op ⦋n⦌) s) =
      ((AsSmall.up : C ⥤ AsSmall.{0} C).mapComposableArrows n).obj (objEquiv s) := by
  obtain ⟨t, rfl⟩ := (((asSmallZeroIso C).app (op ⦋n⦌)).toEquiv.surjective s)
  rw [Iso.toEquiv_fun, Iso.app_hom, ← NatTrans.comp_app_apply, Iso.hom_inv_id,
    objEquiv_asSmallZeroIso_hom_app]
  -- `AsSmall.down ⋙ AsSmall.up` is the identity functor, by definition.
  rfl

/-- The isomorphism `nerve (AsSmall C) ≅ uliftFunctor.obj (nerve C)` is natural in `C`: it
intertwines the nerve of the functor `AsSmall C ⥤ AsSmall D` given by `F : C ⥤ D` with the universe
lift of the nerve of `F`. -/
@[reassoc]
lemma asSmallIso_hom_naturality {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    nerveMap (AsSmall.down.{v, u, w} ⋙ F ⋙ AsSmall.up.{v, u, w}) ≫ (asSmallIso.{w} D).hom =
      (asSmallIso.{w} C).hom ≫ SSet.uliftFunctor.{w}.map (nerveMap F) := by
  -- Both sides send a string `s` to the string `s ⋙ AsSmall.down ⋙ F`, wrapped in `ULift`.
  rfl

end CategoryTheory.nerve
