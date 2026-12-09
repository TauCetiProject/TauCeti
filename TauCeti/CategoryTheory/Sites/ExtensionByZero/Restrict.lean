/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import TauCeti.CategoryTheory.Sites.ExtensionByZero.Basic

/-!
# Restricting an extension by zero

Let `J` be a Grothendieck topology on a preordered set `P` with binary infima, such as the open
subsets of a topological space, and let `U : P`. Restriction of sheaves to the lower interval
`Over U` has a left adjoint, extension by zero
(`CategoryTheory.Functor.sheafPullback` along `Over.forget U`, see
`TauCeti.CategoryTheory.SheafExtensionByZero.sheafPullbackIsoSheafify`). This file shows that
restricting the extension by zero of a sheaf `F` on `Over U` recovers `F`: the unit of the
adjunction is an isomorphism
(`TauCeti.CategoryTheory.SheafExtensionByZero.isIso_sheafAdjunctionContinuous_unit`), so extension
by zero is fully faithful.

Restriction also has a right adjoint, the right Kan extension along `Over.forget U`, whose value
at `V` is the value at `V ⊓ U`
(`TauCeti.CategoryTheory.SheafExtensionByZero.hasPointwiseRightKanExtension_forget_op`); this is
where binary infima are used. The three functors form an adjoint triple, and since `Over.forget U`
is fully faithful, the counit of the second adjunction is an isomorphism. In an adjoint triple
this is equivalent to the unit of the first adjunction being an isomorphism
(`CategoryTheory.Adjunction.Triple.isIso_unit_iff_isIso_counit`).

## References

* R. Hartshorne, *Algebraic Geometry*, II, Exercise 1.19.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe u v w

/-- In a preordered set, the forgetful functor from the lower interval `Over U` is full. -/
instance full_overForget {P : Type u} [Preorder P] (U : P) : (Over.forget U).Full where
  map_surjective f := ⟨Over.homMk f (Subsingleton.elim _ _), rfl⟩

namespace SheafExtensionByZero

variable {P : Type u} [SemilatticeInf P] (U : P) {D : Type v} [Category.{w} D]

/-- The arrow `V ⊓ U ⟶ V`, as an object of the category of objects of `Over U` below `V`. -/
private abbrev infObj (V : Pᵒᵖ) : StructuredArrow V (Over.forget U).op :=
  StructuredArrow.mk (Y := op (Over.mk (homOfLE (inf_le_right : V.unop ⊓ U ≤ U))))
    (homOfLE inf_le_left).op

/-- Among the objects of `Over U` below `V`, the infimum `V ⊓ U` is the largest one. -/
private def isInitialInfObj (V : Pᵒᵖ) : IsInitial (infObj U V) :=
  IsInitial.ofUniqueHom
    (fun W ↦ StructuredArrow.homMk
      (Over.homMk (homOfLE (le_inf (leOfHom W.hom.unop) (leOfHom W.right.unop.hom)))).op
      (Subsingleton.elim _ _))
    fun _ _ ↦ StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (Over.OverMorphism.ext
      (Subsingleton.elim _ _)))

/-- Restriction of presheaves to `Over U` has a right adjoint: the right Kan extension along
`Over.forget U` exists, and its value at `V` is the value at `V ⊓ U`. -/
instance hasPointwiseRightKanExtension_forget_op (F : (Over U)ᵒᵖ ⥤ D) :
    (Over.forget U).op.HasPointwiseRightKanExtension F := fun V ↦
  haveI : HasInitial (StructuredArrow V (Over.forget U).op) :=
    (isInitialInfObj U V).hasInitial
  inferInstance

variable [HasZeroObject D] [HasZeroMorphisms D] (J : GrothendieckTopology P) [HasSheafify J D]

/-- **Restricting the extension by zero of a sheaf recovers it.** The unit `F ⟶ (j_! F)|_U` of the
adjunction between extension by zero and restriction to `Over U` is an isomorphism, so extension by
zero of sheaves is fully faithful. -/
instance isIso_sheafAdjunctionContinuous_unit :
    IsIso ((Over.forget U).sheafAdjunctionContinuous D (J.over U) J).unit := by
  refine (Adjunction.Triple.isIso_unit_iff_isIso_counit
    ⟨(Over.forget U).sheafAdjunctionContinuous D (J.over U) J,
      (Over.forget U).sheafAdjunctionCocontinuous D (J.over U) J⟩).2 ?_
  -- the counit of the right adjunction is the counit of the right Kan extension along the fully
  -- faithful functor `(Over.forget U).op`
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  have h : IsIso
      (((Over.forget U).sheafAdjunctionCocontinuous D (J.over U) J).counit.app F).hom := by
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom]
    -- instance search does not unify the counit of `ranAdjunction` in this goal with Mathlib's
    -- instance for fully faithful functors, so the instance is applied by name
    exact Functor.instIsIsoAppCounitRanAdjunctionOfHasPointwiseRightKanExtension
      (L := (Over.forget U).op) (H := D) F.obj
  -- `sheafToPresheaf` sends a morphism of sheaves to its underlying morphism of presheaves
  have : IsIso ((sheafToPresheaf (J.over U) D).map
      (((Over.forget U).sheafAdjunctionCocontinuous D (J.over U) J).counit.app F)) := h
  exact isIso_of_reflects_iso _ (sheafToPresheaf (J.over U) D)

end SheafExtensionByZero

end TauCeti.CategoryTheory
