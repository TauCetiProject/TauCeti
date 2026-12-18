/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import TauCeti.CategoryTheory.Comma.Over.KanExtension
public import TauCeti.CategoryTheory.Sites.ExtensionByZero.Basic

/-!
# Restricting an extension by zero

Let `U` be a subterminal object of a site. Suppose restriction to `Over U` has a left adjoint
(extension by zero), and presheaves on `Over U` have pointwise right Kan extensions along
`(Over.forget U).op`. Then restricting the extension by zero of a sheaf recovers it.
The unit of the adjunction is an isomorphism
(`TauCeti.CategoryTheory.SheafExtensionByZero.isIso_sheafAdjunctionContinuous_unit`),
so extension by zero is fully faithful.

For example, let the site be a preordered set with binary infima, such as the open subsets
of a topological space. The left adjoint exists when the coefficients have an initial object
and admit sheafification on the ambient site. The right Kan extension at `V` is evaluation
at `V ⊓ U` (see `TauCeti.CategoryTheory.hasPointwiseRightKanExtension_overForget_op`).

## References

* R. Hartshorne, *Algebraic Geometry*, II, Exercise 1.19.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe u v w

namespace SheafExtensionByZero

variable {C : Type u} [Category* C] (U : C) [(Over.forget U).Full]
  {D : Type v} [Category.{w} D] (J : GrothendieckTopology C)
  [(J.overPullback D U).IsRightAdjoint]
  [∀ F : (Over U)ᵒᵖ ⥤ D, (Over.forget U).op.HasPointwiseRightKanExtension F]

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
    exact inferInstanceAs (IsIso (((Over.forget U).op.ranAdjunction D).counit.app F.obj))
  -- `sheafToPresheaf` sends a morphism of sheaves to its underlying morphism of presheaves
  have : IsIso ((sheafToPresheaf (J.over U) D).map
      (((Over.forget U).sheafAdjunctionCocontinuous D (J.over U) J).counit.app F)) := h
  exact isIso_of_reflects_iso _ (sheafToPresheaf (J.over U) D)

end SheafExtensionByZero

end TauCeti.CategoryTheory
