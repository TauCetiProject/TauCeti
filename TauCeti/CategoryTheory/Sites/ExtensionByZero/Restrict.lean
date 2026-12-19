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
public import TauCeti.CategoryTheory.Comma.Over.Preorder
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
at `V` is the value at the binary product `V ⊓ U`
(`TauCeti.CategoryTheory.hasPointwiseRightKanExtension_overForget_op`); this is where binary
infima are used. The three functors form an adjoint triple, and since `Over.forget U`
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

namespace SheafExtensionByZero

variable {P : Type u} [SemilatticeInf P] (U : P) {D : Type v} [Category.{w} D] [HasZeroObject D]
  [HasZeroMorphisms D] (J : GrothendieckTopology P) [HasSheafify J D]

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
