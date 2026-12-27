/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Over.Extension
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Category.ModuleCat.Basic

import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
import TauCeti.CategoryTheory.Adjunction.Additive

/-!
# Compactness of extension by zero on a slice site

The left adjoint to restriction to a slice site extends sheaves by zero. For the constant
regular module sheaf, additive Hom out of this extension computes global sections after
restriction, with coefficients viewed as abelian groups.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace TauCeti.CategoryTheory.Over

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
  (Λ : Type (max u v)) [Ring Λ] [HasWeakSheafify J (ModuleCat.{max u v} Λ)]
  [HasSheafify (J.over U) (ModuleCat.{max u v} Λ)]
  [HasGlobalSectionsFunctor (J.over U) (ModuleCat.{max u v} Λ)]
  [HasCoproducts.{v} (ModuleCat.{max u v} Λ)]

/-- If restriction and global sections on the slice preserve coproducts, then extension
by zero of the constant regular module sheaf is compact for coproducts. -/
theorem isCompactForCoproducts_sheafPullback_constantSheaf
    [∀ I : Type (max u v), PreservesColimitsOfShape (Discrete I)
      (J.overPullback (ModuleCat.{max u v} Λ) U)]
    [∀ I : Type (max u v), PreservesColimitsOfShape (Discrete I)
      (Sheaf.Γ (J.over U) (ModuleCat.{max u v} Λ))] :
    IsCompactForCoproducts
      (((Over.forget U).sheafPullback (ModuleCat.{max u v} Λ) (J.over U) J).obj
        ((constantSheaf (J.over U) (ModuleCat.{max u v} Λ)).obj (ModuleCat.of Λ Λ))) := by
  apply IsCompactForCoproducts.map_of_adjunction _
    ((Over.forget U).sheafAdjunctionContinuous (ModuleCat.{max u v} Λ) (J.over U) J)
  rw [isCompactForCoproducts_iff_preservesColimitsOfShape]
  intro I
  have := preservesColimitsOfShape_of_natIso (J := Discrete I)
    (moduleCatPreadditiveCoyonedaRingIso Λ).symm
  exact preservesColimitsOfShape_of_natIso
    ((constantSheafΓAdj (J.over U) (ModuleCat.{max u v} Λ)).compPreadditiveCoyonedaObjIso
      (ModuleCat.of Λ Λ))

end TauCeti.CategoryTheory.Over
