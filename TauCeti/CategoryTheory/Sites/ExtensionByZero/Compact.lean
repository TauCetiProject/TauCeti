/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Over.Extension
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.ModuleCat.Basic

import Mathlib.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable

/-!
# Compactness of extension by zero on a slice site

Extension by zero of the constant regular module sheaf on the slice over `U` is compact
for coproducts if sections over `U` preserve coproducts. The proof composes the adjunction
for the constant sheaf with the adjunction for restriction to the slice.

This is the underived sheaf step in P. Scholze, *Étale cohomology of diamonds*,
Proposition 20.17, p. 121. The derived compactness statement requires further arguments.
-/

public section

open CategoryTheory Limits Opposite TauCeti

universe u v

namespace CategoryTheory.GrothendieckTopology

/-- Extension by zero uses coproducts indexed by arrows of the site. -/
local instance moduleCatHasCoproducts (Λ : Type (max u v)) [Ring Λ] :
    HasCoproducts.{v} (ModuleCat.{max u v} Λ) := by
  let : HasColimitsOfSize.{v, v} (ModuleCat.{max u v} Λ) :=
    hasColimitsOfSizeShrink.{v, v, u, u} _
  infer_instance

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
  (Λ : Type (max u v)) [Ring Λ] [HasWeakSheafify J (ModuleCat.{max u v} Λ)]
  [HasWeakSheafify (J.over U) (ModuleCat.{max u v} Λ)]

/-- If sections over `U` preserve coproducts, then extension by zero of the constant
regular module sheaf on the slice over `U` is compact for coproducts. -/
theorem isCompactForCoproducts_sheafPullback_constantSheaf
    [hU : ∀ I : Type (max u v), PreservesColimitsOfShape (Discrete I)
      ((sheafSections J (ModuleCat.{max u v} Λ)).obj (op U))] :
    IsCompactForCoproducts
      (((Over.forget U).sheafPullback (ModuleCat.{max u v} Λ) (J.over U) J).obj
        ((constantSheaf (J.over U) (ModuleCat.{max u v} Λ)).obj (ModuleCat.of Λ Λ))) := by
  have hΛ : IsCompactForCoproducts (ModuleCat.of Λ Λ) := by
    rw [isCompactForCoproducts_iff_preservesColimitsOfShape]
    intro I
    exact preservesColimitsOfShape_of_natIso (moduleCatPreadditiveCoyonedaRingIso Λ).symm
  -- Evaluating the restriction at the identity of U computes sections over U.
  have : ∀ I : Type (max u v), PreservesColimitsOfShape (Discrete I)
      (J.overPullback (ModuleCat.{max u v} Λ) U ⋙
        (sheafSections (J.over U) (ModuleCat.{max u v} Λ)).obj (op (Over.mk (𝟙 U)))) := hU
  exact hΛ.map_of_adjunction
    ((constantSheafAdj (J.over U) (ModuleCat.{max u v} Λ) (Over.mkIdTerminal (X := U))).comp
      ((Over.forget U).sheafAdjunctionContinuous (ModuleCat.{max u v} Λ) (J.over U) J))

end CategoryTheory.GrothendieckTopology
