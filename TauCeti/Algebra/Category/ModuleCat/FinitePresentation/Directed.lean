/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable
import TauCeti.CategoryTheory.Limits.Preserves.Filtered

/-!
# Detecting finite presentation by directed colimits of Hom groups

For a left module over a ring, finite presentation is equivalent to bijectivity of the
canonical map from the colimit of the Hom groups to the Hom group into the colimit,
for every directed system. This gives the degree-zero isomorphism in Brown's finiteness
criterion (*Homological criteria for finiteness*, 1975, Theorem 2).

The categorical characterization of finite presentation uses Hom sets. The forgetful functor
from abelian groups preserves and reflects filtered colimits, so the same test applies to Hom
groups.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace ModuleCat

/-- A left module is finitely presented if and only if its Hom comparison is an isomorphism
for every nonempty directed system of modules. -/
theorem finitePresentation_iff_isIso_colimit_post_preadditiveCoyoneda
    {R : Type*} [Ring R] [Small.{u} R] (M : ModuleCat.{u} R) :
    Module.FinitePresentation R M ↔ ∀ (J : Type u) [Preorder J] [IsDirectedOrder J] [Nonempty J]
      (F : J ⥤ ModuleCat.{u} R), IsIso (colimit.post F (preadditiveCoyoneda.obj (op M))) := by
  rw [← M.isFinitelyPresentable_iff_finitePresentation,
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize,
    Functor.preservesFilteredColimitsOfSize_iff_preservesColimitsOfShape_directed]
  let H := preadditiveCoyoneda.obj (op M)
  -- Forgetting the additive structure of Hom gives the ordinary coyoneda functor.
  have hH : H ⋙ forget AddCommGrpCat = coyoneda.obj (op M) :=
    congrArg (fun F ↦ F.obj (op M)) whiskering_preadditiveCoyoneda
  constructor
  · intro h J _ _ _ F
    have : PreservesColimitsOfShape J (H ⋙ forget AddCommGrpCat) := hH ▸ h J
    have : ReflectsColimitsOfShape J (forget AddCommGrpCat.{u}) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    have : PreservesColimitsOfShape J H :=
      preservesColimitsOfShape_of_reflects_of_preserves H (forget AddCommGrpCat)
    infer_instance
  · intro h J _ _ _
    have : PreservesColimitsOfShape J H := ⟨fun {F} ↦ by
      have := h J F
      exact preservesColimit_of_isIso_post H F⟩
    rw [← hH]
    infer_instance

end ModuleCat
