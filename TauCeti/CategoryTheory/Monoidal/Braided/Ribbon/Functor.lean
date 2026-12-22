/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public import TauCeti.CategoryTheory.Monoidal.Rigid.ClosedUnderDuals
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Faithful balanced functors reflect the ribbon property

Let `F : C ⥤ D` be a faithful balanced functor between rigid balanced categories. If `D` is ribbon,
then so is `C`. In particular, a full monoidal subcategory of a ribbon category is ribbon if it is
closed under duals.

## Main results

* `CategoryTheory.Functor.ribbonCategory_of_faithful`: a faithful balanced functor reflects the
  ribbon property.
* `CategoryTheory.ObjectProperty.ribbonFullSubcategory`: a full monoidal subcategory of a ribbon
  category is ribbon, if it is closed under duals.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [BalancedCategory C]
  [RigidCategory C]

/-- **A faithful balanced functor reflects the ribbon property.** -/
theorem Functor.ribbonCategory_of_faithful {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] [BalancedCategory D] [RigidCategory D] [RibbonCategory D] (F : C ⥤ D)
    [F.Braided] [F.IsBalanced] [F.Faithful] : RibbonCategory C where
  twist_rightDual X := by
    -- The comparison `F Xᘁ ≅ (F X)ᘁ` intertwines the twists, and the images of right adjoint mates.
    -- The type ascriptions in `h₃` use that `(𝟭 D).obj Y` is `Y` by definition.
    have h₁ := BalancedCategory.twist.hom.naturality (F.mapRightDualIso X).hom
    have h₂ := Functor.mapRightDualIso_hom_naturality (F := F) (X := X) (Y := X)
      (BalancedCategory.twist.hom.app X)
    have h₃ : (F.map (BalancedCategory.twist.hom.app X) : F.obj X ⟶ F.obj X)ᘁ =
        BalancedCategory.twist.hom.app (F.obj X)ᘁ :=
      (congrArg (fun g : F.obj X ⟶ F.obj X => gᘁ) (Functor.IsBalanced.map_twist_hom_app X)).trans
        (RibbonCategory.twist_rightDual (F.obj X)).symm
    refine F.map_injective ((cancel_mono (F.mapRightDualIso X).hom).mp (Eq.trans ?_ h₂.symm))
    rw [Functor.IsBalanced.map_twist_hom_app]
    exact h₁.symm.trans (congrArg ((F.mapRightDualIso X).hom ≫ ·) h₃.symm)

/-- **A full monoidal subcategory of a ribbon category closed under duals is ribbon.** -/
instance ObjectProperty.ribbonFullSubcategory [RibbonCategory C] (P : ObjectProperty C)
    [P.IsMonoidal] [P.IsClosedUnderRightDuals] [P.IsClosedUnderLeftDuals] :
    RibbonCategory P.FullSubcategory :=
  P.ι.ribbonCategory_of_faithful

end CategoryTheory
