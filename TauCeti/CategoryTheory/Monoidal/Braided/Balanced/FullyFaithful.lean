/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Functor
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Balanced and ribbon structures along fully faithful functors

Let `F : C ⥤ D` be a fully faithful braided monoidal functor. A balanced structure on `D` restricts
to a balanced structure on `C`, whose twist at `X` is the preimage of the twist at `F X`. It is the
only balanced structure on `C` for which `F` is balanced. If `C` and `D` are rigid and `D` is
ribbon, then so is `C`; for this it is enough that `F` is faithful and balanced.

## Main definitions

* `CategoryTheory.Functor.balancedCategoryOfFullyFaithful`: the restricted balanced structure.

## Main results

* `CategoryTheory.Functor.isBalanced_balancedCategoryOfFullyFaithful`: the functor `F` is balanced
  for it.
* `CategoryTheory.Functor.isBalanced_iff_eq_balancedCategoryOfFullyFaithful`: it is the only
  balanced structure for which `F` is balanced.
* `CategoryTheory.Functor.ribbonCategory_of_faithful`: a faithful balanced functor reflects the
  ribbon property.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D] [BalancedCategory D]
  (F : C ⥤ D) [F.Braided]

section Balanced

variable [F.Full] [F.Faithful]

/-- A balanced structure restricts along a fully faithful braided monoidal functor. This is not an
instance, because it depends on the functor. -/
@[instance_reducible]
noncomputable def balancedCategoryOfFullyFaithful : BalancedCategory C where
  twist := NatIso.ofComponents (fun X => F.preimageIso (BalancedCategory.twist.app (F.obj X)))
    fun f => F.map_injective (by
      simpa using BalancedCategory.twist.hom.naturality (F.map f))
  twist_tensor X Y := F.map_injective (by
    simp only [NatIso.ofComponents_hom_app, Functor.preimageIso_hom, Functor.map_preimage,
      Functor.map_comp, Functor.map_braiding, Functor.Monoidal.map_tensor, Iso.app_hom]
    -- Naturality of the twist at the comparison `F X ⊗ F Y ≅ F (X ⊗ Y)`.
    have h := BalancedCategory.twist.hom.naturality (Functor.LaxMonoidal.μ F X Y)
    simp only [Functor.id_map, Functor.id_obj, BalancedCategory.twist_tensor] at h
    rw [← cancel_epi (Functor.LaxMonoidal.μ F X Y), h]
    simp)

/-- The image under `F` of the restricted twist at `X` is the twist at `F X`. -/
theorem isBalanced_balancedCategoryOfFullyFaithful :
    letI := F.balancedCategoryOfFullyFaithful
    F.IsBalanced := by
  let := F.balancedCategoryOfFullyFaithful
  exact ⟨fun X => F.map_preimage _⟩

/-- A fully faithful braided functor `F` is balanced for a balanced structure `B` on its source if
and only if `B` is the restricted balanced structure. The simp priority is low so that
`CategoryTheory.Functor.isBalanced_id_iff_eq` applies first to the identity functor. -/
@[simp low]
theorem isBalanced_iff_eq_balancedCategoryOfFullyFaithful (B : BalancedCategory C) :
    F.IsBalanced ↔ B = F.balancedCategoryOfFullyFaithful := by
  refine ⟨fun h => BalancedCategory.ext ?_, ?_⟩
  · ext X
    exact F.map_injective ((h.map_twist_hom_app X).trans (F.map_preimage _).symm)
  · rintro rfl
    exact F.isBalanced_balancedCategoryOfFullyFaithful

end Balanced

/-- **A faithful balanced functor reflects the ribbon property.** -/
theorem ribbonCategory_of_faithful [BalancedCategory C] [RigidCategory C] [RigidCategory D]
    [RibbonCategory D] [F.IsBalanced] [F.Faithful] : RibbonCategory C where
  twist_rightDual X := by
    -- The comparison `F Xᘁ ≅ (F X)ᘁ` intertwines the twists, and the images of right adjoint mates.
    -- The type ascriptions in `h₃` use that `(𝟭 D).obj Y` is `Y` by definition.
    have h₁ := BalancedCategory.twist.hom.naturality (F.mapRightDualIso X).hom
    have h₂ := mapRightDualIso_hom_naturality (F := F) (X := X) (Y := X)
      (BalancedCategory.twist.hom.app X)
    have h₃ : (F.map (BalancedCategory.twist.hom.app X) : F.obj X ⟶ F.obj X)ᘁ =
        BalancedCategory.twist.hom.app (F.obj X)ᘁ :=
      (congrArg (fun g : F.obj X ⟶ F.obj X => gᘁ) (IsBalanced.map_twist_hom_app X)).trans
        (RibbonCategory.twist_rightDual (F.obj X)).symm
    refine F.map_injective ((cancel_mono (F.mapRightDualIso X).hom).mp (Eq.trans ?_ h₂.symm))
    rw [IsBalanced.map_twist_hom_app]
    exact h₁.symm.trans (congrArg ((F.mapRightDualIso X).hom ≫ ·) h₃.symm)

end CategoryTheory.Functor
