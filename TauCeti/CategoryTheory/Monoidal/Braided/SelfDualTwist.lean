/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

/-!
# Objects with self-dual twist

A balanced rigid category is ribbon when `θ_{Xᘁ} = (θ_X)ᘁ` for every object `X`. This file studies
the objects with this property, in a balanced category where every object has a right dual. They
contain the unit and are closed under tensor products, duals, quotients and subobjects. If they are
separating, for example if every object is a quotient of one of them, then the category is ribbon.
So it is enough to check compatibility with duals on objects whose tensor products separate
morphisms.

This applies to categories which are not semisimple, where the ribbon property does not follow
from equality of the left and right traces.

## Main definitions

* `TauCeti.BalancedCategory.hasSelfDualTwist`: the objects `X` with `θ_{Xᘁ} = (θ_X)ᘁ`.

## Main results

* `TauCeti.BalancedCategory.hasSelfDualTwist_tensorObj`,
  `TauCeti.BalancedCategory.hasSelfDualTwist_rightDual_iff`: closure under tensor products and
  duals.
* `TauCeti.BalancedCategory.hasSelfDualTwist_of_epi`,
  `TauCeti.BalancedCategory.hasSelfDualTwist_of_mono`: closure under quotients and subobjects.
* `TauCeti.BalancedCategory.ribbonCategory_iff_isSeparating_hasSelfDualTwist`: the category is
  ribbon if and only if the objects with self-dual twist are separating.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.10
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

universe v u

namespace TauCeti

namespace BalancedCategory

section RightRigid

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [BalancedCategory C]

/-- The objects `X` of a balanced right rigid category with `θ_{Xᘁ} = (θ_X)ᘁ`. -/
def hasSelfDualTwist : ObjectProperty C := fun X =>
  twist.hom.app (Xᘁ : C) = (twist.hom.app X)ᘁ

variable {C}

theorem hasSelfDualTwist_iff {X : C} :
    hasSelfDualTwist C X ↔ twist.hom.app (Xᘁ : C) = (twist.hom.app X)ᘁ := Iff.rfl

/-- The twist of `X` is self-dual if and only if it slides across the evaluation of any given
exact pairing of `X` with an object `X'`. -/
theorem hasSelfDualTwist_iff_evaluation {X : C} (X' : C) [ExactPairing X X'] :
    hasSelfDualTwist C X ↔
      twist.hom.app X' ▷ X ≫ ε_ X X' = X' ◁ twist.hom.app X ≫ ε_ X X' := by
  let e : X' ≅ (Xᘁ : C) := rightDualIso (X := X) inferInstance inferInstance
  have he : e.hom ▷ X ≫ ε_ X Xᘁ = ε_ X X' := rightDualIso_hom_whiskerRight_evaluation _ _
  have h₁ : twist.hom.app X' ▷ X ≫ ε_ X X' =
      e.hom ▷ X ≫ twist.hom.app (Xᘁ : C) ▷ X ≫ ε_ X Xᘁ := by
    rw [← he, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    exact congrArg (fun f => f ▷ X ≫ ε_ X Xᘁ) (twist.hom.naturality e.hom).symm
  have h₂ : X' ◁ twist.hom.app X ≫ ε_ X X' =
      e.hom ▷ X ≫ (Xᘁ : C) ◁ twist.hom.app X ≫ ε_ X Xᘁ := by
    rw [← he]
    exact whisker_exchange_assoc _ _ _
  have hm := rightAdjointMate_comp_evaluation (twist.hom.app X)
  rw [h₁, h₂, cancel_epi, hasSelfDualTwist_iff]
  exact ⟨fun h => h ▸ hm, fun h => rightHom_ext (X := X) (Y := (Xᘁ : C)) (h.trans hm.symm)⟩

/-- The twist of the unit is self-dual. -/
@[simp]
theorem hasSelfDualTwist_tensorUnit : hasSelfDualTwist C (𝟙_ C) := by
  rw [hasSelfDualTwist_iff_evaluation (𝟙_ C), twist_hom_app_unit]
  exact congrArg (· ≫ ε_ (𝟙_ C) (𝟙_ C)) ((id_whiskerRight _ _).trans (whiskerLeft_id _ _).symm)

/-- If the twists of `X` and `Y` are self-dual, so is the twist of `X ⊗ Y`. -/
theorem hasSelfDualTwist_tensorObj {X Y : C} (hX : hasSelfDualTwist C X)
    (hY : hasSelfDualTwist C Y) : hasSelfDualTwist C (X ⊗ Y) := by
  -- The double braiding is its own mate, and commutes with the tensor product of the twists.
  have hθ : (twist.hom.app (Yᘁ : C) ⊗ₘ twist.hom.app (Xᘁ : C)) ▷ (X ⊗ Y) ≫
      ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
        ((Yᘁ : C) ⊗ (Xᘁ : C)) ◁ (twist.hom.app X ⊗ₘ twist.hom.app Y) ≫
          ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
    rw [hasSelfDualTwist_iff.mp hX, hasSelfDualTwist_iff.mp hY, rightAdjointMate_eq_rightMate,
      rightAdjointMate_eq_rightMate, ← rightMate_tensorHom]
    exact rightMate_comp_evaluation _ _ _
  have hβ : (twist.hom.app X ⊗ₘ twist.hom.app Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (twist.hom.app X ⊗ₘ twist.hom.app Y) := by
    simp
  rw [hasSelfDualTwist_iff_evaluation ((Yᘁ : C) ⊗ (Xᘁ : C)), twist_tensor, twist_tensor, hβ]
  calc
    _ = (twist.hom.app (Yᘁ : C) ⊗ₘ twist.hom.app (Xᘁ : C)) ▷ (X ⊗ Y) ≫
        ((β_ (Yᘁ : C) (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) (Yᘁ : C)).hom) ▷ (X ⊗ Y) ≫
          ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
      rw [comp_whiskerRight, Category.assoc]
    _ = ((Yᘁ : C) ⊗ (Xᘁ : C)) ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
        (twist.hom.app (Yᘁ : C) ⊗ₘ twist.hom.app (Xᘁ : C)) ▷ (X ⊗ Y) ≫
          ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
      rw [← whiskerLeft_braiding_comp_braiding_comp_tensor_evaluation]
      exact (whisker_exchange_assoc _ _ _).symm
    _ = _ := by
      rw [hθ, ← whiskerLeft_comp_assoc]

/-- The twist of `Xᘁ` is self-dual if and only if the twist of `X` is. -/
@[simp]
theorem hasSelfDualTwist_rightDual_iff {X : C} :
    hasSelfDualTwist C (Xᘁ : C) ↔ hasSelfDualTwist C X := by
  let := exactPairing_swap X (Xᘁ : C)
  rw [hasSelfDualTwist_iff_evaluation (X := (Xᘁ : C)) X, hasSelfDualTwist_iff_evaluation (Xᘁ : C),
    exactPairing_swap_evaluation]
  have h₁ : twist.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X Xᘁ =
      (β_ X (Xᘁ : C)).hom ≫ (Xᘁ : C) ◁ twist.hom.app X ≫ ε_ X Xᘁ :=
    braiding_naturality_left_assoc _ _ _
  have h₂ : X ◁ twist.hom.app (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X Xᘁ =
      (β_ X (Xᘁ : C)).hom ≫ twist.hom.app (Xᘁ : C) ▷ X ≫ ε_ X Xᘁ :=
    braiding_naturality_right_assoc _ _ _
  exact ⟨fun h => ((cancel_epi _).mp (h₁.symm.trans (h.trans h₂))).symm,
    fun h => h₁.trans ((congrArg _ h.symm).trans h₂.symm)⟩

/-- If the morphisms into `X` from objects with self-dual twist are jointly epimorphic, then the
twist of `X` is self-dual. -/
theorem hasSelfDualTwist_of_forall_comp {X : C}
    (hX : ∀ ⦃Z : C⦄ (f g : X ⟶ Z),
      (∀ (G : C) (_ : hasSelfDualTwist C G) (a : G ⟶ X), a ≫ f = a ≫ g) → f = g) :
    hasSelfDualTwist C X := by
  rw [hasSelfDualTwist_iff_evaluation (Xᘁ : C)]
  refine (tensorLeftHomEquiv X X (Xᘁ : C) (𝟙_ C)).injective (hX _ _ fun G hG a => ?_)
  refine (tensorLeftHomEquiv G X (Xᘁ : C) (𝟙_ C)).symm.injective ?_
  rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hθ : twist.hom.app (Xᘁ : C) ≫ aᘁ = aᘁ ≫ twist.hom.app (Gᘁ : C) :=
    (twist.hom.naturality (aᘁ)).symm
  have ha : twist.hom.app G ≫ a = a ≫ twist.hom.app X := (twist.hom.naturality a).symm
  calc
    _ = twist.hom.app (Xᘁ : C) ▷ G ≫ (Xᘁ : C) ◁ a ≫ ε_ X Xᘁ := whisker_exchange_assoc _ _ _
    _ = (twist.hom.app (Xᘁ : C) ≫ aᘁ) ▷ G ≫ ε_ G Gᘁ := by
      rw [← rightAdjointMate_comp_evaluation]
      exact (comp_whiskerRight_assoc _ _ _ _).symm
    _ = aᘁ ▷ G ≫ (Gᘁ : C) ◁ twist.hom.app G ≫ ε_ G Gᘁ := by
      rw [hθ, comp_whiskerRight, Category.assoc]
      exact congrArg _ ((hasSelfDualTwist_iff_evaluation (Gᘁ : C)).mp hG)
    _ = (Xᘁ : C) ◁ twist.hom.app G ≫ aᘁ ▷ G ≫ ε_ G Gᘁ := (whisker_exchange_assoc _ _ _).symm
    _ = (Xᘁ : C) ◁ (twist.hom.app G ≫ a) ≫ ε_ X Xᘁ := by
      rw [rightAdjointMate_comp_evaluation]
      exact (whiskerLeft_comp_assoc _ _ _ _).symm
    _ = _ := by
      rw [ha]
      exact whiskerLeft_comp_assoc _ _ _ _

/-- A quotient of an object with self-dual twist has self-dual twist. -/
theorem hasSelfDualTwist_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] (hX : hasSelfDualTwist C X) :
    hasSelfDualTwist C Y :=
  hasSelfDualTwist_of_forall_comp fun _ _ _ h => (cancel_epi p).mp (h X hX p)

/-- A subobject of an object with self-dual twist has self-dual twist. -/
theorem hasSelfDualTwist_of_mono {X Y : C} (i : X ⟶ Y) [Mono i] (hY : hasSelfDualTwist C Y) :
    hasSelfDualTwist C X := by
  -- Right duality is an equivalence onto the opposite category, so `iᘁ` is an epimorphism.
  have : Epi (iᘁ) := by
    let : RigidCategory C := rigidCategoryOfRightRigidCategory
    let F := rightDualFunctor C ⋙ (MonoidalOpposite.unmopEquiv Cᵒᵖ).functor
    exact unop_epi_of_mono (F.map i)
  exact hasSelfDualTwist_rightDual_iff.mp
    (hasSelfDualTwist_of_epi (iᘁ) (hasSelfDualTwist_rightDual_iff.mpr hY))

/-- The objects with self-dual twist are closed under quotients. -/
instance : (hasSelfDualTwist C).IsClosedUnderQuotients where
  prop_of_epi p _ hX := hasSelfDualTwist_of_epi p hX

/-- The objects with self-dual twist are closed under subobjects. -/
instance : (hasSelfDualTwist C).IsClosedUnderSubobjects where
  prop_of_mono i _ hY := hasSelfDualTwist_of_mono i hY

/-- The objects with self-dual twist contain the unit and are closed under tensor products. -/
instance : (hasSelfDualTwist C).IsMonoidal where
  prop_unit := hasSelfDualTwist_tensorUnit
  prop_tensor _ _ hX hY := hasSelfDualTwist_tensorObj hX hY

end RightRigid

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [BalancedCategory C]

/-- A category is ribbon if and only if every object has self-dual twist. -/
theorem ribbonCategory_iff_forall_hasSelfDualTwist :
    RibbonCategory C ↔ ∀ X : C, hasSelfDualTwist C X :=
  ⟨fun h => h.twist_rightDual, fun h => ⟨h⟩⟩

/-- If the objects of a separating property have self-dual twist, then the category is ribbon. -/
theorem ribbonCategory_of_isSeparating {P : ObjectProperty C} (hP : P.IsSeparating)
    (h : P ≤ hasSelfDualTwist C) : RibbonCategory C :=
  ribbonCategory_iff_forall_hasSelfDualTwist.mpr fun _ =>
    hasSelfDualTwist_of_forall_comp fun _ f g hfg => hP f g fun G hG a => hfg G (h G hG) a

/-- **A balanced rigid category is ribbon if and only if the objects with self-dual twist are
separating.** No semisimplicity or linearity is assumed. -/
theorem ribbonCategory_iff_isSeparating_hasSelfDualTwist :
    RibbonCategory C ↔ (hasSelfDualTwist C).IsSeparating := by
  refine ⟨fun h X Y f g hfg => ?_, fun h => ribbonCategory_of_isSeparating h le_rfl⟩
  simpa using hfg X (h.twist_rightDual X) (𝟙 X)

end Rigid

end BalancedCategory

end TauCeti
