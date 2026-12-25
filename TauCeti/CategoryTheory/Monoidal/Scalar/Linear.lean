/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Scalar.Center

/-!
# The linear structure given by scalars of a preadditive monoidal category

Let `C` be a preadditive monoidal category and `ρ : k →+* End (𝟙_ C)` a ring homomorphism.
The left action of the scalars makes `C` a `k`-linear category (`TauCeti.scalarLinear`).
In general this structure is not linear for the tensor product, because the left and the right
actions of a scalar on an object need not agree.

`TauCeti.CirclesCommute d` is the property of the objects at which the two actions of every scalar
`d i` agree. It is monoidal and stable under retracts. If tensoring is additive in both variables,
the full subcategory of these objects for `d = ρ` is a `k`-linear monoidal category
(`TauCeti.monoidalLinear_circlesCommute`).
-/

public section

open CategoryTheory MonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Centrality of a scalar at an object passes to retracts of the object. -/
instance circlesCommuteAt_isStableUnderRetracts (d : 𝟙_ C ⟶ 𝟙_ C) :
    ObjectProperty.IsStableUnderRetracts (CirclesCommuteAt d) where
  of_retract {X Y} h hY := by
    rw [circlesCommuteAt_iff] at hY ⊢
    have hr : h.i ≫ (ρ_ Y).inv ≫ Y ◁ d ≫ (ρ_ Y).hom =
        ((ρ_ X).inv ≫ X ◁ d ≫ (ρ_ X).hom) ≫ h.i := by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
      simp only [Category.assoc]
    have hl : h.i ≫ (λ_ Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom =
        ((λ_ X).inv ≫ d ▷ X ≫ (λ_ X).hom) ≫ h.i := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
      simp only [Category.assoc]
    rw [hY, hl] at hr
    have : Mono h.i := (IsSplitMono.mk' ⟨h.r, h.retract⟩ : IsSplitMono h.i).mono
    exact ((cancel_mono h.i).1 hr).symm

/-- The objects at which every scalar of the family `d` acts in the same way from the left and
from the right. -/
def CirclesCommute {ι : Type w} (d : ι → (𝟙_ C ⟶ 𝟙_ C)) : ObjectProperty C :=
  fun X ↦ ∀ i, CirclesCommuteAt (d i) X

/-- An object satisfies `CirclesCommute d` if each scalar `d i` is central at it. -/
theorem circlesCommute_iff {ι : Type w} (d : ι → (𝟙_ C ⟶ 𝟙_ C)) (X : C) :
    CirclesCommute d X ↔ ∀ i, CirclesCommuteAt (d i) X :=
  Iff.rfl

/-- The objects at which a family of scalars is central contain the unit and are closed under
tensor products. -/
instance circlesCommute_isMonoidal {ι : Type w} (d : ι → (𝟙_ C ⟶ 𝟙_ C)) :
    ObjectProperty.IsMonoidal (CirclesCommute d) where
  prop_unit i := ObjectProperty.prop_unit (CirclesCommuteAt (d i))
  prop_tensor _ _ hX hY i := ObjectProperty.prop_tensor (hX i) (hY i)

/-- The objects at which a family of scalars is central are closed under retracts. -/
instance circlesCommute_isStableUnderRetracts {ι : Type w} (d : ι → (𝟙_ C ⟶ 𝟙_ C)) :
    ObjectProperty.IsStableUnderRetracts (CirclesCommute d) where
  of_retract h hY i := ObjectProperty.prop_of_retract (CirclesCommuteAt (d i)) h (hY i)

variable [Preadditive C] {k : Type w} [Ring k] (ρ : k →+* End (𝟙_ C))

/-- The `k`-linear structure on `C` in which `a` multiplies a morphism by the left action of the
scalar `ρ a` on its source. -/
@[instance_reducible]
def scalarLinear [(tensoringLeft C).Additive] : Linear k C :=
  Linear.ofRingMorphism ((scalarLeftRingHom C).comp ρ)

/-- Multiplication by `a` in `scalarLinear ρ` is composition with the left action of `ρ a`. -/
theorem scalarLinear_smul [(tensoringLeft C).Additive] (a : k) {X Y : C} (f : X ⟶ Y) :
    letI := scalarLinear ρ
    a • f = ((λ_ X).inv ≫ (ρ a).asHom ▷ X ≫ (λ_ X).hom) ≫ f := by
  exact congrArg (· ≫ f) (End.scalarLeftRingHom_app (ρ a) X)

variable [MonoidalPreadditive C]

/-- Whiskering on the right is linear for `scalarLinear ρ` at every object. -/
theorem scalarLinear_smul_whiskerRight (a : k) {Y Z : C} (f : Y ⟶ Z) (X : C) :
    letI := scalarLinear ρ
    (a • f) ▷ X = a • (f ▷ X) := by
  rw [scalarLinear_smul, scalarLinear_smul, comp_whiskerRight]
  congr 1
  monoidal

/-- Whiskering on the left by `X` is linear for `scalarLinear ρ` if every `ρ a` is central at
`X`. -/
theorem scalarLinear_whiskerLeft_smul {X : C}
    (hX : CirclesCommute (fun a ↦ (ρ a).asHom) X) (a : k) {Y Z : C} (f : Y ⟶ Z) :
    letI := scalarLinear ρ
    X ◁ (a • f) = a • (X ◁ f) := by
  rw [scalarLinear_smul, scalarLinear_smul, MonoidalCategory.whiskerLeft_comp]
  congr 1
  calc
    X ◁ ((λ_ Y).inv ≫ (ρ a).asHom ▷ Y ≫ (λ_ Y).hom) =
        ((ρ_ X).inv ≫ X ◁ (ρ a).asHom ≫ (ρ_ X).hom) ▷ Y := by monoidal
    _ = ((λ_ X).inv ≫ (ρ a).asHom ▷ X ≫ (λ_ X).hom) ▷ Y :=
      congrArg (· ▷ Y) ((circlesCommuteAt_iff _ _).1 (hX a))
    _ = (λ_ (X ⊗ Y)).inv ≫ (ρ a).asHom ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom := by monoidal

/-- The full subcategory of the objects at which every `ρ a` is central is a `k`-linear monoidal
category for the structure `scalarLinear ρ`. -/
theorem monoidalLinear_circlesCommute :
    letI := scalarLinear ρ
    MonoidalLinear k (CirclesCommute fun a ↦ (ρ a).asHom).FullSubcategory := by
  let := scalarLinear ρ
  exact
    { whiskerLeft_smul := fun X _ _ a f ↦
        ObjectProperty.hom_ext _ (scalarLinear_whiskerLeft_smul ρ X.property a f.hom)
      smul_whiskerRight := fun a _ _ f X ↦
        ObjectProperty.hom_ext _ (scalarLinear_smul_whiskerRight ρ a f.hom X.obj) }

end TauCeti
