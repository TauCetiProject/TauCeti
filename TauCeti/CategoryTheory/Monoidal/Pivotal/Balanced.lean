/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric

/-!
# The twist of a braided pivotal category

A braided rigid category with a pivotal structure `φ : 𝟭 C ≅ (-)ᘁᘁ` is balanced. Its twist
compares the pivotal isomorphism with the Drinfeld isomorphism `u_X : X ≅ Xᘁᘁ` built from the
braiding: `θ_X = φ_X ≫ u_X⁻¹`. Unfolding `u_X⁻¹` (`TauCeti.drinfeldIso_inv_eq`) gives the explicit
formula
`θ_X = φ_X ≫ (𝟙_{Xᘁᘁ} ⊗ η_X) ≫ (β_{Xᘁᘁ, X} ⊗ 𝟙_{Xᘁ}) ≫ (𝟙_X ⊗ ε_{Xᘁ})`
of Henriques–Penneys–Tener, eq. (3), up to associators and unitors.

The balancing axiom holds because the pivotal isomorphism is monoidal, while the Drinfeld
isomorphism of `X ⊗ Y` differs from the tensor product of those of `X` and `Y` exactly by the
double braiding (`TauCeti.braiding_hom_comp_braiding_hom_comp_drinfeldIso_tensor_hom`).

In a symmetric rigid category with its canonical pivotal structure, whose components are the
Drinfeld isomorphisms, the twist is trivial.

## Main declarations

* `TauCeti.balancedOfBraidedPivotal`: the balanced structure of a braided pivotal category;
* `TauCeti.balancedOfBraidedPivotal_twist_hom_app`: its twist is `φ_X ≫ u_X⁻¹`;
* `TauCeti.leftPartialTrace_braiding_inv`: contracting the inverse self-braiding gives the inverse
  twist;
* `TauCeti.leftPartialTrace_braiding_hom`: contracting the left strand of the self-braiding of `X`
  gives the twist of `Xᘁ`, transported to `X`;
* `TauCeti.rightTrace_whiskerRight_comp_braiding_hom`: contracting the right strand of the
  self-braiding of `X` inside a right trace gives the twist of `X`;
* `TauCeti.balancedOfBraidedPivotal_twist_eq_refl`: in a symmetric rigid category with its
  canonical pivotal structure, the twist is the identity.

## References

* A. Henriques, D. Penneys, J. Tener, *Categorified trace for module tensor categories over
  braided tensor categories*, [arXiv:1509.02937](https://arxiv.org/abs/1509.02937), §2.1 and §2.3, eq. (3)
* M. Bärenz, J. Barrett, *Dichromatic State Sum Models for Four-Manifolds from Pivotal Functors*,
  [doi:10.1007/s00220-017-3012-9](https://doi.org/10.1007/s00220-017-3012-9), §2.1.5
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.10
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C] [RigidCategory C] [PivotalCategory C]

/-- The balanced structure of a braided pivotal category. Its twist `θ_X = φ_X ≫ u_X⁻¹` compares
the pivotal isomorphism `φ_X : X ≅ Xᘁᘁ` with the Drinfeld isomorphism `u_X : X ≅ Xᘁᘁ`. This is not
an instance: the twist depends on the chosen pivotal structure. -/
@[instance_reducible]
noncomputable def balancedOfBraidedPivotal : BalancedCategory C where
  twist := NatIso.ofComponents (fun X => pivotalIsoApp X ≪≫ (drinfeldIso X).symm) fun f => by
    simp [pivotalIsoApp_hom_naturality_assoc, drinfeldIso_inv_naturality]
  twist_tensor X Y := by
    -- The Drinfeld isomorphism of `X ⊗ Y` is that of `X` tensored with that of `Y`, after the
    -- inverse double braiding, while the pivotal isomorphism is monoidal.
    have h : (pivotalIsoApp (X ⊗ Y)).hom ≫ (drinfeldIso (X ⊗ Y)).inv =
        ((pivotalIsoApp X).hom ≫ (drinfeldIso X).inv ⊗ₘ (pivotalIsoApp Y).hom ≫
          (drinfeldIso Y).inv) ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
      -- The comparisons below are chained by `Eq.trans` rather than by rewriting, because they
      -- mix `Xᘁᘁ` with `(doubleRightDualFunctor C).obj X`, which agree only up to unfolding.
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc]
      refine (pivotalIsoApp_tensor_hom X Y).trans (Eq.trans ?_
        (congrArg (_ ≫ ·)
          (braiding_hom_comp_braiding_hom_comp_drinfeldIso_tensor_hom X Y)).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      congr 1
      simp
    simpa using h

variable {C}

/-- The twist of a braided pivotal category is the pivotal isomorphism followed by the inverse
Drinfeld isomorphism. -/
@[simp]
theorem balancedOfBraidedPivotal_twist_hom_app (X : C) :
    (balancedOfBraidedPivotal C).twist.hom.app X = (pivotalIsoApp X).hom ≫ (drinfeldIso X).inv :=
  (rfl)

/-- The inverse twist of a braided pivotal category is the Drinfeld isomorphism followed by the
inverse pivotal isomorphism. -/
@[simp]
theorem balancedOfBraidedPivotal_twist_inv_app (X : C) :
    (balancedOfBraidedPivotal C).twist.inv.app X = (drinfeldIso X).hom ≫ (pivotalIsoApp X).inv :=
  (rfl)

open ExactPairing in
/-- Closing the left strand of an inverse self-braiding gives the inverse twist of the chosen
pivotal structure. -/
theorem leftPartialTrace_braiding_inv (X : C) :
    leftPartialTrace (β_ X X).inv = (balancedOfBraidedPivotal C).twist.inv.app X := by
  rw [balancedOfBraidedPivotal_twist_inv_app]
  let t : X ⟶ X := (drinfeldIso X).hom ≫ (pivotalIsoApp X).inv
  let b : 𝟙_ C ⟶ Xᘁ ⊗ X := η_ X Xᘁ ≫ (β_ Xᘁ X).inv
  have hcup : @coevaluation C _ _ Xᘁ X (pivotalExactPairing X) = b ≫ Xᘁ ◁ t := by
    rw [pivotalExactPairing_coevaluation, ← coevaluation_comp_drinfeldIso_hom]
    simp only [b, t, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  -- With `reverseBraiding C`, the braiding on `Y, Z` is the ambient `(β_ Z Y).symm`.
  -- Its hom is therefore the ambient inverse, giving the cup `b` and the inverse crossing.
  have hc : b ▷ X ≫ (α_ Xᘁ X X).hom ≫ Xᘁ ◁ (β_ X X).inv ≫
      (α_ Xᘁ X X).inv ≫ ε_ X Xᘁ ▷ X = 𝟙 (𝟙_ C ⊗ X) :=
    @coevaluation_braiding_comp_braiding_comp_evaluation C _ _ (reverseBraiding C) X Xᘁ _
  rw [leftPartialTrace_def, hcup]
  calc
    _ = (λ_ X).inv ≫ b ▷ X ≫ (α_ Xᘁ X X).hom ≫
        Xᘁ ◁ (t ▷ X ≫ (β_ X X).inv) ≫ (α_ Xᘁ X X).inv ≫ ε_ X Xᘁ ▷ X ≫ (λ_ X).hom := by
      monoidal
    _ = (λ_ X).inv ≫ b ▷ X ≫ (α_ Xᘁ X X).hom ≫ Xᘁ ◁ (β_ X X).inv ≫
        (α_ Xᘁ X X).inv ≫ ((Xᘁ ⊗ X) ◁ t ≫ ε_ X Xᘁ ▷ X) ≫ (λ_ X).hom := by
      rw [braiding_inv_naturality_left]
      monoidal
    _ = ((λ_ X).inv ≫ (b ▷ X ≫ (α_ Xᘁ X X).hom ≫ Xᘁ ◁ (β_ X X).inv ≫
        (α_ Xᘁ X X).inv ≫ ε_ X Xᘁ ▷ X) ≫ (λ_ X).hom) ≫ t := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by rw [hc, Category.id_comp, Iso.inv_hom_id, Category.id_comp]

/-- The Drinfeld isomorphism of the reversed braiding, in terms of the twist of `Xᘁ`. -/
private theorem pivotalIsoApp_hom_comp_rightAdjointMate_twist (X : C) :
    (pivotalIsoApp X).hom ≫ ((balancedOfBraidedPivotal C).twist.hom.app (Xᘁ : C))ᘁ =
      (@drinfeldIso C _ _ (reverseBraiding C) X _ _).hom := by
  let := balancedOfBraidedPivotal C
  -- Take the twists as endomorphisms of `X` and `Xᘁ`, without the identity functor.
  let s : X ⟶ X := BalancedCategory.twist.hom.app X
  let t : (Xᘁ : C) ⟶ (Xᘁ : C) := BalancedCategory.twist.hom.app (Xᘁ : C)
  have hφ : (pivotalIsoApp X).hom = s ≫ (drinfeldIso X).hom := by simp [s, this]
  have ht : (β_ Xᘁ X).inv ≫ ε_ X Xᘁ = (s ⊗ₘ t) ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ :=
    BalancedCategory.inv_braiding_comp _
  -- With `reverseBraiding C`, the braiding on `X, Xᘁ` is `(β_ Xᘁ X).symm`, whose hom is the inverse
  -- crossing.
  have hrev : (@drinfeldIso C _ _ (reverseBraiding C) X _ _).hom ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ =
      (β_ Xᘁ X).inv ≫ ε_ X Xᘁ :=
    @drinfeldIso_hom_comp_evaluation C _ _ (reverseBraiding C) X _ _
  change (pivotalIsoApp X).hom ≫ tᘁ = _
  refine ExactPairing.rightHom_ext (X := (Xᘁ : C)) ?_
  rw [hrev, ht, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, hφ, comp_whiskerRight, Category.assoc,
    drinfeldIso_hom_comp_evaluation, tensorHom_def'_assoc]

/-- **The left partial trace of the self-braiding.** Closing the left strand of a self-braiding
gives the twist of the dual, transported to `X` along the pivotal isomorphism. -/
theorem leftPartialTrace_braiding_hom (X : C) :
    leftPartialTrace (β_ X X).hom = (pivotalIsoApp X).hom ≫
      ((balancedOfBraidedPivotal C).twist.hom.app (Xᘁ : C))ᘁ ≫ (pivotalIsoApp X).inv := by
  -- With `reverseBraiding C`, the braiding on `X, X` is `(β_ X X).symm`, whose inverse is `β_ X X`.
  have h : leftPartialTrace (β_ X X).hom =
      (@balancedOfBraidedPivotal C _ _ (reverseBraiding C) _ _).twist.inv.app X :=
    @leftPartialTrace_braiding_inv C _ _ (reverseBraiding C) _ _ X
  rw [h, @balancedOfBraidedPivotal_twist_inv_app C _ _ (reverseBraiding C),
    ← pivotalIsoApp_hom_comp_rightAdjointMate_twist, Category.assoc]

/-- The mate of the left partial trace of the self-braiding of `X` is the twist of `Xᘁ`. -/
theorem rightAdjointMate_leftPartialTrace_braiding_hom (X : C) :
    (leftPartialTrace (β_ X X).hom)ᘁ = (balancedOfBraidedPivotal C).twist.hom.app (Xᘁ : C) := by
  rw [leftPartialTrace_braiding_hom, comp_rightAdjointMate, comp_rightAdjointMate,
    ← pivotalIsoApp_rightDual, ← pivotalIsoApp_rightDual_inv, Category.assoc,
    ← pivotalIsoApp_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The diagram that closes the right strand of a self-braiding is the twist. -/
private theorem coevaluation_comp_braiding_comp_evaluation_eq_twist (X : C) :
    (ρ_ X).inv ≫ X ◁ η_ X Xᘁ ≫ (α_ X X Xᘁ).inv ≫ (β_ X X).hom ▷ Xᘁ ≫ (α_ X X Xᘁ).hom ≫
      X ◁ @ExactPairing.evaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫ (ρ_ X).hom =
        (balancedOfBraidedPivotal C).twist.hom.app X := by
  rw [balancedOfBraidedPivotal_twist_hom_app, drinfeldIso_inv_eq, pivotalExactPairing_evaluation]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  -- Move the pivotal isomorphism across the braiding and then to the bottom of the strand.
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← braiding_naturality_left, comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- **The right partial trace of the self-braiding**, inside a right trace: closing the right strand
of `f ▷ X ≫ β_{X,X}` leaves `f` followed by the twist. -/
theorem rightTrace_whiskerRight_comp_braiding_hom {X : C} (f : X ⟶ X) :
    rightTrace (f ▷ X ≫ (β_ X X).hom) =
      rightTrace (f ≫ (balancedOfBraidedPivotal C).twist.hom.app X) := by
  rw [rightTrace_whiskerRight_comp, coevaluation_comp_braiding_comp_evaluation_eq_twist]

/-- **The right partial trace of the inverse self-braiding**, inside a right trace: closing the
right strand of `f ▷ X ≫ β_{X,X}⁻¹` leaves `f` followed by the inverse twist of `Xᘁ`, transported to
`X` along the pivotal isomorphism. -/
theorem rightTrace_whiskerRight_comp_braiding_inv {X : C} (f : X ⟶ X) :
    rightTrace (f ▷ X ≫ (β_ X X).inv) = rightTrace (f ≫ (pivotalIsoApp X).hom ≫
      ((balancedOfBraidedPivotal C).twist.inv.app (Xᘁ : C))ᘁ ≫ (pivotalIsoApp X).inv) := by
  -- With `reverseBraiding C`, the braiding on `X, X` is `(β_ X X).symm`, whose hom is the
  -- inverse crossing.
  have h : rightTrace (f ▷ X ≫ (β_ X X).inv) =
      rightTrace (f ≫ (@balancedOfBraidedPivotal C _ _ (reverseBraiding C) _ _).twist.hom.app X) :=
    @rightTrace_whiskerRight_comp_braiding_hom C _ _ (reverseBraiding C) _ _ X f
  have h' : ((balancedOfBraidedPivotal C).twist.inv.app (Xᘁ : C))ᘁ ≫ (pivotalIsoApp X).inv =
      (@drinfeldIso C _ _ (reverseBraiding C) X _ _).inv := by
    rw [← cancel_epi (@drinfeldIso C _ _ (reverseBraiding C) X _ _).hom, Iso.hom_inv_id,
      ← pivotalIsoApp_hom_comp_rightAdjointMate_twist, Category.assoc,
      ← comp_rightAdjointMate_assoc, Iso.inv_hom_id_app]
    simp
  rw [h, @balancedOfBraidedPivotal_twist_hom_app C _ _ (reverseBraiding C), h']

/-- The right trace of the self-braiding is the right trace of the twist. -/
theorem rightTrace_braiding_hom (X : C) :
    rightTrace (β_ X X).hom = rightTrace ((balancedOfBraidedPivotal C).twist.hom.app X) := by
  simpa only [id_whiskerRight, Category.id_comp] using
    rightTrace_whiskerRight_comp_braiding_hom (𝟙 X)

end Braided

/-- In a symmetric rigid category with its canonical pivotal structure, the twist is the
identity. -/
theorem balancedOfBraidedPivotal_twist_eq_refl [SymmetricCategory C] [RigidCategory C] :
    (balancedOfBraidedPivotal C).twist = Iso.refl (𝟭 C) := by
  ext X
  simp

end TauCeti
