/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.SignedCup
public import TauCeti.CategoryTheory.Dagger.UnitaryDual
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# The sign of an isomorphism to the right dual

For a self-duality `r : X ≅ Xᘁ`, write `bar r` for the right mate of the dagger of its
forward map. Then `bar r ∘ r = s φ_X`, with `φ_X` the dagger comparison to the double dual,
is precisely the signed zigzag equation for the cup obtained by applying the inverse of
`r` to the second leg of the coevaluation. The correspondence works for arbitrary
isomorphisms, even when the chosen dualities do not form a unitary dual functor.

For a unitary self-duality, the sign equation says that pivotal transposition multiplies
the isomorphism by the sign. For a unitary dual functor and an object with scalar
endomorphisms, transposition squares to the identity, so such a sign always exists.
We use the convention of the zigzag equation, opposite to the sign parameter in
S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
§2.5.
-/

public section

open CategoryTheory MonoidalCategory CategoryTheory.ExactPairing TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

section Comparison

variable {X : C} [HasRightDual X] [HasRightDual (Xᘁ : C)] {s : ℤˣ}

namespace CategoryTheory.Iso

/-- A self-duality has sign `s` if its composite with its conjugate is `s` times the
canonical dagger comparison to the double dual. Unitarity is a separate condition. -/
def IsSignedSelfDuality (r : X ≅ Xᘁ) (s : ℤˣ) : Prop :=
  r.hom ≫ (dagger r.hom)ᘁ = (s : ℤ) • (daggerPivotalIsoApp X).hom

omit [MonoidalPreadditive C] in
/-- The signed equation in terms of the right mate of the dagger. -/
theorem isSignedSelfDuality_iff (r : X ≅ Xᘁ) :
    r.IsSignedSelfDuality s ↔
      r.hom ≫ (dagger r.hom)ᘁ = (s : ℤ) • (daggerPivotalIsoApp X).hom := Iff.rfl

/-- The sign of a self-duality is the zigzag sign of its cup. -/
theorem isSignedSelfDuality_iff_isSignedCup (r : X ≅ Xᘁ) :
    r.IsSignedSelfDuality s ↔ IsSignedCup s (η_ X Xᘁ ≫ X ◁ r.inv) := by
  let : ExactPairing X X := exactPairingCongrRight r
  rw [isSignedSelfDuality_iff, IsSignedCup.iff_evaluation_eq
    (exactPairingCongrRight_coevaluation r), exactPairingCongrRight_evaluation]
  -- Evaluate the two maps to the double dual. On the cup side, precomposition
  -- cancels the dagger of the inverse on the second tensor factor.
  let contract (f : X ⟶ ((Xᘁ : C)ᘁ : C)) :=
    f ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  have inj : Function.Injective contract := fun _ _ h ↦ rightHom_ext (X := Xᘁ) h
  rw [← inj.eq_iff, ← cancel_epi (X ◁ dagger r.hom)]
  have hd : dagger r.hom ≫ dagger r.inv = 𝟙 _ := by rw [← dagger_comp, inv_hom_id, dagger_id]
  simp only [contract, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    zsmul_whiskerRight, Preadditive.zsmul_comp, daggerPivotalIsoApp_hom_whiskerRight_evaluation,
    whisker_exchange_assoc, dagger_comp, dagger_whiskerLeft, Preadditive.comp_zsmul,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hd,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

omit [MonoidalPreadditive C] in
/-- For a unitary self-duality the sign equation says that pivotal transposition acts
by the sign. -/
theorem isSignedSelfDuality_iff_transpose (r : X ≅ Xᘁ) (hr : IsUnitary r.hom) :
    r.IsSignedSelfDuality s ↔
      (daggerPivotalIsoApp X).hom ≫ r.homᘁ = (s : ℤ) • r.hom := by
  rw [isSignedSelfDuality_iff, ← cancel_mono (r.rightAdjointMate.hom),
    rightAdjointMate_hom, Category.assoc, ← comp_rightAdjointMate, hr.hom_dagger_id,
    rightAdjointMate_id, Category.comp_id, Preadditive.zsmul_comp]
  rw [eq_comm, ← Units.smul_def, smul_eq_iff_eq_inv_smul, Int.units_inv_eq_self, Units.smul_def]

end CategoryTheory.Iso

namespace TauCeti

variable [DaggerPreadditive C] {R : 𝟙_ C ⟶ X ⊗ X}

omit [HasRightDual (Xᘁ : C)] in
/-- The comparison of the self-pairing of a signed cup with the chosen duality
recovers the cup on transporting the second leg of the coevaluation. -/
@[simp] theorem IsSignedCup.coevaluation_comp_whiskerLeft_rightDualIso_inv
    (h : IsSignedCup s R) :
    η_ X Xᘁ ≫ X ◁ (rightDualIso h.exactPairing HasRightDual.exact).inv = R := by
  rw [rightDualIso_inv, ← rightDualIso_hom, coevaluation_comp_whiskerLeft_rightDualIso_hom,
    h.exactPairing_coevaluation]

/-- The self-duality determined by a signed cup has the same sign. -/
theorem IsSignedCup.isSignedSelfDuality (h : IsSignedCup s R) :
    (rightDualIso h.exactPairing HasRightDual.exact).IsSignedSelfDuality s := by
  rw [Iso.isSignedSelfDuality_iff_isSignedCup, h.coevaluation_comp_whiskerLeft_rightDualIso_inv]
  exact h

/-- Signed self-dualities correspond bijectively to cups with the given zigzag sign. -/
noncomputable def signedSelfDualityEquiv (X : C) [HasRightDual X] [HasRightDual (Xᘁ : C)]
    (s : ℤˣ) : {r : X ≅ Xᘁ // r.IsSignedSelfDuality s} ≃
      {R : 𝟙_ C ⟶ X ⊗ X // IsSignedCup s R} where
  toFun r := ⟨_, r.val.isSignedSelfDuality_iff_isSignedCup.mp r.property⟩
  invFun R := ⟨_, R.property.isSignedSelfDuality⟩
  left_inv r := by
    apply Subtype.ext
    apply Iso.ext_inv
    apply rightDualHom_ext (X := X)
    have h := r.val.isSignedSelfDuality_iff_isSignedCup.mp r.property
    exact h.coevaluation_comp_whiskerLeft_rightDualIso_inv
  right_inv R := Subtype.ext R.property.coevaluation_comp_whiskerLeft_rightDualIso_inv

/-- The forward bijection transports the coevaluation along the inverse self-duality. -/
@[simp] theorem signedSelfDualityEquiv_apply (r : {r : X ≅ Xᘁ // r.IsSignedSelfDuality s}) :
    (signedSelfDualityEquiv X s r).val = η_ X Xᘁ ≫ X ◁ r.val.inv := (rfl)

/-- The inverse bijection compares the two right duals of `X`. -/
@[simp] theorem signedSelfDualityEquiv_symm_apply
    (R : {R : 𝟙_ C ⟶ X ⊗ X // IsSignedCup s R}) :
    ((signedSelfDualityEquiv X s).symm R).val =
      rightDualIso R.property.exactPairing HasRightDual.exact := (rfl)

end TauCeti

end Comparison

namespace CategoryTheory.Iso

section Transport

variable {X Y : C} [HasRightDual X] [HasRightDual Y]

omit [DaggerMonoidalCategory C] [Preadditive C] [MonoidalPreadditive C] [DaggerCategory C] in
/-- Transporting a self-duality by an isomorphism transports both legs of its cup. -/
theorem coevaluation_comp_whiskerLeft_selfDuality_inv (r : X ≅ Xᘁ) (e : X ≅ Y) :
    η_ Y Yᘁ ≫ Y ◁ (e.symm ≪≫ r ≪≫ e.symm.rightAdjointMate).inv =
      (η_ X Xᘁ ≫ X ◁ r.inv) ≫ (e.hom ⊗ₘ e.hom) := by
  simp only [trans_inv, rightAdjointMate_inv, symm_inv, MonoidalCategory.whiskerLeft_comp,
    coevaluation_comp_rightAdjointMate_assoc, tensorHom_def, Category.assoc,
    whisker_exchange_assoc]

/-- Unitary change of object preserves the sign of a self-duality. -/
theorem IsSignedSelfDuality.unitary_congr [HasRightDual (Xᘁ : C)] [HasRightDual (Yᘁ : C)]
    {r : X ≅ Xᘁ} {s : ℤˣ} (h : r.IsSignedSelfDuality s) (e : X ≅ Y) (he : IsUnitary e.hom) :
    (e.symm ≪≫ r ≪≫ e.symm.rightAdjointMate).IsSignedSelfDuality s := by
  rw [isSignedSelfDuality_iff_isSignedCup, coevaluation_comp_whiskerLeft_selfDuality_inv]
  exact (r.isSignedSelfDuality_iff_isSignedCup.mp h).unitary_congr e he

end Transport

section Sign

variable {X : C} [RightRigidCategory C] [IsUnitaryDualFunctor C]

/-- A unitary self-duality of an object with scalar endomorphisms has a sign.
The dual functor supplies the pivotal structure for which transposition squares to one. -/
theorem exists_isSignedSelfDuality_of_surjective {k : Type*} [Field k] [Linear k C]
    [MonoidalLinear k C] (r : X ≅ Xᘁ) (hr : IsUnitary r.hom)
    (hX : Function.Surjective (algebraMap k (End X))) :
    ∃ s : ℤˣ, r.IsSignedSelfDuality s := by
  obtain ⟨a, ha⟩ := r.exists_smul_hom_eq_of_surjective hX
    ((daggerPivotalIsoApp X).hom ≫ r.homᘁ)
  by_cases hz : r.hom = 0
  · exact ⟨1, (r.isSignedSelfDuality_iff_transpose hr).2 (by rw [← ha, hz, smul_zero, smul_zero])⟩
  have dual : (daggerPivotalIsoApp (Xᘁ : C)).hom = ((daggerPivotalIsoApp X).inv)ᘁ := by
    -- The double dual functor acts on objects by taking the chosen right dual twice.
    simpa only [daggerPivotalIso_hom_app, daggerPivotalIso_inv_app] using!
      (daggerPivotalIso C).hom_app_rightDual_of_doubleRightDual X
  have hsq : a ^ 2 = 1 := by
    apply smul_left_injective k hz
    calc
      (a ^ 2) • r.hom = (daggerPivotalIsoApp X).hom ≫ (a • r.hom)ᘁ := by
        rw [sq, mul_smul, rightAdjointMate_smul, Linear.comp_smul, ← ha]
      _ = r.hom := by
        rw [ha, comp_rightAdjointMate, ← Category.assoc, ← daggerPivotalIsoApp_hom_naturality]
        simp only [Category.assoc, dual, ← comp_rightAdjointMate, hom_inv_id,
          rightAdjointMate_id, Category.comp_id]
      _ = (1 : k) • r.hom := (one_smul _ _).symm
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact ⟨1, (r.isSignedSelfDuality_iff_transpose hr).2 (by simp [← ha, h])⟩
  · exact ⟨-1, (r.isSignedSelfDuality_iff_transpose hr).2 (by simp [← ha, h])⟩

end Sign

end CategoryTheory.Iso

namespace TauCeti.IsSignedCup

variable [DaggerPreadditive C] {X : C} {s : ℤˣ} {R : 𝟙_ C ⟶ X ⊗ X}

/-- Standardness of a signed cup says that closing an endomorphism on the first or
the second leg gives the same result. The two signs in the second closure cancel. -/
theorem isStandard_iff (h : IsSignedCup s R) :
    h.exactPairing.IsStandard ↔
      ∀ f : X ⟶ X, R ≫ f ▷ X ≫ dagger R = R ≫ X ◁ f ≫ dagger R := by
  simp only [ExactPairing.isStandard_iff, exactPairing_coevaluation, exactPairing_evaluation,
    dagger_zsmul, dagger_dagger, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
    Int.units_coe_mul_self, one_smul]

/-- A signed cup on an object with scalar endomorphisms is automatically standard. -/
theorem isStandard_of_surjective {k : Type*} [CommSemiring k] [Linear k C] [MonoidalLinear k C]
    (h : IsSignedCup s R) (hX : Function.Surjective (algebraMap k (End X))) :
    h.exactPairing.IsStandard := by
  rw [h.exactPairing.isStandard_iff_of_surjective hX]
  simp [smul_smul, Int.units_coe_mul_self]

end TauCeti.IsSignedCup
