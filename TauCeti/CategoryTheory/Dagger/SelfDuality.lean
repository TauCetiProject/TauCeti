/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.SignedCup
public import TauCeti.CategoryTheory.Dagger.UnitaryDual
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Simple
public import TauCeti.CategoryTheory.Monoidal.Pivotal.SelfDuality

/-!
# The sign of an isomorphism to the right dual

For a self-duality `r : X ≅ Xᘁ`, write `bar r` for the right mate of the dagger of its
forward map. Then `bar r ∘ r = s φ_X`, with `φ_X` the dagger comparison to the double dual,
is precisely the signed zigzag equation for the cup obtained by applying the inverse of
`r` to the second leg of the coevaluation. The correspondence works for arbitrary
isomorphisms, even when the chosen dualities do not form a unitary dual functor.

For a unitary self-duality, the sign equation says that pivotal transposition multiplies
the isomorphism by the sign. We use the pivotal structure of a unitary dual functor
following D. Penneys, *Unitary dual functors for unitary multitensor categories*.
When the category is linear over a field and tensoring is linear in both variables,
an object with scalar endomorphisms thus admits a sign for every unitary self-duality.
That sign is the second Frobenius–Schur indicator `ν₂(X)` of the pivotal structure of the
unitary dual functor, so it does not depend on the chosen unitary self-duality: through
`Hom(𝟙, X ⊗ X) ≅ Hom(Xᘁ, X)`, a line, the indicator is the trace of pivotal transposition,
which multiplies the inverse of the self-duality by its sign. The indicator is that of
S.-H. Ng and P. Schauenburg, *Higher Frobenius–Schur indicators for pivotal categories*.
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
  rw [isSignedSelfDuality_iff, r.dagger_hom_eq_inv_of_isUnitary hr,
    ← rightAdjointMate_inv, Iso.comp_inv_eq, rightAdjointMate_hom, Preadditive.zsmul_comp]
  rw [eq_comm, ← Units.smul_def, smul_eq_iff_eq_inv_smul, Int.units_inv_eq_self, Units.smul_def]

end CategoryTheory.Iso

namespace TauCeti

variable [DaggerPreadditive C] {R : 𝟙_ C ⟶ X ⊗ X}

/-- The self-duality determined by a signed cup has the same sign. -/
@[simp] theorem IsSignedCup.isSignedSelfDuality (h : IsSignedCup s R) :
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

/-- Unitary change of object preserves the sign of a self-duality. -/
theorem IsSignedSelfDuality.unitary_congr [HasRightDual (Xᘁ : C)] [HasRightDual (Yᘁ : C)]
    {r : X ≅ Xᘁ} {s : ℤˣ} (h : r.IsSignedSelfDuality s) (e : X ≅ Y) (he : IsUnitary e.hom) :
    (e.symm ≪≫ r ≪≫ e.symm.rightAdjointMate).IsSignedSelfDuality s := by
  rw [isSignedSelfDuality_iff_isSignedCup, coevaluation_comp_whiskerLeft_selfDuality_inv]
  exact (r.isSignedSelfDuality_iff_isSignedCup.mp h).unitary_congr e he

end Transport

section Sign

variable {X : C} [RightRigidCategory C] [IsUnitaryDualFunctor C]

/-- For a unitary dual functor, a unitary self-duality of an object with scalar
endomorphisms has a sign if the category is linear over a field and tensoring is
linear in both variables. -/
theorem exists_isSignedSelfDuality_of_surjective {k : Type*} [Field k] [Linear k C]
    [MonoidalLinear k C] (r : X ≅ Xᘁ) (hr : IsUnitary r.hom)
    (hX : Function.Surjective (algebraMap k (End X))) :
    ∃ s : ℤˣ, r.IsSignedSelfDuality s := by
  obtain ⟨s, hs⟩ := (daggerPivotalIso C).exists_sign_pivotalTranspose_of_surjective r hX
  rw [daggerPivotalIso_hom_app] at hs
  exact ⟨s, (r.isSignedSelfDuality_iff_transpose hr).2 hs⟩

end Sign

section FrobeniusSchur

variable [RigidCategory C] [IsUnitaryDualFunctor C] {X : C}

attribute [local instance] pivotalCategoryOfUnitaryDual

/-- For a unitary dual functor, the sign of a unitary self-duality of an object whose
endomorphisms are the scalars is the second Frobenius–Schur indicator of that object, for the
pivotal structure of the unitary dual functor. -/
theorem IsSignedSelfDuality.frobeniusSchurIndicator_two_eq {k : Type*} [CommRing k] [Linear k C]
    [MonoidalLinear k C] {r : X ≅ Xᘁ} {s : ℤˣ} (h : r.IsSignedSelfDuality s) (hr : IsUnitary r.hom)
    (hX : Function.Bijective (algebraMap k (End X))) :
    frobeniusSchurIndicator k X 2 = s := by
  refine r.frobeniusSchurIndicator_two_eq_of_pivotalTranspose ?_ hX
  rw [pivotalIsoApp_pivotalCategoryOfUnitaryDual, Int.cast_smul_eq_zsmul]
  exact (r.isSignedSelfDuality_iff_transpose hr).mp h

/-- For a unitary dual functor, a unitary self-duality of an object whose endomorphisms are
the scalars has sign `s` exactly when the second Frobenius–Schur indicator of the object is `s`. -/
theorem isSignedSelfDuality_iff_frobeniusSchurIndicator_two_eq {k : Type*} [CommRing k] [Linear k C]
    [MonoidalLinear k C] (r : X ≅ Xᘁ) (hr : IsUnitary r.hom)
    (hX : Function.Bijective (algebraMap k (End X))) {s : ℤˣ} :
    r.IsSignedSelfDuality s ↔ frobeniusSchurIndicator k X 2 = s := by
  refine ⟨fun h ↦ h.frobeniusSchurIndicator_two_eq hr hX, fun h ↦ ?_⟩
  -- Transposition multiplies `r` by some scalar `c`, which is then the indicator.
  obtain ⟨c, hc⟩ := r.exists_smul_hom_eq_of_surjective hX.2 ((pivotalIsoApp X).hom ≫ r.homᘁ)
  rw [r.frobeniusSchurIndicator_two_eq_of_pivotalTranspose hc.symm hX] at h
  rw [r.isSignedSelfDuality_iff_transpose hr, ← pivotalIsoApp_pivotalCategoryOfUnitaryDual,
    ← hc, h, Int.cast_smul_eq_zsmul]

end FrobeniusSchur

end CategoryTheory.Iso
