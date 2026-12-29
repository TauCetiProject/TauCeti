/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Biproducts
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Simple
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
public import TauCeti.Data.ZMod.Two

/-!
# Invertible objects of a twisted graded category

For a group `G` and any commutative coefficient ring, the graded line `δ_g` is invertible, with
tensor inverse `δ_{g⁻¹}` on both sides (`TauCeti.VecTwisted.deltaTensorInvIso` and
`TauCeti.VecTwisted.invDeltaTensorIso`). Over a field the graded lines are exactly the invertible
objects of `VecTwisted k G c`, each in a unique degree
(`TauCeti.VecTwisted.isInvertible_iff_existsUnique_nonempty_iso_delta`), since an invertible
object is simple when the unit is.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

section CommRing

variable {R G : Type u} [CommRing R] [Group G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) R}

/-- The line in degree `g⁻¹` is a right tensor inverse to the line in degree `g`. -/
def deltaTensorInvIso (g : G) : delta (c := c) g ⊗ delta g⁻¹ ≅ 𝟙_ (VecTwisted R G c) :=
  deltaTensorIso g g⁻¹ ≪≫ eqToIso (congrArg delta (mul_inv_cancel g)) ≪≫ tensorUnitIsoDelta.symm

/-- `TauCeti.VecTwisted.deltaTensorInvIso` is graded multiplication `δ_g ⊗ δ_{g⁻¹} ≅ δ_1`
followed by the identification of `δ_1` with the unit. -/
@[simp]
theorem deltaTensorInvIso_hom (g : G) :
    (deltaTensorInvIso (c := c) g).hom = (deltaTensorIso g g⁻¹).hom ≫
      eqToHom (congrArg delta (mul_inv_cancel g)) ≫ tensorUnitIsoDelta.inv :=
  (rfl)

/-- The inverse of `TauCeti.VecTwisted.deltaTensorInvIso` identifies the unit with `δ_1`, followed
by the inverse of graded multiplication `δ_g ⊗ δ_{g⁻¹} ≅ δ_1`. -/
@[simp]
theorem deltaTensorInvIso_inv (g : G) :
    (deltaTensorInvIso (c := c) g).inv = tensorUnitIsoDelta.hom ≫
      eqToHom (congrArg delta (mul_inv_cancel g).symm) ≫ (deltaTensorIso g g⁻¹).inv := by
  simp [deltaTensorInvIso]

/-- The line in degree `g⁻¹` is a left tensor inverse to the line in degree `g`. -/
def invDeltaTensorIso (g : G) : delta (c := c) g⁻¹ ⊗ delta g ≅ 𝟙_ (VecTwisted R G c) :=
  deltaTensorIso g⁻¹ g ≪≫ eqToIso (congrArg delta (inv_mul_cancel g)) ≪≫ tensorUnitIsoDelta.symm

/-- `TauCeti.VecTwisted.invDeltaTensorIso` is graded multiplication `δ_{g⁻¹} ⊗ δ_g ≅ δ_1`
followed by the identification of `δ_1` with the unit. -/
@[simp]
theorem invDeltaTensorIso_hom (g : G) :
    (invDeltaTensorIso (c := c) g).hom = (deltaTensorIso g⁻¹ g).hom ≫
      eqToHom (congrArg delta (inv_mul_cancel g)) ≫ tensorUnitIsoDelta.inv :=
  (rfl)

/-- The inverse of `TauCeti.VecTwisted.invDeltaTensorIso` identifies the unit with `δ_1`, followed
by the inverse of graded multiplication `δ_{g⁻¹} ⊗ δ_g ≅ δ_1`. -/
@[simp]
theorem invDeltaTensorIso_inv (g : G) :
    (invDeltaTensorIso (c := c) g).inv = tensorUnitIsoDelta.hom ≫
      eqToHom (congrArg delta (inv_mul_cancel g).symm) ≫ (deltaTensorIso g⁻¹ g).inv := by
  simp [invDeltaTensorIso]

/-- Every graded line in a group degree is invertible. -/
instance isInvertible_delta (g : G) : IsInvertible (delta (c := c) g) :=
  IsInvertible.of_tensorIso (deltaTensorInvIso g) (invDeltaTensorIso g)

/-- The chosen right dual of a graded line is invertible. Its identification with the line in
the inverse degree is `TauCeti.VecTwisted.rightDualDeltaIso`. -/
theorem isInvertible_rightDual_delta (g : G) : IsInvertible (delta (c := c) g)ᘁ :=
  (isInvertible_rightDual_iff _).mpr inferInstance

section CyclicTwo

local notation "σ" => Multiplicative.ofAdd (1 : ZMod 2)

variable {R₀ : Type} [CommRing R₀]
  {c₂ : GradedObject.TwistingCocycle (Additive (Multiplicative (ZMod 2))) R₀}

/-- For the cyclic group of order two, the nontrivial graded line is its own tensor inverse. -/
def cyclicTwoDeltaSelfTensorIso :
    delta (c := c₂) σ ⊗ delta σ ≅ 𝟙_ (VecTwisted R₀ (Multiplicative (ZMod 2)) c₂) :=
  deltaTensorIso σ σ ≪≫ eqToIso (congrArg delta ofAdd_one_mul_ofAdd_one) ≪≫
    tensorUnitIsoDelta.symm

/-- `TauCeti.VecTwisted.cyclicTwoDeltaSelfTensorIso` is graded multiplication `δ_σ ⊗ δ_σ ≅ δ_1`
followed by the identification of `δ_1` with the unit. -/
@[simp]
theorem cyclicTwoDeltaSelfTensorIso_hom :
    (cyclicTwoDeltaSelfTensorIso (c₂ := c₂)).hom = (deltaTensorIso σ σ).hom ≫
      eqToHom (congrArg delta ofAdd_one_mul_ofAdd_one) ≫ tensorUnitIsoDelta.inv :=
  (rfl)

/-- The inverse of `TauCeti.VecTwisted.cyclicTwoDeltaSelfTensorIso` identifies the unit with
`δ_1`, followed by the inverse of graded multiplication `δ_σ ⊗ δ_σ ≅ δ_1`. -/
@[simp]
theorem cyclicTwoDeltaSelfTensorIso_inv :
    (cyclicTwoDeltaSelfTensorIso (c₂ := c₂)).inv = tensorUnitIsoDelta.hom ≫
      eqToHom (congrArg delta ofAdd_one_mul_ofAdd_one).symm ≫ (deltaTensorIso σ σ).inv := by
  simp [cyclicTwoDeltaSelfTensorIso]

end CyclicTwo

end CommRing

section Field

variable {k G : Type u} [Field k]

/-- A biproduct of two graded lines over a field is not invertible. -/
theorem not_isInvertible_biprod_delta [Monoid G] [DecidableEq G]
    {c : GradedObject.TwistingCocycle (Additive G) k} (g h : G) :
    ¬ IsInvertible (delta (c := c) g ⊞ delta h) :=
  not_isInvertible_biprod (Simple.not_isZero _) (Simple.not_isZero _)

/-- An object of a twisted graded category over a field is invertible exactly when it is a
graded line, in a unique degree. -/
theorem isInvertible_iff_existsUnique_nonempty_iso_delta [Group G] [DecidableEq G]
    {c : GradedObject.TwistingCocycle (Additive G) k} (X : VecTwisted k G c) :
    IsInvertible X ↔ ∃! g, Nonempty (X ≅ delta g) := by
  refine ⟨fun _ ↦ ?_, fun ⟨g, ⟨e⟩, _⟩ ↦ .of_iso e.symm⟩
  have : Simple X := IsInvertible.simple X
  exact existsUnique_nonempty_iso_delta X

end Field

end TauCeti.VecTwisted
