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

For any commutative coefficient ring, graded lines `δ_g` and `δ_h` with `g * h = 1` tensor to the
unit (`TauCeti.VecTwisted.deltaTensorIsoOfMulEqOne`), so a line in a unit degree is invertible
(`TauCeti.VecTwisted.isInvertible_delta_of_isUnit`). For a group `G` the line `δ_g` has tensor
inverse `δ_{g⁻¹}` on both sides (`TauCeti.VecTwisted.deltaTensorInvIso` and
`TauCeti.VecTwisted.invDeltaTensorIso`). Over a nontrivial ring a biproduct of two graded lines is
never invertible (`TauCeti.VecTwisted.not_isInvertible_biprod_delta`): a scalar acts on every
component as multiplication by one coefficient (`TauCeti.VecTwisted.scalarRightHom_hom_apply`),
so it cannot be the identity on one summand and zero on the other. For a group grading and a
field, the graded lines are exactly the invertible objects of `VecTwisted k G c`, each in a unique
degree (`TauCeti.VecTwisted.isInvertible_iff_existsUnique_nonempty_iso_delta`), since an
invertible object is simple when the unit is.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

section CommRing

variable {R G : Type u} [CommRing R] [DecidableEq G]

section Monoid

variable [Monoid G] {c : GradedObject.TwistingCocycle (Additive G) R}

/-- Graded lines in degrees `g` and `h` with `g * h = 1` tensor to the unit. -/
def deltaTensorIsoOfMulEqOne (g h : G) (p : g * h = 1) :
    delta (c := c) g ⊗ delta h ≅ 𝟙_ (VecTwisted R G c) :=
  deltaTensorIso g h ≪≫ eqToIso (congrArg delta p) ≪≫ tensorUnitIsoDelta.symm

/-- `TauCeti.VecTwisted.deltaTensorIsoOfMulEqOne` is graded multiplication `δ_g ⊗ δ_h ≅ δ_1`
followed by the identification of `δ_1` with the unit. -/
@[simp]
theorem deltaTensorIsoOfMulEqOne_hom (g h : G) (p : g * h = 1) :
    (deltaTensorIsoOfMulEqOne (c := c) g h p).hom = (deltaTensorIso g h).hom ≫
      eqToHom (congrArg delta p) ≫ tensorUnitIsoDelta.inv :=
  (rfl)

/-- The inverse of `TauCeti.VecTwisted.deltaTensorIsoOfMulEqOne` identifies the unit with `δ_1`,
followed by the inverse of graded multiplication `δ_g ⊗ δ_h ≅ δ_1`. -/
@[simp]
theorem deltaTensorIsoOfMulEqOne_inv (g h : G) (p : g * h = 1) :
    (deltaTensorIsoOfMulEqOne (c := c) g h p).inv = tensorUnitIsoDelta.hom ≫
      eqToHom (congrArg delta p.symm) ≫ (deltaTensorIso g h).inv := by
  simp [deltaTensorIsoOfMulEqOne]

/-- A graded line in a unit degree is invertible. -/
theorem isInvertible_delta_of_isUnit {g : G} (hg : IsUnit g) : IsInvertible (delta (c := c) g) := by
  obtain ⟨u, rfl⟩ := hg
  exact .of_tensorIso (deltaTensorIsoOfMulEqOne _ _ u.mul_inv)
    (deltaTensorIsoOfMulEqOne _ _ u.inv_mul)

/-- A scalar acts on every component of an object of `Vec^ω_G` as multiplication by its value on
the unit element of the unit. -/
theorem scalarRightHom_hom_apply (r : End (𝟙_ (VecTwisted R G c))) (X : VecTwisted R G c)
    {n : Additive G} (x : X.obj n) :
    (((TauCeti.scalarRightHom X r).asHom.hom n).hom x) =
      unitCoeff ((r.asHom.hom 0).hom (unitCoeff.symm 1)) • x := by
  rw [TauCeti.scalarRightHom_apply_asHom, comp_hom_hom_apply, comp_hom_hom_apply,
    rightUnitor_inv_hom_apply, whiskerLeft_hom_tmul, rightUnitor_hom_hom_tmul]

/-- Over a nontrivial ring a biproduct of two graded lines is not invertible: a scalar acting on
it as the projection onto `δ_g` would act on the generators of `δ_g` and of `δ_h` by one
coefficient, equal to both `1` and `0`. -/
@[simp]
theorem not_isInvertible_biprod_delta [Nontrivial R] (g h : G) :
    ¬ IsInvertible (delta (c := c) g ⊞ delta h) := fun _ ↦ by
  obtain ⟨r, h₁, h₀⟩ :=
    IsInvertible.exists_scalarRightHom_biprod (X := delta (c := c) g) (Y := delta h)
  -- The coefficient by which `r` acts, read off at the generator of a line.
  have key (l : G) (f : delta (c := c) l ⟶ delta l)
      (hf : (TauCeti.scalarRightHom (delta (c := c) l) r).asHom = f) :
      unitCoeff ((r.asHom.hom 0).hom (unitCoeff.symm 1)) =
        (deltaObjIso (c := c) l _ rfl).toLinearEquiv ((f.hom (Additive.ofMul l)).hom
          ((deltaObjIso (c := c) l _ rfl).toLinearEquiv.symm 1)) := by
    rw [← hf, scalarRightHom_hom_apply, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul,
      mul_one]
  have e₁ := key g _ h₁
  have e₀ := key h _ h₀
  simp only [id_hom_hom_apply, LinearEquiv.apply_symm_apply] at e₁
  simp only [ObjectProperty.zero_hom, TwistedGradedObject.zero_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply, map_zero] at e₀
  exact one_ne_zero (e₁.symm.trans e₀)

end Monoid

section Group

variable [Group G] {c : GradedObject.TwistingCocycle (Additive G) R}

/-- The line in degree `g⁻¹` is a right tensor inverse to the line in degree `g`. -/
def deltaTensorInvIso (g : G) : delta (c := c) g ⊗ delta g⁻¹ ≅ 𝟙_ (VecTwisted R G c) :=
  deltaTensorIsoOfMulEqOne g g⁻¹ (mul_inv_cancel g)

/-- `TauCeti.VecTwisted.deltaTensorInvIso` is graded multiplication `δ_g ⊗ δ_{g⁻¹} ≅ δ_1`
followed by the identification of `δ_1` with the unit. -/
@[simp]
theorem deltaTensorInvIso_hom (g : G) :
    (deltaTensorInvIso (c := c) g).hom = (deltaTensorIso g g⁻¹).hom ≫
      eqToHom (congrArg delta (mul_inv_cancel g)) ≫ tensorUnitIsoDelta.inv :=
  deltaTensorIsoOfMulEqOne_hom g g⁻¹ (mul_inv_cancel g)

/-- The inverse of `TauCeti.VecTwisted.deltaTensorInvIso` identifies the unit with `δ_1`, followed
by the inverse of graded multiplication `δ_g ⊗ δ_{g⁻¹} ≅ δ_1`. -/
@[simp]
theorem deltaTensorInvIso_inv (g : G) :
    (deltaTensorInvIso (c := c) g).inv = tensorUnitIsoDelta.hom ≫
      eqToHom (congrArg delta (mul_inv_cancel g).symm) ≫ (deltaTensorIso g g⁻¹).inv :=
  deltaTensorIsoOfMulEqOne_inv g g⁻¹ (mul_inv_cancel g)

/-- The line in degree `g⁻¹` is a left tensor inverse to the line in degree `g`. -/
def invDeltaTensorIso (g : G) : delta (c := c) g⁻¹ ⊗ delta g ≅ 𝟙_ (VecTwisted R G c) :=
  deltaTensorIsoOfMulEqOne g⁻¹ g (inv_mul_cancel g)

/-- `TauCeti.VecTwisted.invDeltaTensorIso` is graded multiplication `δ_{g⁻¹} ⊗ δ_g ≅ δ_1`
followed by the identification of `δ_1` with the unit. -/
@[simp]
theorem invDeltaTensorIso_hom (g : G) :
    (invDeltaTensorIso (c := c) g).hom = (deltaTensorIso g⁻¹ g).hom ≫
      eqToHom (congrArg delta (inv_mul_cancel g)) ≫ tensorUnitIsoDelta.inv :=
  deltaTensorIsoOfMulEqOne_hom g⁻¹ g (inv_mul_cancel g)

/-- The inverse of `TauCeti.VecTwisted.invDeltaTensorIso` identifies the unit with `δ_1`, followed
by the inverse of graded multiplication `δ_{g⁻¹} ⊗ δ_g ≅ δ_1`. -/
@[simp]
theorem invDeltaTensorIso_inv (g : G) :
    (invDeltaTensorIso (c := c) g).inv = tensorUnitIsoDelta.hom ≫
      eqToHom (congrArg delta (inv_mul_cancel g).symm) ≫ (deltaTensorIso g⁻¹ g).inv :=
  deltaTensorIsoOfMulEqOne_inv g⁻¹ g (inv_mul_cancel g)

/-- Every graded line in a group degree is invertible. -/
instance isInvertible_delta (g : G) : IsInvertible (delta (c := c) g) :=
  isInvertible_delta_of_isUnit (Group.isUnit g)

/-- The chosen right dual of a graded line is invertible. Its identification with the line in
the inverse degree is `TauCeti.VecTwisted.rightDualDeltaIso`. -/
theorem isInvertible_rightDual_delta (g : G) : IsInvertible (delta (c := c) g)ᘁ :=
  (isInvertible_rightDual_iff _).mpr inferInstance

end Group

-- For the cyclic group of order two, the nontrivial graded line is its own tensor inverse.
example {R₀ : Type} [CommRing R₀]
    {c₂ : GradedObject.TwistingCocycle (Additive (Multiplicative (ZMod 2))) R₀} :
    delta (c := c₂) (Multiplicative.ofAdd 1) ⊗ delta (Multiplicative.ofAdd 1) ≅
      𝟙_ (VecTwisted R₀ (Multiplicative (ZMod 2)) c₂) :=
  deltaTensorIsoOfMulEqOne _ _ ofAdd_one_mul_ofAdd_one

end CommRing

section Field

variable {k G : Type u} [Field k] [Group G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) k}

/-- In a twisted graded category over a field, graded by a group, an object is invertible exactly
when it is a graded line, in a unique degree. -/
theorem isInvertible_iff_existsUnique_nonempty_iso_delta (X : VecTwisted k G c) :
    IsInvertible X ↔ ∃! g, Nonempty (X ≅ delta g) := by
  refine ⟨fun _ ↦ ?_, fun ⟨g, ⟨e⟩, _⟩ ↦ .of_iso e.symm⟩
  have : Simple X := IsInvertible.simple X
  exact existsUnique_nonempty_iso_delta X

end Field

end TauCeti.VecTwisted
