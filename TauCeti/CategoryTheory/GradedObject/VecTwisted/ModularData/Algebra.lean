/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.ModularData.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Bicharacter algebra for pointed modular data

This file proves character orthogonality, the explicit Fourier inverse, the nondegeneracy
criterion, and the square formula for the bicharacter matrix of an abelian cocycle.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.VecTwisted

section Bicharacter

section Basic

variable {k H : Type u} [CommRing k] [CommGroup H] [DecidableEq H]
  (τ : GradedObject.AbelianCocycle (Additive H) k)

/-- The double-braiding bicharacter, with its unit values read in the coefficient ring. -/
def scalarBicharacter (a : Additive H) : AddChar (Additive H) k where
  toFun b := (τ.bicharacter a b : k)
  map_zero_eq_one' := congrArg Units.val (AddChar.map_zero_eq_one (τ.bicharacter a))
  map_add_eq_mul' b d := by
    simpa only [Units.val_mul] using congrArg Units.val
      (AddChar.map_add_eq_mul (τ.bicharacter a) b d)

omit [DecidableEq H] in
@[simp]
theorem scalarBicharacter_apply (a b : Additive H) :
    scalarBicharacter τ a b = (τ.bicharacter a b : k) :=
  by simp [scalarBicharacter]

omit [DecidableEq H] in
theorem scalarBicharacter_comm (a b : Additive H) :
    scalarBicharacter τ a b = scalarBicharacter τ b a := by
  simp only [scalarBicharacter_apply]
  exact congrArg Units.val (τ.bicharacter_comm a b)

omit [DecidableEq H] in
theorem scalarBicharacter_add_left (a b x : Additive H) :
    scalarBicharacter τ (a + b) x =
      scalarBicharacter τ a x * scalarBicharacter τ b x := by
  simp only [scalarBicharacter_apply, ← Units.val_mul]
  exact congrArg Units.val <| congrFun
    (congrArg DFunLike.coe (AddChar.map_add_eq_mul τ.bicharacter a b)) x

omit [DecidableEq H] in
theorem scalarBicharacter_neg_comm (a b : Additive H) :
    scalarBicharacter τ (-a) b = scalarBicharacter τ (-b) a := by
  rw [scalarBicharacter_comm τ (-a) b]
  simp only [scalarBicharacter_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply']

/-- Nondegeneracy means that distinct degrees define distinct double-braiding characters. -/
@[expose] def BicharacterNondegenerate : Prop := Function.Injective τ.bicharacter

omit [DecidableEq H] in
theorem scalarBicharacter_eq_one_iff (hτ : BicharacterNondegenerate τ)
    (a : Additive H) : scalarBicharacter τ a = 1 ↔ a = 0 := by
  constructor
  · intro h
    apply hτ
    apply AddChar.ext
    intro b
    apply Units.ext
    have hb := congrFun (congrArg DFunLike.coe h) b
    simpa using hb
  · rintro rfl
    apply AddChar.ext
    intro b
    simp

/-- The bicharacter matrix indexed by the grading group. -/
@[expose] def bicharacterMatrix : Matrix H H k := fun g h ↦
  scalarBicharacter τ (.ofMul g) (.ofMul h)

omit [DecidableEq H] in
@[simp] theorem bicharacterMatrix_apply (g h : H) : bicharacterMatrix τ g h =
    scalarBicharacter τ (.ofMul g) (.ofMul h) := rfl

/-- An invertible bicharacter matrix has no repeated character rows. -/
theorem nondegenerate_of_isUnit_bicharacterMatrix [Nontrivial k] [Fintype H]
    (hB : IsUnit (bicharacterMatrix τ)) :
    BicharacterNondegenerate τ := by
  intro a b hab
  by_contra hab'
  let g : H := Multiplicative.ofAdd a
  let h : H := Multiplicative.ofAdd b
  have hgh : g ≠ h := by
    intro e
    exact hab' (Additive.toMul.injective e)
  obtain ⟨C, hBC⟩ := isUnit_iff_exists_inv.mp hB
  have hrow (x : H) : bicharacterMatrix τ g x = bicharacterMatrix τ h x := by
    change scalarBicharacter τ a (.ofMul x) = scalarBicharacter τ b (.ofMul x)
    simp only [scalarBicharacter_apply]
    exact congrArg Units.val <| congrFun (congrArg DFunLike.coe hab) (.ofMul x)
  have hprod (j : H) :
      (bicharacterMatrix τ * C) g j = (bicharacterMatrix τ * C) h j := by
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [hrow x]
  have hone := hprod g
  rw [hBC] at hone
  simp [Matrix.one_apply] at hone
  exact hgh hone.symm

/-- The grading-group form of charge conjugation. -/
@[expose] def gradingDualMatrix : Matrix H H k := fun g h ↦ if g = h⁻¹ then 1 else 0
@[simp] theorem gradingDualMatrix_apply (g h : H) : (gradingDualMatrix : Matrix H H k) g h =
    if g = h⁻¹ then 1 else 0 := rfl

end Basic

section Orthogonality

variable {k H : Type u} [CommRing k] [IsDomain k] [CommGroup H]
  [DecidableEq H] [Fintype H]
  (τ : GradedObject.AbelianCocycle (Additive H) k)

/-- Character orthogonality for the double-braiding bicharacter. -/
theorem sum_scalarBicharacter (hτ : BicharacterNondegenerate τ) (a : Additive H) :
    ∑ g : H, scalarBicharacter τ a (.ofMul g) =
      if a = 0 then (Fintype.card H : k) else 0 := by
  classical
  by_cases ha : a = 0
  · subst a
    simp only [↓reduceIte]
    calc
      _ = ∑ g : Additive H, scalarBicharacter τ 0 g :=
        Fintype.sum_equiv Additive.ofMul _ _ fun _ ↦ rfl
      _ = (Fintype.card (Additive H) : k) := AddChar.sum_eq_card_of_eq_one
        ((scalarBicharacter_eq_one_iff τ hτ 0).2 rfl)
      _ = _ := by rw [Fintype.card_congr Additive.ofMul.symm]
  · simp only [ha, ↓reduceIte]
    calc
      _ = ∑ g : Additive H, scalarBicharacter τ a g :=
        Fintype.sum_equiv Additive.ofMul _ _ fun _ ↦ rfl
      _ = 0 := AddChar.sum_eq_zero_of_ne_one
        (fun h ↦ ha ((scalarBicharacter_eq_one_iff τ hτ a).1 h))

/-- Orthogonality also gives `B² = |H| E`, where `E` sends a degree to its inverse. -/
theorem bicharacterMatrix_sq (hτ : BicharacterNondegenerate τ) :
    bicharacterMatrix τ * bicharacterMatrix τ =
      (Fintype.card H : k) • gradingDualMatrix := by
  classical
  ext g h
  rw [Matrix.mul_apply]
  have hterm (x : H) :
      bicharacterMatrix τ g x * bicharacterMatrix τ x h =
        scalarBicharacter τ (.ofMul g + .ofMul h) (.ofMul x) := by
    rw [bicharacterMatrix, bicharacterMatrix,
      scalarBicharacter_comm τ (.ofMul x) (.ofMul h),
      scalarBicharacter_add_left]
  simp_rw [hterm]
  rw [sum_scalarBicharacter τ hτ]
  by_cases hgh : g = h⁻¹
  · subst g
    simp [gradingDualMatrix]
  · have hadd : Additive.ofMul g + Additive.ofMul h ≠ 0 := by
      intro hzero
      apply hgh
      apply Additive.ofMul.injective
      simpa only [ofMul_inv] using eq_neg_of_add_eq_zero_left hzero
    simp [gradingDualMatrix, hgh, hadd]

end Orthogonality

section Inverse

variable {k H : Type u} [Field k] [CommGroup H] [DecidableEq H] [Fintype H]
  (τ : GradedObject.AbelianCocycle (Additive H) k)

/-- The Fourier inverse candidate for a nondegenerate bicharacter matrix. -/
def bicharacterMatrixInv : Matrix H H k := fun g h ↦
  (Fintype.card H : k)⁻¹ * scalarBicharacter τ (-.ofMul g) (.ofMul h)

/-- For a nondegenerate bicharacter in characteristic zero, the displayed Fourier matrix is a
left inverse of the bicharacter matrix. -/
theorem bicharacterMatrix_mul_inv [CharZero k] (hτ : BicharacterNondegenerate τ) :
    bicharacterMatrix τ * bicharacterMatrixInv τ = 1 := by
  classical
  ext g h
  rw [Matrix.mul_apply]
  have hterm (x : H) :
      bicharacterMatrix τ g x * bicharacterMatrixInv τ x h =
        (Fintype.card H : k)⁻¹ *
          scalarBicharacter τ (.ofMul g + -.ofMul h) (.ofMul x) := by
    rw [bicharacterMatrix, bicharacterMatrixInv,
      scalarBicharacter_neg_comm τ (.ofMul x) (.ofMul h),
      scalarBicharacter_add_left]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_scalarBicharacter τ hτ]
  by_cases hgh : g = h
  · subst h
    simp
  · have hadd : Additive.ofMul g + -Additive.ofMul h ≠ 0 := by
      intro hzero
      apply hgh
      apply Additive.ofMul.injective
      apply sub_eq_zero.mp
      simpa only [sub_eq_add_neg] using hzero
    simp [hadd, hgh]

/-- The explicit Fourier matrix is also a right inverse. -/
theorem bicharacterMatrix_inv_mul [CharZero k] (hτ : BicharacterNondegenerate τ) :
    bicharacterMatrixInv τ * bicharacterMatrix τ = 1 :=
  (mul_eq_one_comm).mp (bicharacterMatrix_mul_inv τ hτ)

/-- A nondegenerate bicharacter matrix is a unit, with `bicharacterMatrixInv` as its inverse. -/
theorem isUnit_bicharacterMatrix_of_nondegenerate [CharZero k]
    (hτ : BicharacterNondegenerate τ) : IsUnit (bicharacterMatrix τ) :=
  isUnit_iff_exists_inv.mpr ⟨bicharacterMatrixInv τ, bicharacterMatrix_mul_inv τ hτ⟩

/-- The bicharacter matrix is invertible exactly when its bicharacter is nondegenerate. -/
theorem isUnit_bicharacterMatrix_iff [CharZero k] :
    IsUnit (bicharacterMatrix τ) ↔ BicharacterNondegenerate τ :=
  ⟨nondegenerate_of_isUnit_bicharacterMatrix τ,
    isUnit_bicharacterMatrix_of_nondegenerate τ⟩

end Inverse

end Bicharacter

end TauCeti.VecTwisted
