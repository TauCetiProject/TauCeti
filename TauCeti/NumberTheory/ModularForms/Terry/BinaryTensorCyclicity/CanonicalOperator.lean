/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BinaryTensorCyclicity.CyclicRows
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Canonical binary tensor operator and tensor frame

This file constructs the canonical monic operator from the cyclic rows, proves its exact
coefficient covariance and companion-system identities, and defines the tensor-product jet frame.
-/

public noncomputable section
open Matrix UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.BinaryTensorCyclicity

variable {R : Type*}

/-- The pointwise canonical coefficient row `-C₄ C⁻¹` on the cyclic locus. -/
def canonicalSerreCoefficientRow (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z : ℍ) : Fin 4 → ℂ :=
  -((fun j ↦ cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z) ᵥ*
    (cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z))⁻¹)

/-- The canonical row with every derivative obtained from the original four coefficients. -/
@[expose] def actualCanonicalSerreCoefficientRow (a₁ a₀ b₁ b₀ : ℍ → ℂ) : ℍ → Fin 4 → ℂ :=
  canonicalSerreCoefficientRow a₁ a₀ b₁ b₀
    (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
    (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)

/-- Pointwise, the canonical Serre row satisfies its defining cyclic-matrix equation. -/
theorem canonicalSerreCoefficientRow_vecMul_cyclicMatrix (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z :
    ℍ) (hδ : cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0) :
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ᵥ* cyclicMatrix (a₁ z) (a₀ z) (b₁ z)
    (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z) = -(fun j ↦ cyclicRowFour thirdCyclicRowDerivative a₁ a₀
    b₁ b₀ da₁ da₀ db₁ db₀ j z) := by
  change (-((fun j ↦ cyclicRowFour thirdCyclicRowDerivative
      a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z) ᵥ*
      (cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
        (da₁ z) (da₀ z) (db₁ z) (db₀ z))⁻¹)) ᵥ* _ = _
  rw [neg_vecMul, vecMul_vecMul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by simpa [det_cyclicMatrix] using hδ)), vecMul_one]

/-- The pointwise cyclic-matrix equation uniquely characterizes the canonical Serre row. -/
theorem eq_canonicalSerreCoefficientRow_of_vecMul_eq (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z : ℍ)
    (hδ : cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0) (c : Fin 4 → ℂ) (hc : c ᵥ*
    cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z) = -(fun j ↦
    cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z)) : c =
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z := by
  apply_fun (· ᵥ* (cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
    (da₁ z) (da₀ z) (db₁ z) (db₀ z))⁻¹) at hc
  rw [vecMul_vecMul, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (by simpa [det_cyclicMatrix] using hδ)), vecMul_one,
    neg_vecMul] at hc
  simpa only [canonicalSerreCoefficientRow] using hc

/-- At a zero of the cyclicity obstruction, the totalized canonical coefficient row is zero. This is
the singular branch of its modular covariance. -/
private theorem actualCanonicalSerreCoefficientRow_eq_zero_of_delta_eq_zero (a₁ a₀ b₁ b₀ : ℍ → ℂ) (z
    : ℍ) (hδ : serreCyclicityDelta a₁ a₀ b₁ b₀ z = 0) : actualCanonicalSerreCoefficientRow a₁ a₀ b₁
    b₀ z = 0 := by
  let da₁ := Derivative.serreDerivative 2 a₁
  let da₀ := Derivative.serreDerivative 4 a₀
  let db₁ := Derivative.serreDerivative 2 b₁
  let db₀ := Derivative.serreDerivative 4 b₀
  let C := cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z)
  have hCdet : C.det = 0 := by
    simpa [C, da₁, db₁, det_cyclicMatrix, serreCyclicityDelta] using hδ
  have hCunit : ¬IsUnit C.det := by simpa [isUnit_iff_ne_zero] using hCdet
  have hCinv : C⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit C hCunit
  change -((fun j ↦ actualFourthCyclicRow a₁ a₀ b₁ b₀ j z) ᵥ* C⁻¹) = 0
  rw [hCinv, Matrix.vecMul_zero, neg_zero]

/-- Scaling the canonical row at `z` by its coefficient weights gives a solution of the defining row
equation at `γ • z`.  This separates covariance from regular-locus uniqueness. -/
private theorem scaled_actualCanonicalSerreCoefficientRow_vecMul (a₁ a₀ b₁ b₀ : ℍ → ℂ) (ha₁ : MDiff
    a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (γ : SL(2, ℤ)) (ha₁γ : a₁ ∣[(2 : ℤ)] γ =
    a₁) (ha₀γ : a₀ ∣[(4 : ℤ)] γ = a₀) (hb₁γ : b₁ ∣[(2 : ℤ)] γ = b₁) (hb₀γ : b₀ ∣[(4 : ℤ)] γ = b₀) (z
    : ℍ) (hδz : serreCyclicityDelta a₁ a₀ b₁ b₀ z ≠ 0) : (fun i ↦ denom γ z ^
    canonicalCoefficientIntWeight i * actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ z i) ᵥ*
    cyclicMatrix (a₁ (γ • z)) (a₀ (γ • z)) (b₁ (γ • z)) (b₀ (γ • z)) (Derivative.serreDerivative 2
    a₁ (γ • z)) (Derivative.serreDerivative 4 a₀ (γ • z)) (Derivative.serreDerivative 2 b₁ (γ • z))
    (Derivative.serreDerivative 4 b₀ (γ • z)) = -(fun m ↦ actualFourthCyclicRow a₁ a₀ b₁ b₀ m (γ •
    z)) := by
  let da₁ := Derivative.serreDerivative 2 a₁
  let da₀ := Derivative.serreDerivative 4 a₀
  let db₁ := Derivative.serreDerivative 2 b₁
  let db₀ := Derivative.serreDerivative 4 b₀
  let q : Fin 4 → ℂ := actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ z
  have hC := actualCyclicMatrix_apply_smul a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ γ
    ha₁γ ha₀γ hb₁γ hb₀γ z
  have hR : (fun m ↦ actualFourthCyclicRow a₁ a₀ b₁ b₀ m (γ • z)) =
      fun m ↦ denom γ z ^ fourthCyclicCoefficientIntWeight m *
        actualFourthCyclicRow a₁ a₀ b₁ b₀ m z := by
    funext m
    have hm := actualFourthCyclicRow_slash_invariant a₁ a₀ b₁ b₀
      ha₁ ha₀ hb₁ hb₀ γ ha₁γ ha₀γ hb₁γ hb₀γ m
    exact (ModularForm.slash_action_eq'_iff
      (fourthCyclicCoefficientIntWeight m)
      (actualFourthCyclicRow a₁ a₀ b₁ b₀ m) γ z).mp (congrFun hm z)
  have hq := canonicalSerreCoefficientRow_vecMul_cyclicMatrix
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z
      (by simpa [da₁, db₁, serreCyclicityDelta] using hδz)
  change q ᵥ* cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z) =
      -(fun m ↦ actualFourthCyclicRow a₁ a₀ b₁ b₀ m z) at hq
  have hd : denom γ z ≠ 0 := denom_ne_zero _ _
  have hscale (q' : Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
      (fun i ↦ denom γ z ^ canonicalCoefficientIntWeight i * q' i) ᵥ*
          (fun i m ↦ denom γ z ^ (cyclicRowIntWeight i - tensorCoordinateIntWeight m) * M i m) =
        fun m ↦ denom γ z ^ fourthCyclicCoefficientIntWeight m * (q' ᵥ* M) m := by
    ext m
    fin_cases m <;>
      simp [canonicalCoefficientIntWeight, cyclicRowIntWeight, tensorCoordinateIntWeight,
        fourthCyclicCoefficientIntWeight, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
      field_simp [hd]
  rw [hC]
  change (fun i ↦ denom γ z ^ canonicalCoefficientIntWeight i * q i) ᵥ*
      (fun i m ↦ denom γ z ^ (cyclicRowIntWeight i - tensorCoordinateIntWeight m) *
        cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
          (da₁ z) (da₀ z) (db₁ z) (db₀ z) i m) = _
  rw [hscale, hq, hR]
  ext m
  simp only [Pi.neg_apply, mul_neg]

/-- On the regular locus, each actual canonical coefficient transforms with weight `2(4-j)`. The
public theorem below combines this calculation with the totalized singular branch. -/
private theorem actualCanonicalSerreCoefficientRow_apply_slash_of_ne_zero (a₁ a₀ b₁ b₀ : ℍ → ℂ) (ha₁
    : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (γ : SL(2, ℤ)) (ha₁γ : a₁ ∣[(2 :
    ℤ)] γ = a₁) (ha₀γ : a₀ ∣[(4 : ℤ)] γ = a₀) (hb₁γ : b₁ ∣[(2 : ℤ)] γ = b₁) (hb₀γ : b₀ ∣[(4 : ℤ)] γ
    = b₀) (j : Fin 4) (z : ℍ) (hδz : serreCyclicityDelta a₁ a₀ b₁ b₀ z ≠ 0) (hδγz :
    serreCyclicityDelta a₁ a₀ b₁ b₀ (γ • z) ≠ 0) : actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ (γ
    • z) j = denom γ z ^ canonicalCoefficientIntWeight j * actualCanonicalSerreCoefficientRow a₁ a₀
    b₁ b₀ z j := by
  let da₁ := Derivative.serreDerivative 2 a₁
  let da₀ := Derivative.serreDerivative 4 a₀
  let db₁ := Derivative.serreDerivative 2 b₁
  let db₀ := Derivative.serreDerivative 4 b₀
  let c : Fin 4 → ℂ := fun m ↦ denom γ z ^ canonicalCoefficientIntWeight m *
    actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ z m
  have hc : c ᵥ* cyclicMatrix (a₁ (γ • z)) (a₀ (γ • z))
        (b₁ (γ • z)) (b₀ (γ • z)) (da₁ (γ • z)) (da₀ (γ • z))
        (db₁ (γ • z)) (db₀ (γ • z)) =
      -(fun m ↦ actualFourthCyclicRow a₁ a₀ b₁ b₀ m (γ • z)) := by
    simpa [c, da₁, da₀, db₁, db₀] using
      scaled_actualCanonicalSerreCoefficientRow_vecMul
        a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ γ ha₁γ ha₀γ hb₁γ hb₀γ z hδz
  have heq := eq_canonicalSerreCoefficientRow_of_vecMul_eq
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (γ • z) (by simpa [da₁, db₁, serreCyclicityDelta] using hδγz) c (by
      simpa [actualFourthCyclicRow, da₁, da₀, db₁, db₀] using hc)
  change canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (γ • z) j =
    denom γ z ^ canonicalCoefficientIntWeight j *
      canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z j
  exact congrFun heq.symm j

/-- Each actual canonical coefficient has the required slash weight `2(4-j)`, including at zeros of
the cyclicity obstruction, where the totalized inverse makes both rows zero. -/
theorem actualCanonicalSerreCoefficientRow_slash_invariant (a₁ a₀ b₁ b₀ : ℍ → ℂ) (ha₁ : MDiff a₁)
    (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (γ : SL(2, ℤ)) (ha₁γ : a₁ ∣[(2 : ℤ)] γ = a₁)
    (ha₀γ : a₀ ∣[(4 : ℤ)] γ = a₀) (hb₁γ : b₁ ∣[(2 : ℤ)] γ = b₁) (hb₀γ : b₀ ∣[(4 : ℤ)] γ = b₀) (j :
    Fin 4) : (fun z ↦ actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ z j)
    ∣[canonicalCoefficientIntWeight j] γ = fun z ↦ actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ z
    j := by
  ext z
  rw [ModularForm.slash_action_eq'_iff]
  have hδslash := serreCyclicityDelta_slash_invariant
    a₁ a₀ b₁ b₀ ha₁ hb₁ γ ha₁γ ha₀γ hb₁γ hb₀γ
  have hδtransform : serreCyclicityDelta a₁ a₀ b₁ b₀ (γ • z) =
      denom γ z ^ (4 : ℤ) * serreCyclicityDelta a₁ a₀ b₁ b₀ z :=
    (ModularForm.slash_action_eq'_iff (4 : ℤ)
      (serreCyclicityDelta a₁ a₀ b₁ b₀) γ z).mp (congrFun hδslash z)
  by_cases hδz : serreCyclicityDelta a₁ a₀ b₁ b₀ z = 0
  · have hδγz : serreCyclicityDelta a₁ a₀ b₁ b₀ (γ • z) = 0 := by
      rw [hδtransform, hδz, mul_zero]
    rw [congrFun (actualCanonicalSerreCoefficientRow_eq_zero_of_delta_eq_zero
      a₁ a₀ b₁ b₀ (γ • z) hδγz) j,
      congrFun (actualCanonicalSerreCoefficientRow_eq_zero_of_delta_eq_zero
        a₁ a₀ b₁ b₀ z hδz) j]
    simp only [Pi.zero_apply, mul_zero]
  · have hδγz : serreCyclicityDelta a₁ a₀ b₁ b₀ (γ • z) ≠ 0 := by
      rw [hδtransform]
      exact mul_ne_zero (zpow_ne_zero _ (denom_ne_zero γ z)) hδz
    exact actualCanonicalSerreCoefficientRow_apply_slash_of_ne_zero
      a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ γ ha₁γ ha₀γ hb₁γ hb₀γ j z hδz hδγz

/-- The adjugate numerator of the canonical coefficient row.  This is a differential polynomial; the
only denominator in the canonical row is the cyclicity obstruction. -/
@[expose] def canonicalSerreCoefficientNumerator (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z : ℍ) : Fin
    4 → ℂ :=
  -((fun j ↦ cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z) ᵥ*
    (cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z)).adjugate)

/-- Each canonical coefficient is its differential-polynomial adjugate numerator divided by the
single obstruction `δ`. -/
theorem canonicalSerreCoefficientRow_apply_eq_div (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z : ℍ) (j :
    Fin 4) : canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z j =
    canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z j / cyclicityDelta (a₁ z) (a₀
    z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) := by
  simp only [canonicalSerreCoefficientRow, canonicalSerreCoefficientNumerator, Matrix.inv_def,
    det_cyclicMatrix, Ring.inverse_eq_inv, div_eq_mul_inv]
  rw [vecMul_smul]
  simp [mul_comm]

/-- Holomorphy of one generic fourth-row entry, separated from the matrix adjugate stage. -/
private theorem cyclicRowFour_entry_mdifferentiable (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (ha₁ :
    MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hda₁ : MDiff da₁) (hda₀ : MDiff
    da₀) (hdb₁ : MDiff db₁) (hdb₀ : MDiff db₀) (i : Fin 4) : MDiff (cyclicRowFour
    thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i) := by
  have hthree (j : Fin 4) := TauCeti.BinaryTensorCyclicity.cyclicRowThree_entry_mdifferentiable
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ha₁ ha₀ hb₁ hb₀ hda₁ hda₀ hdb₁ hdb₀ j
  have hdr (j : Fin 4) : MDiff (thirdCyclicRowDerivative j
      (cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j)) :=
    Derivative.serreDerivative_mdifferentiable _ (hthree j)
  rw [cyclicRowFour_eq]
  fin_cases i <;>
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
  · exact ((hdr 0).sub (ha₀.mul (hthree 1))).sub (hb₀.mul (hthree 2))
  · exact (((hdr 1).add (hthree 0)).sub (ha₁.mul (hthree 1))).sub
      (hb₀.mul (hthree 3))
  · exact (((hdr 2).add (hthree 0)).sub (hb₁.mul (hthree 2))).sub
      (ha₀.mul (hthree 3))
  · exact (((hdr 3).add (hthree 1)).add (hthree 2)).sub
      ((ha₁.add hb₁).mul (hthree 3))

/-- Entrywise holomorphy of the generic cyclic matrix. -/
private theorem cyclicMatrix_entry_mdifferentiable (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (ha₁ :
    MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hda₁ : MDiff da₁) (hda₀ : MDiff
    da₀) (hdb₁ : MDiff db₁) (hdb₀ : MDiff db₀) (i k : Fin 4) : MDiff (cyclicMatrix a₁ a₀ b₁ b₀ da₁
    da₀ db₁ db₀ i k) := by
  fin_cases i
  · fin_cases k <;> exact mdifferentiable_const
  · fin_cases k <;> exact mdifferentiable_const
  · fin_cases k
    · exact (ha₀.add hb₀).neg
    · exact ha₁.neg
    · exact hb₁.neg
    · exact mdifferentiable_const
  · change MDiff (cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ k)
    exact TauCeti.BinaryTensorCyclicity.cyclicRowThree_entry_mdifferentiable
      a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ha₁ ha₀ hb₁ hb₀ hda₁ hda₀ hdb₁ hdb₀ k

/-- A `4 × 4` determinant is holomorphic when all of its entries are holomorphic. -/
private theorem matrix_det_mdifferentiable (B : ℍ → Matrix (Fin 4) (Fin 4) ℂ) (hB : ∀ i k, MDiff
    (fun z ↦ B z i k)) : MDiff (fun z ↦ (B z).det) := by
  classical
  rw [show (fun z ↦ (B z).det) =
      ∑ σ : Equiv.Perm (Fin 4), fun z ↦ Equiv.Perm.sign σ * ∏ i, B z (σ i) i by
    funext z
    rw [Matrix.det_apply']
    simp only [Finset.sum_apply]]
  apply MDifferentiable.sum
  intro σ _
  exact mdifferentiable_const.mul
    (MDifferentiable.prod (t := Finset.univ) (fun i _ ↦ hB (σ i) i))

/-- An adjugate entry is holomorphic when all entries of the original `4 × 4` matrix are. -/
private theorem matrix_adjugate_entry_mdifferentiable (B : ℍ → Matrix (Fin 4) (Fin 4) ℂ) (hB : ∀ i
    k, MDiff (fun z ↦ B z i k)) (i k : Fin 4) : MDiff (fun z ↦ (B z).adjugate i k) := by
  rw [show (fun z ↦ (B z).adjugate i k) =
      fun z ↦ ((B z).updateRow k (Pi.single i 1)).det by
    funext z
    rw [Matrix.adjugate_apply]]
  apply matrix_det_mdifferentiable
  intro p q
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact mdifferentiable_const
  · exact hB p q

/-- The adjugate numerator is holomorphic when its coefficient entries are holomorphic.  This is the
polynomial part of the canonical row, before division by `δ`. -/
theorem canonicalSerreCoefficientNumerator_mdifferentiable (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hda₁ : MDiff da₁) (hda₀ :
    MDiff da₀) (hdb₁ : MDiff db₁) (hdb₀ : MDiff db₀) (j : Fin 4) : MDiff (fun z ↦
    canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z j) := by
  classical
  let r : ℍ → Fin 4 → ℂ := fun z i ↦
    cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i z
  let A : ℍ → Matrix (Fin 4) (Fin 4) ℂ := fun z ↦
    cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
      (da₁ z) (da₀ z) (db₁ z) (db₀ z)
  have hr (i : Fin 4) : MDiff (fun z ↦ r z i) := by
    change MDiff (cyclicRowFour thirdCyclicRowDerivative
      a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i)
    exact cyclicRowFour_entry_mdifferentiable
      a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ha₁ ha₀ hb₁ hb₀ hda₁ hda₀ hdb₁ hdb₀ i
  have hA_fun (i k : Fin 4) : (fun z ↦ A z i k) =
      cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i k := by
    funext z
    fin_cases i <;> fin_cases k <;> rfl
  have hA (i k : Fin 4) : MDiff (fun z ↦ A z i k) := by
    rw [hA_fun]
    exact cyclicMatrix_entry_mdifferentiable
      a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ha₁ ha₀ hb₁ hb₀ hda₁ hda₀ hdb₁ hdb₀ i k
  have hadj (i k : Fin 4) : MDiff (fun z ↦ (A z).adjugate i k) := by
    exact matrix_adjugate_entry_mdifferentiable A hA i k
  have hsum : MDiff (fun z ↦ -∑ i, r z i * (A z).adjugate i j) :=
    (MDifferentiable.sum (t := Finset.univ)
      (fun i _ ↦ (hr i).mul (hadj i j))).neg
  simpa [canonicalSerreCoefficientNumerator, Matrix.vecMul, dotProduct, r, A] using hsum

/-- Numerator analyticity is derived from the four original holomorphic coefficients and their
actual weight-correct Serre derivatives; it is not an additional regularity hypothesis. -/
theorem canonicalSerreCoefficientNumerator_analyticOnNhd_chart_of_coefficients (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (U : Set ℂ) (j : Fin 4) (hUH : U ⊆ upperHalfPlaneSet) (ha₁ : MDiff a₁) (ha₀ :
    MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) : AnalyticOnNhd ℂ (fun z ↦
    canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ (Derivative.serreDerivative 2 a₁)
    (Derivative.serreDerivative 4 a₀) (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative
    4 b₀) (UpperHalfPlane.ofComplex z) j) U := by
  have hnum := canonicalSerreCoefficientNumerator_mdifferentiable a₁ a₀ b₁ b₀
    (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
    (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)
    ha₁ ha₀ hb₁ hb₀
    (Derivative.serreDerivative_mdifferentiable 2 ha₁)
    (Derivative.serreDerivative_mdifferentiable 4 ha₀)
    (Derivative.serreDerivative_mdifferentiable 2 hb₁)
    (Derivative.serreDerivative_mdifferentiable 4 hb₀) j
  exact fun z hz ↦ (UpperHalfPlane.mdifferentiable_iff.mp hnum).analyticOnNhd
    isOpen_upperHalfPlaneSet z (hUH hz)

/-- In any supplied complex chart, the canonical coefficients are analytic on the locus where the
analytic obstruction `δ` is nonzero. -/
theorem canonicalSerreCoefficientRow_analyticOnNhd_chart (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (phi
    : ℂ → ℍ) (U : Set ℂ) (j : Fin 4) (hnum : AnalyticOnNhd ℂ (fun z ↦
    canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j) U) (hdelta :
    AnalyticOnNhd ℂ (fun z ↦ cyclicityDelta (a₁ (phi z)) (a₀ (phi z)) (b₁ (phi z)) (b₀ (phi z)) (da₁
    (phi z)) (db₁ (phi z))) U) (hne : ∀ z ∈ U, cyclicityDelta (a₁ (phi z)) (a₀ (phi z)) (b₁ (phi z))
    (b₀ (phi z)) (da₁ (phi z)) (db₁ (phi z)) ≠ 0) : AnalyticOnNhd ℂ (fun z ↦
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j) U := by
  simpa only [canonicalSerreCoefficientRow_apply_eq_div] using hnum.div hdelta hne

/-- On the regular locus, analyticity of every canonical coefficient follows solely from the
original coefficient holomorphy and nonvanishing of the derived obstruction. -/
theorem canonicalSerreCoefficientRow_analyticOnNhd_chart_of_coefficients (a₁ a₀ b₁ b₀ : ℍ → ℂ) (U :
    Set ℂ) (j : Fin 4) (hUH : U ⊆ upperHalfPlaneSet) (ha₁ : MDiff a₁) (ha₀ : MDiff
    a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hne : ∀ z ∈ U, serreCyclicityDelta a₁ a₀ b₁ b₀
    (UpperHalfPlane.ofComplex z) ≠ 0) : AnalyticOnNhd ℂ (fun z ↦ canonicalSerreCoefficientRow a₁ a₀
    b₁ b₀ (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
    (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀) (UpperHalfPlane.ofComplex z)
    j) U := by
  apply canonicalSerreCoefficientRow_analyticOnNhd_chart
  · exact canonicalSerreCoefficientNumerator_analyticOnNhd_chart_of_coefficients
      a₁ a₀ b₁ b₀ U j hUH ha₁ ha₀ hb₁ hb₀
  · change AnalyticOnNhd ℂ (serreCyclicityDelta a₁ a₀ b₁ b₀ ∘ UpperHalfPlane.ofComplex) U
    exact serreCyclicityDelta_analyticOnNhd_chart a₁ a₀ b₁ b₀ U hUH ha₁ ha₀ hb₁ hb₀
  · exact hne

/-- Across zeros of `δ`, the same analytic numerator/denominator presentation is meromorphic; no
assertion about the orders or classification of the resulting poles is made. -/
theorem canonicalSerreCoefficientRow_meromorphicOn_chart (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (phi
    : ℂ → ℍ) (U : Set ℂ) (j : Fin 4) (hnum : AnalyticOnNhd ℂ (fun z ↦
    canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j) U) (hdelta :
    AnalyticOnNhd ℂ (fun z ↦ cyclicityDelta (a₁ (phi z)) (a₀ (phi z)) (b₁ (phi z)) (b₀ (phi z)) (da₁
    (phi z)) (db₁ (phi z))) U) : MeromorphicOn (fun z ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁
    da₀ db₁ db₀ (phi z) j) U := by
  simp only [canonicalSerreCoefficientRow_apply_eq_div]
  exact hnum.meromorphicOn.div hdelta.meromorphicOn

/-- Across the zero set of the derived obstruction, meromorphicity likewise follows from the four
original holomorphic coefficients, with no pole-order classification asserted. -/
theorem canonicalSerreCoefficientRow_meromorphicOn_chart_of_coefficients (a₁ a₀ b₁ b₀ : ℍ → ℂ) (U :
    Set ℂ) (j : Fin 4) (hUH : U ⊆ upperHalfPlaneSet) (ha₁ : MDiff a₁) (ha₀ : MDiff
    a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) : MeromorphicOn (fun z ↦ canonicalSerreCoefficientRow a₁
    a₀ b₁ b₀ (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
    (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀) (UpperHalfPlane.ofComplex z)
    j) U := by
  apply canonicalSerreCoefficientRow_meromorphicOn_chart
  · exact canonicalSerreCoefficientNumerator_analyticOnNhd_chart_of_coefficients
      a₁ a₀ b₁ b₀ U j hUH ha₁ ha₀ hb₁ hb₀
  · change AnalyticOnNhd ℂ (serreCyclicityDelta a₁ a₀ b₁ b₀ ∘ UpperHalfPlane.ofComplex) U
    exact serreCyclicityDelta_analyticOnNhd_chart a₁ a₀ b₁ b₀ U hUH ha₁ ha₀ hb₁ hb₀

/-- The canonical monic fourth-order Serre operator on the cyclic locus. -/
def canonicalSerreOperator (k l : ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y : ℍ → ℂ) : ℍ → ℂ :=
  fun z ↦ productSerreDerivativeFour k l y 1 z +
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ⬝ᵥ
      (fun j ↦ productSerreDerivativeVector k l y 1 j z)

/-- Applying the canonical operator to a function agrees with its displayed monic formula. -/
theorem canonicalSerreOperator_apply (k l : ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y : ℍ → ℂ) (z : ℍ) :
    canonicalSerreOperator k l a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y z = productSerreDerivativeFour k l y 1
    z + canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ⬝ᵥ (fun j ↦
    productSerreDerivativeVector k l y 1 j z) := by
  simp [canonicalSerreOperator]

section
variable (k l : ℂ) (f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (hf : MDiff f) (hg : MDiff g) (ha₁ : MDiff a₁) (ha₀ : MDiff a₀)
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hff : Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) =
      -a₁ * Derivative.serreDerivative k f - a₀ * f)
    (hgg : Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) =
      -b₁ * Derivative.serreDerivative l g - b₀ * g) (hda₁ : Derivative.serreDerivative 2 a₁ = da₁)
    (hda₀ : Derivative.serreDerivative 4 a₀ = da₀) (hdb₁ : Derivative.serreDerivative 2 b₁ = db₁)
    (hdb₀ : Derivative.serreDerivative 4 b₀ = db₀) (z : ℍ)
    (hδ : cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0)

include k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ hf
    hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ z hδ in
/-- On the nonvanishing locus of `δ`, the canonical monic fourth-order relation annihilates every
product of solutions of the two original second-order equations. -/
theorem canonicalSerreRelation_product : productSerreDerivativeFour k l f g z +
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ⬝ᵥ (fun j ↦
    productSerreDerivativeVector k l f g j z) = 0 := by
  have hda₁m : MDiff da₁ := hda₁ ▸ Derivative.serreDerivative_mdifferentiable 2 ha₁
  have hda₀m : MDiff da₀ := hda₀ ▸ Derivative.serreDerivative_mdifferentiable 4 ha₀
  have hdb₁m : MDiff db₁ := hdb₁ ▸ Derivative.serreDerivative_mdifferentiable 2 hb₁
  have hdb₀m : MDiff db₀ := hdb₀ ▸ Derivative.serreDerivative_mdifferentiable 4 hb₀
  let C := cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z)
  let r : Fin 4 → ℂ :=
    fun j ↦ cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z
  let u : Fin 4 → ℂ := fun j ↦ serreTensorJet k l f g j z
  let p : Fin 4 → ℂ := fun j ↦ productSerreDerivativeVector k l f g j z
  let q := canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z
  have hq : q ᵥ* C = -r :=
    canonicalSerreCoefficientRow_vecMul_cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z hδ
  have hCeval :
      (fun i j ↦ cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i j z) = C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo, cyclicRowThree]
  have hp : C *ᵥ u = p := by
    have h := cyclicMatrix_mulVec_serreTensorJet k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
      hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀
    ext j
    have hj := congrFun h j
    rw [← hCeval]
    simpa [u, p, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun hj z
  have hr : r ⬝ᵥ u = productSerreDerivativeFour k l f g z := by
    exact congrFun (cyclicRowFour_dotProduct_serreTensorJet k l f g a₁ a₀ b₁ b₀
      da₁ da₀ db₁ db₀ hf hg ha₁ ha₀ hb₁ hb₀ hda₁m hda₀m hdb₁m hdb₀m hff hgg
      hda₁ hda₀ hdb₁ hdb₀) z
  change productSerreDerivativeFour k l f g z + q ⬝ᵥ p = 0
  rw [← hr, ← hp, dotProduct_mulVec, hq]
  simp

include k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ hf
    hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ z hδ in
/-- The named canonical operator annihilates every product of actual solutions on the cyclic locus.
-/
theorem canonicalSerreOperator_product : canonicalSerreOperator k l a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (f *
    g) z = 0 := by
  simpa [canonicalSerreOperator, productSerreDerivativeVector, productSerreDerivativeTwo,
    productSerreDerivativeThree, productSerreDerivativeFour] using
    canonicalSerreRelation_product k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ hf hg ha₁ ha₀
      hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ z hδ
end

/-- The changing-weight four-jet attached to a scalar function of initial weight `K`. -/
@[expose] def canonicalSerreJet (K : ℂ) (y : ℍ → ℂ) (z : ℍ) : Fin 4 → ℂ :=
  ![y z, Derivative.serreDerivative K y z,
    Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y) z,
    Derivative.serreDerivative (K + 4)
      (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y)) z]
/-- The ordinary first-order companion matrix of the canonical Serre equation.  Its diagonal terms
convert the changing-weight Serre derivatives back to ordinary derivatives. -/
def canonicalSerreCompanionMatrix (K E : ℂ) (c : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![K * 12⁻¹ * E, 1, 0, 0;
     0, (K + 2) * 12⁻¹ * E, 1, 0;
     0, 0, (K + 4) * 12⁻¹ * E, 1;
     -c 0, -c 1, -c 2, (K + 6) * 12⁻¹ * E - c 3]
/-- The continuous linear identification sending a matrix to its operator on column vectors. -/
def matrixToContinuousLinearMap : Matrix (Fin 4) (Fin 4) ℂ →L[ℂ] ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      ((Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) ≃ₗ[ℂ]
        ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ))).toLinearMap.comp
      Matrix.toLin'.toLinearMap)
/-- The canonical first-order system in the complex coordinate on the upper half-plane. -/
def canonicalSerreCompanionSystem (K : ℂ) (c : ℂ → Fin 4 → ℂ) : ℂ → (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  fun z ↦ (2 * Real.pi * Complex.I) • matrixToContinuousLinearMap
    (canonicalSerreCompanionMatrix K
      (EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) (c z))
/-- Component form of the companion system, keeping the Serre jet coordinates opaque. -/
theorem canonicalSerreCompanionSystem_apply (K : ℂ) (c : ℂ → Fin 4 → ℂ) (z : ℂ) (q : Fin 4 → ℂ) :
    canonicalSerreCompanionSystem K c z q = (2 * Real.pi * Complex.I) • ![q 1 + K * 12⁻¹ *
    EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) * q 0, q 2 + (K + 2) * 12⁻¹ *
    EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) * q 1, q 3 + (K + 4) * 12⁻¹ *
    EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) * q 2, -(c z ⬝ᵥ q) + (K + 6) * 12⁻¹ *
    EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) * q 3] := by
  ext i
  fin_cases i <;>
    simp [canonicalSerreCompanionSystem, matrixToContinuousLinearMap,
      canonicalSerreCompanionMatrix,
      dotProduct, Fin.sum_univ_four] <;> ring
/-- The actual companion system is analytic on every regular coefficient locus. -/
theorem canonicalSerreCompanionSystem_analyticOnNhd_of_coefficients
    (K : ℂ) (a₁ a₀ b₁ b₀ : ℍ → ℂ) (U : Set ℂ)
    (hUH : U ⊆ upperHalfPlaneSet) (ha₁ : MDiff a₁) (ha₀ : MDiff a₀)
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hne : ∀ z ∈ U, serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z) ≠ 0) :
    AnalyticOnNhd ℂ (canonicalSerreCompanionSystem K (fun z ↦
      actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z))) U := by
  have hEOn : AnalyticOnNhd ℂ
      (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hcOn (j : Fin 4) : AnalyticOnNhd ℂ (fun z ↦
      actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀
        (UpperHalfPlane.ofComplex z) j) U := by
    change AnalyticOnNhd ℂ (fun z ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀
      (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
      (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)
      (UpperHalfPlane.ofComplex z) j) U
    apply canonicalSerreCoefficientRow_analyticOnNhd_chart
    · exact fun z hz ↦ canonicalSerreCoefficientNumerator_analyticOnNhd_chart_of_coefficients
        a₁ a₀ b₁ b₀ upperHalfPlaneSet j
        (Set.Subset.refl _) ha₁ ha₀ hb₁ hb₀ z (hUH hz)
    · change AnalyticOnNhd ℂ (serreCyclicityDelta a₁ a₀ b₁ b₀ ∘ UpperHalfPlane.ofComplex) U
      exact fun z hz ↦ serreCyclicityDelta_analyticOnNhd_chart a₁ a₀ b₁ b₀ upperHalfPlaneSet
        (Set.Subset.refl _) ha₁ ha₀ hb₁ hb₀ z (hUH hz)
    · exact hne
  have hM : AnalyticOnNhd ℂ (fun z i j ↦ canonicalSerreCompanionMatrix K
      (EisensteinSeries.E2 (UpperHalfPlane.ofComplex z))
      (actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀
        (UpperHalfPlane.ofComplex z)) i j) U := by
    intro z hz
    have hE := hEOn z (hUH hz)
    have hc (j : Fin 4) := hcOn j z hz
    rw [analyticAt_pi_iff]
    intro i
    rw [analyticAt_pi_iff]
    intro j
    fin_cases i <;> fin_cases j <;>
      simp only [canonicalSerreCompanionMatrix, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cons_val_zero,
      cons_val_one, cons_val] <;> fun_prop
  have hL := matrixToContinuousLinearMap.comp_analyticOnNhd hM
  intro z hz
  exact (analyticAt_const : AnalyticAt ℂ
    (fun _ : ℂ ↦ (2 * Real.pi * Complex.I : ℂ)) z).smul (hL z hz)

/-- At a regular point, companion analyticity needs only basepoint nonvanishing; a regular
open neighborhood is derived from the actual obstruction's continuity. -/
theorem canonicalSerreCompanionSystem_analyticAt_of_coefficients
    (K : ℂ) (a₁ a₀ b₁ b₀ : ℍ → ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hne : serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z₀) ≠ 0) :
    AnalyticAt ℂ (canonicalSerreCompanionSystem K (fun z ↦
      actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z))) z₀ := by
  exact canonicalSerreCompanionSystem_analyticOnNhd_of_coefficients K a₁ a₀ b₁ b₀
    {z | z ∈ upperHalfPlaneSet ∧
      serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z) ≠ 0}
    (fun _ hz ↦ hz.1) ha₁ ha₀ hb₁ hb₀ (fun _ hz ↦ hz.2) z₀ ⟨hz₀, hne⟩

/-- Ordinary differentiation of a holomorphic upper-half-plane function is its Serre derivative plus
the weight correction. -/
theorem hasDerivAt_comp_ofComplex_serreDerivative_of_differentiableAt (K : ℂ) (y : ℍ → ℂ) (z : ℂ)
    (hz : z ∈ upperHalfPlaneSet) (hdiff : DifferentiableAt ℂ (y ∘ UpperHalfPlane.ofComplex) z) :
    HasDerivAt (y ∘ UpperHalfPlane.ofComplex) ((2 * Real.pi * Complex.I) *
    (Derivative.serreDerivative K y (UpperHalfPlane.ofComplex z) + K * 12⁻¹ * EisensteinSeries.E2
    (UpperHalfPlane.ofComplex z) * y (UpperHalfPlane.ofComplex z))) z := by
  convert hdiff.hasDerivAt using 1
  simp only [Derivative.serreDerivative_apply, Derivative.normalizedDerivOfComplex]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have htwoPiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp [htwoPiI]
  ring

theorem hasDerivAt_comp_ofComplex_serreDerivative (K : ℂ) (y : ℍ → ℂ) (hy : MDiff y) (z : ℂ) (hz : z
    ∈ upperHalfPlaneSet) : HasDerivAt (y ∘ UpperHalfPlane.ofComplex) ((2 * Real.pi * Complex.I) *
    (Derivative.serreDerivative K y (UpperHalfPlane.ofComplex z) + K * 12⁻¹ * EisensteinSeries.E2
    (UpperHalfPlane.ofComplex z) * y (UpperHalfPlane.ofComplex z))) z := by
  apply hasDerivAt_comp_ofComplex_serreDerivative_of_differentiableAt K y z hz
  exact (UpperHalfPlane.mdifferentiable_iff.mp hy).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)

/-- Local holomorphy is preserved by the actual Serre derivative on a regular chart. The function is
arbitrary outside the open set; no global holomorphy is assumed. -/
theorem serreDerivative_analyticOnNhd_chart_of_local (K : ℂ) (y : ℍ → ℂ) (U : Set ℂ)
    (hUH : U ⊆ upperHalfPlaneSet) (hy : AnalyticOnNhd ℂ (y ∘ UpperHalfPlane.ofComplex) U) :
    AnalyticOnNhd ℂ (Derivative.serreDerivative K y ∘ UpperHalfPlane.ofComplex) U := by
  have hE2 : AnalyticOnNhd ℂ
      (fun z ↦ EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) U :=
    fun z hz ↦ (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).analyticOnNhd
      isOpen_upperHalfPlaneSet z (hUH hz)
  have hlocal : AnalyticOnNhd ℂ (fun z ↦
      (2 * Real.pi * Complex.I)⁻¹ * deriv (y ∘ UpperHalfPlane.ofComplex) z -
        K * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) *
          y (UpperHalfPlane.ofComplex z)) U :=
    (analyticOnNhd_const.mul hy.deriv).sub
      ((analyticOnNhd_const.mul hE2).mul hy)
  intro z hz
  apply (hlocal z hz).congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (hUH hz)] with w hw
  simp only [Function.comp_apply, Derivative.serreDerivative_apply,
    Derivative.normalizedDerivOfComplex]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private theorem canonicalSerreFourthDerivative_eq_neg_dotProduct (K : ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁
    db₀ y : ℍ → ℂ) (z : ℂ) (hop : canonicalSerreOperator K 0 a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y
    (UpperHalfPlane.ofComplex z) = 0) : Derivative.serreDerivative (K + 6)
    (Derivative.serreDerivative (K + 4) (Derivative.serreDerivative (K + 2)
    (Derivative.serreDerivative K y))) (UpperHalfPlane.ofComplex z) = -(canonicalSerreCoefficientRow
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (UpperHalfPlane.ofComplex z) ⬝ᵥ canonicalSerreJet K y
    (UpperHalfPlane.ofComplex z)) := by
  have h := eq_neg_of_add_eq_zero_left hop
  have hjet : (fun j ↦ productSerreDerivativeVector K 0 y 1 j
      (UpperHalfPlane.ofComplex z)) = canonicalSerreJet K y (UpperHalfPlane.ofComplex z) := by
    ext j
    fin_cases j <;>
      simp [canonicalSerreJet, productSerreDerivativeVector, productSerreDerivativeTwo,
        productSerreDerivativeThree]
  rw [hjet] at h
  simpa [canonicalSerreOperator, productSerreDerivativeTwo, productSerreDerivativeThree,
    productSerreDerivativeFour] using h

/-- A scalar solution of the actual canonical operator gives a solution of its named companion
system; no independent first-order equation is assumed. -/
theorem canonicalSerreJet_hasDerivAt_companion_of_local_analytic (K : ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁
    db₀ y : ℍ → ℂ) (U : Set ℂ)
    (hUH : U ⊆ upperHalfPlaneSet) (hy : AnalyticOnNhd ℂ
    (y ∘ UpperHalfPlane.ofComplex) U) (z : ℂ) (hz : z ∈ U) (hop : canonicalSerreOperator K 0 a₁ a₀
    b₁ b₀ da₁ da₀ db₁ db₀ y (UpperHalfPlane.ofComplex z) = 0) : HasDerivAt (fun w ↦
    canonicalSerreJet K y (UpperHalfPlane.ofComplex w)) (canonicalSerreCompanionSystem K (fun w ↦
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (UpperHalfPlane.ofComplex w)) z
    (canonicalSerreJet K y (UpperHalfPlane.ofComplex z))) z := by
  have hzH := hUH hz
  have hy₁ := serreDerivative_analyticOnNhd_chart_of_local K y U hUH hy
  have hy₂ := serreDerivative_analyticOnNhd_chart_of_local (K + 2)
    (Derivative.serreDerivative K y) U hUH hy₁
  have hy₃ := serreDerivative_analyticOnNhd_chart_of_local (K + 4)
    (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y)) U hUH hy₂
  have h₀ := hasDerivAt_comp_ofComplex_serreDerivative_of_differentiableAt
    K y z hzH (hy z hz).differentiableAt
  have h₁ := hasDerivAt_comp_ofComplex_serreDerivative_of_differentiableAt (K + 2)
    (Derivative.serreDerivative K y) z hzH (hy₁ z hz).differentiableAt
  have h₂ := hasDerivAt_comp_ofComplex_serreDerivative_of_differentiableAt (K + 4)
    (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y))
      z hzH (hy₂ z hz).differentiableAt
  have h₃ := hasDerivAt_comp_ofComplex_serreDerivative_of_differentiableAt (K + 6)
    (Derivative.serreDerivative (K + 4)
      (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y)))
        z hzH (hy₃ z hz).differentiableAt
  have hfour := canonicalSerreFourthDerivative_eq_neg_dotProduct K
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y z hop
  rw [hfour] at h₃
  rw [canonicalSerreCompanionSystem_apply, hasDerivAt_pi]
  intro i
  fin_cases i
  · convert h₀ using 1 <;> simp [canonicalSerreJet, Function.comp_def]
  · convert h₁ using 1 <;> simp [canonicalSerreJet, Function.comp_def]
  · convert h₂ using 1 <;> simp [canonicalSerreJet, Function.comp_def]
  · convert h₃ using 1 <;> simp [canonicalSerreJet, Function.comp_def]

theorem canonicalSerreJet_hasDerivAt_companion (K : ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y : ℍ → ℂ) (hy :
    MDiff y) (z : ℂ) (hz : z ∈ upperHalfPlaneSet) (hop : canonicalSerreOperator K 0 a₁ a₀ b₁ b₀ da₁
    da₀ db₁ db₀ y (UpperHalfPlane.ofComplex z) = 0) : HasDerivAt (fun w ↦ canonicalSerreJet K y
    (UpperHalfPlane.ofComplex w)) (canonicalSerreCompanionSystem K (fun w ↦
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (UpperHalfPlane.ofComplex w)) z
    (canonicalSerreJet K y (UpperHalfPlane.ofComplex z))) z := by
  exact canonicalSerreJet_hasDerivAt_companion_of_local_analytic K
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y upperHalfPlaneSet
    (fun _ h ↦ h) ((UpperHalfPlane.mdifferentiable_iff.mp hy).analyticOnNhd
      isOpen_upperHalfPlaneSet) z hz hop
theorem canonicalSerreJet_hasDerivAt_companion_weights_of_local_analytic (k l : ℂ) (a₁ a₀ b₁ b₀ da₁
    da₀ db₁ db₀ y : ℍ → ℂ) (U : Set ℂ) (hUH : U ⊆ upperHalfPlaneSet) (hy :
    AnalyticOnNhd ℂ (y ∘ UpperHalfPlane.ofComplex) U) (z : ℂ) (hz : z ∈ U) (hop :
    canonicalSerreOperator k l a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y (UpperHalfPlane.ofComplex z) = 0) :
    HasDerivAt (fun w ↦ canonicalSerreJet (k + l) y (UpperHalfPlane.ofComplex w))
    (canonicalSerreCompanionSystem (k + l) (fun w ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀
    db₁ db₀ (UpperHalfPlane.ofComplex w)) z (canonicalSerreJet (k + l) y (UpperHalfPlane.ofComplex
    z))) z := by
  apply canonicalSerreJet_hasDerivAt_companion_of_local_analytic (k + l)
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y U hUH hy z hz
  simpa [canonicalSerreOperator, productSerreDerivativeVector,
    productSerreDerivativeTwo, productSerreDerivativeThree,
    productSerreDerivativeFour, add_assoc] using hop


/-- The same bridge with the operator written using its two original input weights. -/
theorem canonicalSerreJet_hasDerivAt_companion_weights (k l : ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y : ℍ
    → ℂ) (hy : MDiff y) (z : ℂ) (hz : z ∈ upperHalfPlaneSet) (hop : canonicalSerreOperator k l a₁ a₀
    b₁ b₀ da₁ da₀ db₁ db₀ y (UpperHalfPlane.ofComplex z) = 0) : HasDerivAt (fun w ↦
    canonicalSerreJet (k + l) y (UpperHalfPlane.ofComplex w)) (canonicalSerreCompanionSystem (k + l)
    (fun w ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (UpperHalfPlane.ofComplex w))
    z (canonicalSerreJet (k + l) y (UpperHalfPlane.ofComplex z))) z := by
  exact canonicalSerreJet_hasDerivAt_companion_weights_of_local_analytic k l
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y upperHalfPlaneSet
    (fun _ h ↦ h) ((UpperHalfPlane.mdifferentiable_iff.mp hy).analyticOnNhd
      isOpen_upperHalfPlaneSet) z hz hop

/-- Tensor products of two ordered two-dimensional jet frames, with columns ordered
`(0,0),(1,0),(0,1),(1,1)`, matching the displayed tensor-jet coordinate order. -/
@[expose] def tensorJetFrame [Mul R] (F G : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  !![F 0 0 * G 0 0, F 0 1 * G 0 0, F 0 0 * G 0 1, F 0 1 * G 0 1;
     F 1 0 * G 0 0, F 1 1 * G 0 0, F 1 0 * G 0 1, F 1 1 * G 0 1;
     F 0 0 * G 1 0, F 0 1 * G 1 0, F 0 0 * G 1 1, F 0 1 * G 1 1;
     F 1 0 * G 1 0, F 1 1 * G 1 0, F 1 0 * G 1 1, F 1 1 * G 1 1]
/-- Determinant of the tensor-product jet frame in the displayed coordinate convention. -/
theorem det_tensorJetFrame [CommRing R] (F G : Matrix (Fin 2) (Fin 2) R) : (tensorJetFrame F G).det
    = F.det ^ 2 * G.det ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [tensorJetFrame, Matrix.det_fin_three, Matrix.det_fin_two, Fin.sum_univ_four,
    Fin.succAbove]
  ring

/-- Tensor continuation respects composition of the two supplied continuation matrices. -/
theorem tensorJetFrame_mul [CommSemiring R] (F₁ F₂ G₁ G₂ : Matrix (Fin 2) (Fin 2) R) :
    tensorJetFrame F₁ G₁ * tensorJetFrame F₂ G₂ = tensorJetFrame (F₁ * F₂) (G₁ * G₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensorJetFrame, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;>
    ring

/-- The tensor continuation of two identity matrices is the identity. -/
@[simp]
theorem tensorJetFrame_one [MulZeroOneClass R] :
    tensorJetFrame (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tensorJetFrame]

/-- The ordinary equations `D² - 1` and `D² - 4` have nonzero cyclicity obstruction `12`. -/
theorem ordinary_cyclicityDelta : cyclicityDelta (0 : ℤ) (-1) 0 (-4) 0 0 = 12 := by decide

/-- Equal ordinary equations have zero cyclicity obstruction, so the four-dimensional endpoint does
not apply. -/
theorem equalEquation_cyclicityDelta : cyclicityDelta (0 : ℤ) (-1) 0 (-1) 0 0 = 0 := by decide

/-- The zero graded derivative used by constant-coefficient ordinary equations. -/
def zeroRowDerivative [Zero R] : Fin 4 → R → R := fun _ _ ↦ 0

/-- For `D² - 1` and `D² - 4`, the fourth cyclic row is `(41,0,0,20)`. -/
theorem ordinary_cyclicRowFour : cyclicRowFour zeroRowDerivative (0 : ℚ) (-1) 0 (-4) 0 0 0 0 = ![41,
    0, 0, 20] := by
  ext j
  fin_cases j <;> norm_num [cyclicRowFour_eq, zeroRowDerivative]

/-- The resulting canonical equation is exactly `D⁴ - 10D² + 9`. -/
theorem ordinary_canonicalCoefficientRow : canonicalCoefficientRow zeroRowDerivative (0 : ℚ) (-1) 0
    (-4) 0 0 0 0 = ![9, 0, -10, 0] := by
  symm
  apply eq_canonicalCoefficientRow_of_vecMul_eq zeroRowDerivative (0 : ℚ) (-1) 0 (-4) 0 0 0 0
  · norm_num [cyclicityDelta]
  · ext j
    fin_cases j <;>
      norm_num [cyclicRowFour_eq, zeroRowDerivative, cyclicMatrix, cyclicRowZero, cyclicRowOne,
        cyclicRowTwo, cyclicRowThree, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- The four tensor indicial exponents in the coordinate order used throughout this file. -/
@[expose] def tensorIndicialSpectrum [Add R] (alpha beta : Fin 2 → R) : Fin 4 → R :=
  ![alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1]

/-- The four entries of the tensor indicial spectrum in tensor-coordinate order. -/
theorem tensorIndicialSpectrum_eq [Add R] (alpha beta : Fin 2 → R) :
    tensorIndicialSpectrum alpha beta =
      ![alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1] := rfl

/-- The tensor spectrum consists exactly of all pairwise sums, with multiplicity and without a
distinctness assumption. -/
theorem range_tensorIndicialSpectrum [AddCommMonoid R] (alpha beta : Fin 2 → R) : Set.range
    (tensorIndicialSpectrum alpha beta) = {alpha i + beta j | (i : Fin 2) (j : Fin 2)} := by
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    fin_cases m
    · exact ⟨0, 0, rfl⟩
    · exact ⟨1, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩
  · rintro ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

/-- The tensor indicial spectrum as an indexed multiset.  Unlike `Set.range`, this retains repeated
pairwise sums. -/
@[expose] def tensorIndicialMultiset [Add R] (alpha beta : Fin 2 → R) : Multiset R :=
  [alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1]

/-- The indexed multiset contains the four pairwise sums in the tensor-coordinate order, with no
distinctness hypothesis. -/
theorem tensorIndicialMultiset_eq [Add R] (alpha beta : Fin 2 → R) :
    tensorIndicialMultiset alpha beta =
      [alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1] := rfl

/-- The Euler companion matrix of a monic second-order equation. -/
def secondOrderEulerCompanion [Zero R] [One R] [Neg R] (a₁ a₀ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -a₀, -a₁]

/-- The ordinary Euler residue of a second-order Serre equation at a cusp where the limiting value
of `E₂` is `E`. -/
def secondOrderSerreEulerResidueAt (E k a₁ a₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![k * 12⁻¹ * E, 1; -a₀, (k + 2) * 12⁻¹ * E - a₁]

/-- The ordinary Euler residue of a weight-`k` second-order Serre equation at a cusp where `E₂` has
constant term one.  In contrast with `secondOrderEulerCompanion`, this matrix includes the two
changes of derivative from `Dₖ` and `Dₖ₊₂` to the ordinary Euler derivative. -/
@[expose] def secondOrderSerreEulerResidue (k a₁ a₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![k * 12⁻¹, 1; -a₀, (k + 2) * 12⁻¹ - a₁]

/-- Specializing the general second-order cusp residue at `E₂(0)=1` gives the residue used by the
indicial calculation. -/
theorem secondOrderSerreEulerResidueAt_one (k a₁ a₀ : ℂ) : secondOrderSerreEulerResidueAt 1 k a₁ a₀
    = secondOrderSerreEulerResidue k a₁ a₀ := by
  simp only [secondOrderSerreEulerResidueAt, secondOrderSerreEulerResidue, mul_one]

/-- Coefficient limits together with `E₂ → 1` produce the corrected second-order Euler residue.
This is the limit bridge behind the constant matrix used in the cusp calculation. -/
theorem tendsto_secondOrderSerreEulerResidueAt_one {X : Type*} {L : Filter X} (E a₁ a₀ : X → ℂ) (k
    a₁₀ a₀₀ : ℂ) (hE : Filter.Tendsto E L (nhds 1)) (ha₁ : Filter.Tendsto a₁ L (nhds a₁₀)) (ha₀ :
    Filter.Tendsto a₀ L (nhds a₀₀)) : Filter.Tendsto (fun x ↦ secondOrderSerreEulerResidueAt (E x) k
    (a₁ x) (a₀ x)) L (nhds (secondOrderSerreEulerResidue k a₁₀ a₀₀)) := by
  have hw (w : ℂ) : Filter.Tendsto (fun x ↦ w * 12⁻¹ * E x) L
      (nhds (w * 12⁻¹)) := by
    simpa only [mul_one] using
      ((tendsto_const_nhds : Filter.Tendsto (fun _ : X ↦ w * 12⁻¹) L
        (nhds (w * 12⁻¹))).mul hE)
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [secondOrderSerreEulerResidueAt, secondOrderSerreEulerResidue] using
      hw k
  · simpa [secondOrderSerreEulerResidueAt, secondOrderSerreEulerResidue] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : X ↦ (1 : ℂ)) L (nhds 1))
  · simpa [secondOrderSerreEulerResidueAt, secondOrderSerreEulerResidue] using
      ha₀.neg
  · simpa [secondOrderSerreEulerResidueAt, secondOrderSerreEulerResidue] using
      (hw (k + 2)).sub ha₁

/-- The ordinary Euler residue on the tensor jet at a general limiting value `E` of `E₂`. -/
def tensorSerreEulerResidueAt (E k l a₁ a₀ b₁ b₀ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(k + l) * 12⁻¹ * E, 1, 1, 0;
     -a₀, (k + 2 + l) * 12⁻¹ * E - a₁, 0, 1;
     -b₀, 0, (k + l + 2) * 12⁻¹ * E - b₁, 1;
     0, -b₀, -a₀, (k + l + 4) * 12⁻¹ * E - (a₁ + b₁)]

/-- The ordinary Euler residue on the tensor jet.  Its diagonal entries are the weight corrections
for the four coordinates of weights `k+l`, `k+l+2`, `k+l+2`, and `k+l+4`. This is the cusp residue
whose exponents enter the scalar canonical equation; the uncorrected `tensorSystemMatrix` is only
the graded-Serre recurrence. -/
def tensorSerreEulerResidue (k l a₁ a₀ b₁ b₀ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(k + l) * 12⁻¹, 1, 1, 0;
     -a₀, (k + 2 + l) * 12⁻¹ - a₁, 0, 1;
     -b₀, 0, (k + l + 2) * 12⁻¹ - b₁, 1;
     0, -b₀, -a₀, (k + l + 4) * 12⁻¹ - (a₁ + b₁)]

/-- The public matrix formula of the corrected tensor Euler residue. -/
theorem tensorSerreEulerResidue_eq (k l a₁ a₀ b₁ b₀ : ℂ) :
    tensorSerreEulerResidue k l a₁ a₀ b₁ b₀ =
      !![(k + l) * 12⁻¹, 1, 1, 0;
         -a₀, (k + 2 + l) * 12⁻¹ - a₁, 0, 1;
         -b₀, 0, (k + l + 2) * 12⁻¹ - b₁, 1;
         0, -b₀, -a₀, (k + l + 4) * 12⁻¹ - (a₁ + b₁)] := by
  simp only [tensorSerreEulerResidue]

/-- The tensor residue used below is exactly the specialization at `E₂(0)=1`. -/
theorem tensorSerreEulerResidueAt_one (k l a₁ a₀ b₁ b₀ : ℂ) : tensorSerreEulerResidueAt 1 k l a₁ a₀
    b₁ b₀ = tensorSerreEulerResidue k l a₁ a₀ b₁ b₀ := by
  simp only [tensorSerreEulerResidueAt, tensorSerreEulerResidue, mul_one]

/-- The tensor residue is likewise the actual limit obtained from `E₂ → 1` and the four coefficient
limits. -/
theorem tendsto_tensorSerreEulerResidueAt_one {X : Type*} {L : Filter X} (E a₁ a₀ b₁ b₀ : X → ℂ) (k
    l a₁₀ a₀₀ b₁₀ b₀₀ : ℂ) (hE : Filter.Tendsto E L (nhds 1)) (ha₁ : Filter.Tendsto a₁ L (nhds a₁₀))
    (ha₀ : Filter.Tendsto a₀ L (nhds a₀₀)) (hb₁ : Filter.Tendsto b₁ L (nhds b₁₀)) (hb₀ :
    Filter.Tendsto b₀ L (nhds b₀₀)) : Filter.Tendsto (fun x ↦ tensorSerreEulerResidueAt (E x) k l
    (a₁ x) (a₀ x) (b₁ x) (b₀ x)) L (nhds (tensorSerreEulerResidue k l a₁₀ a₀₀ b₁₀ b₀₀)) := by
  have hw (w : ℂ) : Filter.Tendsto (fun x ↦ w * 12⁻¹ * E x) L
      (nhds (w * 12⁻¹)) := by
    simpa only [mul_one] using
      ((tendsto_const_nhds : Filter.Tendsto (fun _ : X ↦ w * 12⁻¹) L
        (nhds (w * 12⁻¹))).mul hE)
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    first
      | simpa [tensorSerreEulerResidueAt, tensorSerreEulerResidue] using hw (k + l)
      | simpa [tensorSerreEulerResidueAt, tensorSerreEulerResidue] using
          (hw (k + 2 + l)).sub ha₁
      | simpa [tensorSerreEulerResidueAt, tensorSerreEulerResidue] using
          (hw (k + l + 2)).sub hb₁
      | simpa [tensorSerreEulerResidueAt, tensorSerreEulerResidue] using
          (hw (k + l + 4)).sub (ha₁.add hb₁)
      | simpa [tensorSerreEulerResidueAt, tensorSerreEulerResidue] using ha₀.neg
      | simpa [tensorSerreEulerResidueAt, tensorSerreEulerResidue] using hb₀.neg
      | simpa [tensorSerreEulerResidueAt, tensorSerreEulerResidue] using
          (tendsto_const_nhds : Filter.Tendsto (fun _ : X ↦ (1 : ℂ)) L (nhds 1))
      | simpa [tensorSerreEulerResidueAt, tensorSerreEulerResidue] using
          (tendsto_const_nhds : Filter.Tendsto (fun _ : X ↦ (0 : ℂ)) L (nhds 0))

/-- The constant term of the weight-`w` Serre derivative at a cusp where `E₂(0)=1` and the ordinary
Euler derivative of the coefficient has zero constant term. -/
@[expose] def cuspSerreDerivative (w x : ℂ) : ℂ := -w * 12⁻¹ * x

/-- The cusp specialization of the derivative used to form the fourth cyclic row. -/
def cuspThirdCyclicRowDerivative : Fin 4 → ℂ → ℂ :=
  fun j ↦ cuspSerreDerivative (thirdCyclicCoefficientWeight j)

/-- The cyclic matrix specialized to the constant terms of the four coefficient functions. -/
@[expose] def cuspCyclicMatrix (a₁ a₀ b₁ b₀ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  cyclicMatrix a₁ a₀ b₁ b₀
    (cuspSerreDerivative 2 a₁) (cuspSerreDerivative 4 a₀)
    (cuspSerreDerivative 2 b₁) (cuspSerreDerivative 4 b₀)

/-- The canonical scalar coefficients specialized at the cusp.  Both the derivatives of the original
coefficients and those of the third cyclic row use their actual Serre weights. -/
def cuspCanonicalCoefficientRow (a₁ a₀ b₁ b₀ : ℂ) : Fin 4 → ℂ :=
  canonicalCoefficientRow cuspThirdCyclicRowDerivative a₁ a₀ b₁ b₀
    (cuspSerreDerivative 2 a₁) (cuspSerreDerivative 4 a₀)
    (cuspSerreDerivative 2 b₁) (cuspSerreDerivative 4 b₀)

/-- On the cyclic locus, the cyclic-jet change of coordinates intertwines the corrected tensor Euler
residue with the ordinary companion residue of the canonical scalar equation.  This is the matrix
bridge missing from the uncorrected cusp endpoint. -/
theorem cuspCyclicMatrix_mul_tensorSerreEulerResidue (k l a₁ a₀ b₁ b₀ : ℂ) (hδ : cyclicityDelta a₁
    a₀ b₁ b₀ (cuspSerreDerivative 2 a₁) (cuspSerreDerivative 2 b₁) ≠ 0) : cuspCyclicMatrix a₁ a₀ b₁
    b₀ * tensorSerreEulerResidue k l a₁ a₀ b₁ b₀ = canonicalSerreCompanionMatrix (k + l) 1
    (cuspCanonicalCoefficientRow a₁ a₀ b₁ b₀) * cuspCyclicMatrix a₁ a₀ b₁ b₀ := by
  have hc := canonicalCoefficientRow_vecMul_cyclicMatrix
    cuspThirdCyclicRowDerivative a₁ a₀ b₁ b₀
      (cuspSerreDerivative 2 a₁) (cuspSerreDerivative 4 a₀)
      (cuspSerreDerivative 2 b₁) (cuspSerreDerivative 4 b₀) hδ
  ext i j
  have hcj := congrFun hc j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [cuspCyclicMatrix, tensorSerreEulerResidue, canonicalSerreCompanionMatrix,
      cuspCanonicalCoefficientRow, cyclicRowFour_eq, cuspThirdCyclicRowDerivative,
      thirdCyclicCoefficientWeight, cuspSerreDerivative,
      cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo, cyclicRowThree,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, cons_val_zero, cons_val_one, cons_val_succ, Function.comp_apply, Matrix.vecMul,
      dotProduct, Pi.neg_apply] at hcj ⊢
  all_goals first
    | (ring; done)
    | (linear_combination hcj)

/-- The corrected tensor residue and the scalar canonical companion residue have the same
characteristic polynomial on the cyclic locus.  This is the scalar indicial polynomial of the
canonical fourth-order equation, now obtained from the actual weight-corrected factor residues. -/
theorem tensorSerreEulerResidue_charpoly_eq_canonical (k l a₁ a₀ b₁ b₀ : ℂ) (hδ : cyclicityDelta a₁
    a₀ b₁ b₀ (cuspSerreDerivative 2 a₁) (cuspSerreDerivative 2 b₁) ≠ 0) : (tensorSerreEulerResidue k
    l a₁ a₀ b₁ b₀).charpoly = (canonicalSerreCompanionMatrix (k + l) 1 (cuspCanonicalCoefficientRow
    a₁ a₀ b₁ b₀)).charpoly := by
  symm
  apply Matrix.charpoly_eq_of_mul_eq_mul
      (P := cuspCyclicMatrix a₁ a₀ b₁ b₀)
  · simpa [cuspCyclicMatrix, det_cyclicMatrix] using hδ
  · exact (cuspCyclicMatrix_mul_tensorSerreEulerResidue k l a₁ a₀ b₁ b₀ hδ).symm

private theorem tensorJetFrame_col_symbolic [Mul R] (F G : Matrix (Fin 2) (Fin 2) R) (m : Fin
    4) : (tensorJetFrame F G).col m = ![F 0 (tensorLeftIndex m) * G 0 (tensorRightIndex m), F 1
    (tensorLeftIndex m) * G 0 (tensorRightIndex m), F 0 (tensorLeftIndex m) * G 1 (tensorRightIndex
    m), F 1 (tensorLeftIndex m) * G 1 (tensorRightIndex m)] := by
  fin_cases m <;> ext i <;> fin_cases i <;>
    simp [tensorJetFrame, Matrix.col, tensorLeftIndex, tensorRightIndex]

private theorem tensorIndicialSpectrum_apply_symbolic [Add R] (alpha beta : Fin 2 → R) (m : Fin 4) :
    tensorIndicialSpectrum alpha beta m = alpha (tensorLeftIndex m) + beta (tensorRightIndex m) :=
    by
  fin_cases m <;> simp [tensorIndicialSpectrum, tensorLeftIndex, tensorRightIndex]

/-- Tensoring eigenvectors of the two weight-corrected factor residues gives an eigenvector of the
weight-corrected tensor residue.  Thus its four exponents are the pairwise sums of the actual factor
exponents, rather than those of the uncorrected graded matrix. -/
theorem tensorSerreEulerResidue_mulVec_tensorJetFrame_col (k l a₁ a₀ b₁ b₀ : ℂ) (alpha beta : Fin 2
    → ℂ) (F G : Matrix (Fin 2) (Fin 2) ℂ) (hF : ∀ i, secondOrderSerreEulerResidue k a₁ a₀ *ᵥ F.col i
    = alpha i • F.col i) (hG : ∀ j, secondOrderSerreEulerResidue l b₁ b₀ *ᵥ G.col j = beta j • G.col
    j) (m : Fin 4) : tensorSerreEulerResidue k l a₁ a₀ b₁ b₀ *ᵥ (tensorJetFrame F G).col m =
    tensorIndicialSpectrum alpha beta m • (tensorJetFrame F G).col m := by
  have hf₀ := congrFun (hF (tensorLeftIndex m)) 0
  have hf₁ := congrFun (hF (tensorLeftIndex m)) 1
  have hg₀ := congrFun (hG (tensorRightIndex m)) 0
  have hg₁ := congrFun (hG (tensorRightIndex m)) 1
  simp only [tensorJetFrame_col_symbolic, tensorIndicialSpectrum_apply_symbolic]
  ext i
  fin_cases i <;>
    simp only [secondOrderSerreEulerResidue, tensorSerreEulerResidue, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Matrix.cons_val_succ, Matrix.cons_val_succ', Fin.zero_eta,
      Fin.isValue, Function.comp_apply, Pi.smul_apply, col_apply, smul_eq_mul]
      at hf₀ hf₁ hg₀ hg₁ ⊢
  all_goals first
    | (linear_combination G 0 (tensorRightIndex m) * hf₀ + F 0 (tensorLeftIndex m) * hg₀)
    | (linear_combination G 0 (tensorRightIndex m) * hf₁ + F 1 (tensorLeftIndex m) * hg₀)
    | (linear_combination F 0 (tensorLeftIndex m) * hg₁ + G 1 (tensorRightIndex m) * hf₀)
    | (linear_combination G 1 (tensorRightIndex m) * hf₁ + F 1 (tensorLeftIndex m) * hg₁)

/-- Tensoring eigenvectors of the two supplied Euler companion matrices gives an eigenvector of the
actual tensor first-order matrix, with eigenvalue the corresponding pairwise sum. -/
theorem tensorSystemMatrix_mulVec_tensorJetFrame_col [CommRing R] (a₁ a₀ b₁ b₀ : R) (alpha beta :
    Fin 2 → R) (F G : Matrix (Fin 2) (Fin 2) R) (hF : ∀ i, secondOrderEulerCompanion a₁ a₀ *ᵥ F.col
    i = alpha i • F.col i) (hG : ∀ j, secondOrderEulerCompanion b₁ b₀ *ᵥ G.col j = beta j • G.col j)
    (m : Fin 4) : tensorSystemMatrix a₁ a₀ b₁ b₀ *ᵥ (tensorJetFrame F G).col m =
    tensorIndicialSpectrum alpha beta m • (tensorJetFrame F G).col m := by
  have hf₀ := congrFun (hF (tensorLeftIndex m)) 0
  have hf₁ := congrFun (hF (tensorLeftIndex m)) 1
  have hg₀ := congrFun (hG (tensorRightIndex m)) 0
  have hg₁ := congrFun (hG (tensorRightIndex m)) 1
  simp only [tensorJetFrame_col_symbolic, tensorIndicialSpectrum_apply_symbolic]
  ext i
  fin_cases i <;>
    simp only [secondOrderEulerCompanion, tensorSystemMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Matrix.cons_val_succ, Matrix.cons_val_succ', Fin.zero_eta,
      Fin.isValue, Function.comp_apply, Pi.smul_apply, col_apply, smul_eq_mul]
      at hf₀ hf₁ hg₀ hg₁ ⊢
  all_goals first
    | (linear_combination G 0 (tensorRightIndex m) * hf₀ + F 0 (tensorLeftIndex m) * hg₀)
    | (linear_combination G 0 (tensorRightIndex m) * hf₁ + F 1 (tensorLeftIndex m) * hg₀)
    | (linear_combination F 0 (tensorLeftIndex m) * hg₁ + G 1 (tensorRightIndex m) * hf₀)
    | (linear_combination G 1 (tensorRightIndex m) * hf₁ + F 1 (tensorLeftIndex m) * hg₁)

/-- Invertible supplied Euler eigenframes give a full eigenbasis of the actual tensor matrix. The
accompanying spectrum is a multiset, so coincident pairwise sums are retained. -/
theorem tensorEulerEigenbasis_and_spectrum [Field R] (a₁ a₀ b₁ b₀ : R) (alpha beta : Fin 2 → R) (F G
    : Matrix (Fin 2) (Fin 2) R) (hF : ∀ i, secondOrderEulerCompanion a₁ a₀ *ᵥ F.col i = alpha i •
    F.col i) (hG : ∀ j, secondOrderEulerCompanion b₁ b₀ *ᵥ G.col j = beta j • G.col j) (hFdet :
    F.det ≠ 0) (hGdet : G.det ≠ 0) : (tensorJetFrame F G).Nonsingular ∧ (∀ m, tensorSystemMatrix a₁
    a₀ b₁ b₀ *ᵥ (tensorJetFrame F G).col m = tensorIndicialSpectrum alpha beta m • (tensorJetFrame F
    G).col m) ∧ tensorIndicialMultiset alpha beta = [alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 +
    beta 1, alpha 1 + beta 1] := by
  refine ⟨Matrix.nonsingular_iff_det_ne_zero.mpr ?_, ?_, tensorIndicialMultiset_eq alpha beta⟩
  · rw [det_tensorJetFrame]
    simp [hFdet, hGdet]
  · exact tensorSystemMatrix_mulVec_tensorJetFrame_col a₁ a₀ b₁ b₀ alpha beta F G hF hG

/-- Invertible eigenframes of the corrected factor residues give a full eigenbasis of the corrected
tensor residue.  This is the spectral statement used at a modular cusp. -/
theorem tensorSerreEulerEigenbasis_and_spectrum (k l a₁ a₀ b₁ b₀ : ℂ) (alpha beta : Fin 2 → ℂ) (F G
    : Matrix (Fin 2) (Fin 2) ℂ) (hF : ∀ i, secondOrderSerreEulerResidue k a₁ a₀ *ᵥ F.col i = alpha i
    • F.col i) (hG : ∀ j, secondOrderSerreEulerResidue l b₁ b₀ *ᵥ G.col j = beta j • G.col j) (hFdet
    : F.det ≠ 0) (hGdet : G.det ≠ 0) : (tensorJetFrame F G).Nonsingular ∧ (∀ m,
    tensorSerreEulerResidue k l a₁ a₀ b₁ b₀ *ᵥ (tensorJetFrame F G).col m = tensorIndicialSpectrum
    alpha beta m • (tensorJetFrame F G).col m) ∧ tensorIndicialMultiset alpha beta = [alpha 0 + beta
    0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1] := by
  refine ⟨Matrix.nonsingular_iff_det_ne_zero.mpr ?_, ?_, tensorIndicialMultiset_eq alpha beta⟩
  · rw [det_tensorJetFrame]
    simp [hFdet, hGdet]
  · exact tensorSerreEulerResidue_mulVec_tensorJetFrame_col
      k l a₁ a₀ b₁ b₀ alpha beta F G hF hG

/-- The scalar indicial polynomial of the four pairwise-sum exponents, with multiplicity. -/
def tensorSerreIndicialPolynomial (alpha beta : Fin 2 → ℂ) : Polynomial ℂ :=
  ∏ m, (Polynomial.X - Polynomial.C (tensorIndicialSpectrum alpha beta m))

/-- An invertible pair of factor eigenframes identifies the corrected tensor characteristic
polynomial with the scalar polynomial of the four pairwise-sum exponents. -/
theorem charpoly_tensorSerreEulerResidue_eq_indicialPolynomial (k l a₁ a₀ b₁ b₀ : ℂ) (alpha beta :
    Fin 2 → ℂ) (F G : Matrix (Fin 2) (Fin 2) ℂ) (hF : ∀ i, secondOrderSerreEulerResidue k a₁ a₀ *ᵥ
    F.col i = alpha i • F.col i) (hG : ∀ j, secondOrderSerreEulerResidue l b₁ b₀ *ᵥ G.col j = beta j
    • G.col j) (hFdet : F.det ≠ 0) (hGdet : G.det ≠ 0) : (tensorSerreEulerResidue k l a₁ a₀ b₁
    b₀).charpoly = tensorSerreIndicialPolynomial alpha beta := by
  let A := tensorSerreEulerResidue k l a₁ a₀ b₁ b₀
  let T := tensorJetFrame F G
  let L := tensorIndicialSpectrum alpha beta
  have hT : T.Nonsingular :=
    (tensorSerreEulerEigenbasis_and_spectrum
      k l a₁ a₀ b₁ b₀ alpha beta F G hF hG hFdet hGdet).1
  have heig : ∀ m, A *ᵥ T.col m = L m • T.col m :=
    tensorSerreEulerResidue_mulVec_tensorJetFrame_col
      k l a₁ a₀ b₁ b₀ alpha beta F G hF hG
  have hmul : A * T = T * Matrix.diagonal L := by
    ext i j
    have hij := congrFun (heig j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hij
  rw [Matrix.charpoly_eq_of_mul_eq_mul
    (Matrix.nonsingular_iff_det_ne_zero.mp hT) hmul]
  simpa [L, tensorSerreIndicialPolynomial] using Matrix.charpoly_diagonal L

end TauCeti.BinaryTensorCyclicity
