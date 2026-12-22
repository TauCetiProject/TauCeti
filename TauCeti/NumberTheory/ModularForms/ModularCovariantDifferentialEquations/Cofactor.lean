/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Monic
public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian
public import TauCeti.NumberTheory.ModularForms.SlashAction.Determinant

/-!
# Modular covariant differential equations

Changing-weight Serre iterates define modular Wronskians and their cofactor differential
operators.  The Wronskian transforms by the determinant character and is not identically zero
for a linearly independent analytic family.

The cofactor construction gives a modular linear differential operator whose solution space
contains the components of a vector-valued modular form, and whose leading coefficient is the
modular Wronskian.

## References

T. Gannon, _The theory of vector-valued modular forms for the modular group_, arXiv:1310.4458,
Lemma 2.2(a)--(b) and equation (16). The original-text comparison, including the relative
cofactor sign convention, remains unverified; the identities below are proved independently.
-/

public section
noncomputable section

open scoped BigOperators
open UpperHalfPlane Derivative
open scoped MatrixGroups Manifold ModularForm
open Derivation

namespace TauCeti.ModularCovariantDifferentialEquations

/-- Component rows followed by the test-function row, with all covariant columns. -/
public def cofactorMatrix {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  Matrix.of fun i j => Fin.lastCases (serreIter k j.val y τ)
    (fun r : Fin s => serreIter k j.val (F r) τ) i

/-- The last-row determinant differential operator. -/
public def cofactorOperator {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) : ℍ → ℂ :=
  fun τ => Matrix.det (cofactorMatrix k F y τ)

/-- The last-row cofactor of a column, independent of the test function. -/
public def cofactorCoeff {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (j : Fin (s + 1)) : ℍ → ℂ :=
  fun τ => (-1 : ℂ) ^ (s + j.val) *
    Matrix.det (Matrix.of fun i t : Fin s => serreIter k (Fin.succAbove j t).val (F i) τ)

@[simp] theorem cofactorMatrix_last {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) (j : Fin (s + 1)) :
    cofactorMatrix k F y τ (Fin.last s) j = serreIter k j.val y τ := by
  simp [cofactorMatrix]

@[simp] theorem cofactorMatrix_castSucc {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) (r : Fin s) (j : Fin (s + 1)) :
    cofactorMatrix k F y τ r.castSucc j = serreIter k j.val (F r) τ := by
  simp [cofactorMatrix]

@[simp] theorem cofactorOperator_apply {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) :
    cofactorOperator k F y τ = Matrix.det (cofactorMatrix k F y τ) := (rfl)

@[simp] theorem cofactorCoeff_apply {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (j : Fin (s + 1)) (τ : ℍ) :
    cofactorCoeff k F j τ = (-1 : ℂ) ^ (s + j.val) *
      Matrix.det (Matrix.of fun i t : Fin s => serreIter k (Fin.succAbove j t).val (F i) τ) := (rfl)

/-- Laplace expansion of the cofactor operator along its last row. -/
theorem cofactorOperator_eq_sum {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) :
    cofactorOperator k F y =
      fun τ => ∑ j : Fin (s + 1), cofactorCoeff k F j τ * serreIter k j.val y τ := by
  funext τ
  rw [cofactorOperator, Matrix.det_succ_row _ (Fin.last s)]
  apply Finset.sum_congr rfl
  intro j _
  have hminor :
      (cofactorMatrix k F y τ).submatrix (Fin.last s).succAbove j.succAbove =
        Matrix.of fun i t : Fin s => serreIter k (j.succAbove t).val (F i) τ := by
    ext i t
    simp [cofactorMatrix]
  rw [hminor]
  simp only [cofactorMatrix, Matrix.of_apply, Fin.val_last, Fin.lastCases_last, cofactorCoeff]
  ring

/-- The last cofactor is exactly the modular Wronskian. -/
theorem cofactorCoeff_last {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ) :
    cofactorCoeff k F (Fin.last s) = modularWronskian k F := by
  funext τ
  simp only [cofactorCoeff, Fin.val_last, Fin.succAbove_last, Fin.val_castSucc,
    modularWronskian_apply]
  rw [show s + s = 2 * s by omega, pow_mul]
  norm_num

/-- Every component row is annihilated by its cofactor operator. -/
theorem cofactorOperator_component {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (i : Fin s) : cofactorOperator k F (F i) = 0 := by
  funext τ
  unfold cofactorOperator
  apply Matrix.det_zero_of_row_eq (i := Fin.last s) (j := i.castSucc)
    (Fin.castSucc_ne_last i).symm
  funext j
  simp [cofactorMatrix]
private lemma sum_succAbove_column_weights (s : ℕ) (k : ℤ) (l : Fin (s + 1)) :
    (∑ t : Fin s, (k + 2 * ((Fin.succAbove l t).val : ℤ))) =
      (s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ) := by
  have hall : ∀ n : ℕ, (∑ j : Fin n, (k + 2 * (j.val : ℤ))) =
      (n : ℤ) * (k + (n : ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, ih]
        push_cast
        ring
  have hsplit :
      (∑ j : Fin (s + 1), (k + 2 * (j.val : ℤ))) =
        (k + 2 * (l.val : ℤ)) +
          ∑ t : Fin s, (k + 2 * ((Fin.succAbove l t).val : ℤ)) :=
    Fin.sum_univ_succAbove
      (fun j : Fin (s + 1) => k + 2 * (j.val : ℤ)) l
  calc
    (∑ t : Fin s, (k + 2 * ((Fin.succAbove l t).val : ℤ))) =
        (∑ j : Fin (s + 1), (k + 2 * (j.val : ℤ))) -
          (k + 2 * (l.val : ℤ)) := by omega
    _ = (s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ) := by
      rw [hall (s + 1)]
      push_cast
      ring

/-- A cofactor coefficient transforms with the weight of its retained columns. -/
theorem cofactorCoeff_slash {s : ℕ} (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Γ →* GL (Fin s) ℂ) (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ (γ : Γ) i,
      (F i) ∣[k] (γ : SL(2, ℤ)) =
        fun τ => ∑ j, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i j * F j τ)
    (l : Fin (s + 1)) (γ : Γ) :
    (cofactorCoeff k F l) ∣[(s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ)]
      (γ : SL(2, ℤ)) =
      fun τ => Matrix.det (ρ γ : Matrix (Fin s) (Fin s) ℂ) *
        cofactorCoeff k F l τ := by
  unfold cofactorCoeff
  rw [show (fun z => (-1 : ℂ) ^ (s + l.val) *
      Matrix.det ((Matrix.of fun (i t : Fin s) =>
        serreIter k (Fin.succAbove l t).val (F i) z) : Matrix (Fin s) (Fin s) ℂ)) =
      ((-1 : ℂ) ^ (s + l.val)) •
        (fun z => Matrix.det ((Matrix.of fun (i t : Fin s) =>
          serreIter k (Fin.succAbove l t).val (F i) z) :
            Matrix (Fin s) (Fin s) ℂ)) by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]]
  rw [← sum_succAbove_column_weights s k l]
  rw [ModularForm.SL_smul_slash]
  have hmatrix : ∀ i, F i ∣[k] (γ : SL(2, ℤ)) =
      ∑ j, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i j • F j := by
    intro i
    rw [hρ]
    ext τ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [TauCeti.det_serreIter_slash hF hmatrix (fun t : Fin s => (Fin.succAbove l t).val)]
  funext τ
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end TauCeti.ModularCovariantDifferentialEquations
