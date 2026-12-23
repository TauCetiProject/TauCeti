/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian

/-!
# Modular covariant differential equations

This file defines the cofactor differential operator attached to a holomorphic family. Its
Laplace expansion has coefficients given by signed minors, it annihilates every component of the
family, and its leading coefficient is the modular Wronskian. Each cofactor coefficient satisfies
a slash law of the retained-column weight with the determinant multiplier of the component
transformation matrix.

## References

T. Gannon, _The theory of vector-valued modular forms for the modular group_, arXiv:1310.4458,
Lemma 2.2(a)--(b) and equation (16). Here `cofactorCoeff k F j` is `(-1)^(s+j)` times the
minor omitting column `j`, so the coefficient of the order-`s` term is
`+modularWronskian k F`.
-/

public section
noncomputable section

open scoped BigOperators
open UpperHalfPlane Derivative
open scoped MatrixGroups Manifold ModularForm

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

theorem cofactorOperator_apply {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) :
    cofactorOperator k F y τ = Matrix.det (cofactorMatrix k F y τ) := (rfl)

theorem cofactorCoeff_apply {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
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
@[simp] theorem cofactorCoeff_last {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ) :
    cofactorCoeff k F (Fin.last s) = modularWronskian k F := by
  funext τ
  simp only [cofactorCoeff, Fin.val_last, Fin.succAbove_last, Fin.val_castSucc,
    modularWronskian_apply]
  rw [show s + s = 2 * s by omega, pow_mul]
  norm_num

/-- Every component row is annihilated by its cofactor operator. -/
@[simp] theorem cofactorOperator_component {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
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
      rw [sum_fin_serreWeights (s + 1) k]
      push_cast
      ring

/-- A cofactor coefficient transforms with the weight of its retained columns. -/
theorem cofactorCoeff_slash {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    {γ : SL(2, ℤ)} {A : Matrix (Fin s) (Fin s) ℂ} (hF : ∀ i, MDiff (F i))
    (hA : ∀ i, F i ∣[k] γ = ∑ j, A i j • F j) (l : Fin (s + 1)) :
    (cofactorCoeff k F l) ∣[(s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ)]
      γ = fun τ => A.det * cofactorCoeff k F l τ := by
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
  rw [TauCeti.det_serreIter_slash hF hA (fun t : Fin s => (Fin.succAbove l t).val)]
  funext τ
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Every cofactor coefficient of a holomorphic family is holomorphic. -/
theorem mdifferentiable_cofactorCoeff {s : ℕ} {F : Fin s → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i)) (k : ℤ) (j : Fin (s + 1)) :
    MDiff (cofactorCoeff k F j) := by
  unfold cofactorCoeff
  apply mdifferentiable_const.mul
  rw [show (fun τ ↦ Matrix.det
      (Matrix.of fun i t : Fin s ↦ serreIter k (Fin.succAbove j t).val (F i) τ)) =
      ∑ σ : Equiv.Perm (Fin s), (fun _ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
        ∏ t : Fin s, serreIter k (Fin.succAbove j t).val (F (σ t)) by
    funext τ
    simp [Matrix.det_apply, Finset.sum_apply, Finset.prod_apply, Units.smul_def]]
  exact MDifferentiable.sum fun σ _ ↦ mdifferentiable_const.mul
    (MDifferentiable.prod fun t _ ↦
      mdifferentiable_serreIter (hF _) k (Fin.succAbove j t).val)

end TauCeti.ModularCovariantDifferentialEquations
