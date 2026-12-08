/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import TauCeti.RingTheory.Polynomial.Resultant.LinearSubst

/-!
# Checks for the resultant under linear changes of variables

* Substituting `diag(a, 1)` in `(X₀ᵈ, X₁ᵈ)` gives `(aᵈ X₀ᵈ, X₁ᵈ)`, whose resultant is
  `(aᵈ)ᵈ = a ^ (d²)`: the exponent `d²` of the substitution formula
  (`TauCeti.Examples.ResultantLinearSubst.binaryResultant_C_pow_mul_X_pow_X_pow`).
* Substituting the swap matrix in `(X₀ᵈ, X₁ᵈ)` gives `(X₁ᵈ, X₀ᵈ)`, with resultant
  `(-1) ^ (d²)`, the orientation `Res(X₁ᵈ, X₀ᵈ) = (-1) ^ d`
  (`TauCeti.Examples.ResultantLinearSubst.binaryResultant_X_pow_X_pow_swap`).
* Over `ℚ`, the homogeneous conjugate `adj(A) ∘ F ∘ A` of `F = (X₀², X₁²)` by `A = diag(2, 1)` is
  `(4 X₀², 2 X₁²)`, a lift of `A⁻¹ ∘ z² ∘ A = 2 z²`, and its resultant is `64 = 2 ^ (2² + 2)`
  (`TauCeti.Examples.ResultantLinearSubst.conj_diagonal_two_one_sq`,
  `TauCeti.Examples.ResultantLinearSubst.binaryResultant_conj_diagonal_two_one_sq`).
-/

open MvPolynomial Matrix

public section

namespace TauCeti.Examples.ResultantLinearSubst

variable {R : Type*} [CommRing R]

/-- `Res_{d,d}(aᵈ X₀ᵈ, X₁ᵈ) = a ^ (d²)`, read off from the substitution of `diag(a, 1)`. -/
theorem binaryResultant_C_pow_mul_X_pow_X_pow (a : R) (d : ℕ) :
    (C (a ^ d) * X 0 ^ d : MvPolynomial (Fin 2) R).binaryResultant (X 1 ^ d) d d =
      a ^ (d * d) := by
  have h₀ : linearSubst (diagonal ![a, 1]) (X 0 ^ d : MvPolynomial (Fin 2) R) =
      C (a ^ d) * X 0 ^ d := by
    simp [diagonal, Fin.sum_univ_two, mul_pow]
  have h₁ : linearSubst (diagonal ![a, 1]) (X 1 ^ d : MvPolynomial (Fin 2) R) = X 1 ^ d := by
    simp [diagonal]
  rw [← h₀, ← h₁, binaryResultant_linearSubst _ (isHomogeneous_X_pow 0 d)
    (isHomogeneous_X_pow 1 d), binaryResultant_X_pow_X_pow]
  simp

/-- `Res_{d,d}(X₁ᵈ, X₀ᵈ) = (-1) ^ (d²)`, read off from the substitution of the swap matrix. -/
theorem binaryResultant_X_pow_X_pow_swap (d : ℕ) :
    (X 1 ^ d : MvPolynomial (Fin 2) R).binaryResultant (X 0 ^ d) d d = (-1) ^ (d * d) := by
  have h₀ : linearSubst !![0, 1; 1, 0] (X 0 ^ d : MvPolynomial (Fin 2) R) = X 1 ^ d := by
    simp [Fin.sum_univ_two]
  have h₁ : linearSubst !![0, 1; 1, 0] (X 1 ^ d : MvPolynomial (Fin 2) R) = X 0 ^ d := by
    simp [Fin.sum_univ_two]
  calc (X 1 ^ d : MvPolynomial (Fin 2) R).binaryResultant (X 0 ^ d) d d
      = (linearSubst !![0, 1; 1, 0] (X 0 ^ d : MvPolynomial (Fin 2) R)).binaryResultant
          (linearSubst !![0, 1; 1, 0] (X 1 ^ d)) d d := by rw [h₀, h₁]
    _ = (-1) ^ (d * d) := by
      rw [binaryResultant_linearSubst _ (isHomogeneous_X_pow 0 d) (isHomogeneous_X_pow 1 d),
        binaryResultant_X_pow_X_pow]
      simp [det_fin_two]

/-- The homogeneous conjugate of `(X₀², X₁²)` by `diag(2, 1)` is `(4 X₀², 2 X₁²)`. -/
theorem conj_diagonal_two_one_sq :
    (fun i ↦ ∑ j, (!![(2 : ℚ), 0; 0, 1]).adjugate i j •
      linearSubst !![(2 : ℚ), 0; 0, 1] (![X 0 ^ 2, X 1 ^ 2] j)) =
      ![C 4 * X 0 ^ 2, C 2 * X 1 ^ 2] := by
  ext1 i
  fin_cases i
  · have h : (C 2 * X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 = C 4 * X 0 ^ 2 := by
      rw [mul_pow, ← map_pow]
      norm_num
    simpa [adjugate_fin_two_of, Fin.sum_univ_two] using h
  · simp [adjugate_fin_two_of, Fin.sum_univ_two, smul_eq_C_mul]

/-- The homogeneous conjugate `(4 X₀², 2 X₁²)` of `(X₀², X₁²)` by `diag(2, 1)` has resultant
`64 = 2 ^ (2² + 2)`. -/
theorem binaryResultant_conj_diagonal_two_one_sq :
    (C 4 * X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).binaryResultant (C 2 * X 1 ^ 2) 2 2 = 64 := by
  have h := binaryResultant_sum_adjugate_smul_linearSubst !![(2 : ℚ), 0; 0, 1]
    (F := ![X 0 ^ 2, X 1 ^ 2]) (d := 2) (fun i ↦ by fin_cases i <;> exact isHomogeneous_X_pow _ _)
  rw [congrFun conj_diagonal_two_one_sq 0, congrFun conj_diagonal_two_one_sq 1] at h
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, binaryResultant_X_pow_X_pow] at h
  rw [h]
  norm_num [det_fin_two]

end TauCeti.Examples.ResultantLinearSubst
