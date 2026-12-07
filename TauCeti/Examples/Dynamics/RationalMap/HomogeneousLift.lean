/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import TauCeti.Dynamics.RationalMap.HomogeneousLift

/-!
# Checks for homogeneous lifts

* `(X₀², X₁²)` is a homogeneous lift of degree `2`, of the squaring map `z ↦ z²`
  (`TauCeti.Examples.HomogeneousLift.sq`).
* `(X₀², X₀ X₁)` is not a homogeneous lift: both forms vanish at `[0 : 1]`
  (`TauCeti.Examples.HomogeneousLift.not_exists_forms_eq_X_sq_X_mul_X`).
* A homogeneous lift of degree zero is a nonzero pair of constants
  (`TauCeti.Examples.HomogeneousLift.exists_eq_ofConst`).
* `(X₀² + 2 X₁², X₀ X₁)` is a homogeneous lift over `ℚ` of `z ↦ (z² + 2) / z`, with resultant `2`
  (`TauCeti.Examples.HomogeneousLift.binaryResultant_X_sq_add_two_X_mul_X`), and it sends
  `(1, 1)` to `(3, 1)` (`TauCeti.Examples.HomogeneousLift.eval_sqAddTwoDiv_one_one`).

These are the examples of J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona
Winter School (2010), §6.1.
-/

open MvPolynomial
open scoped Polynomial

public section

namespace TauCeti.Examples.HomogeneousLift

open TauCeti.HomogeneousLift

variable {K : Type*} [Field K]

variable (K) in
/-- The lift `(X₀², X₁²)` of the squaring map `z ↦ z²`, of degree `2` and resultant `1`. -/
noncomputable def sq : TauCeti.HomogeneousLift K 2 where
  forms := ![X 0 ^ 2, X 1 ^ 2]
  isHomogeneous_forms i := by
    fin_cases i
    · exact isHomogeneous_X_pow 0 2
    · exact isHomogeneous_X_pow 1 2
  forms_ne_zero h := pow_ne_zero 2 (X_ne_zero (1 : Fin 2)) (congrFun h 1)
  binaryResultant_forms_ne_zero := by simp

/-- `(X₀², X₀ X₁)` is not a homogeneous lift: both forms vanish at `(0, 1)`. -/
theorem not_exists_forms_eq_X_sq_X_mul_X :
    ¬ ∃ F : TauCeti.HomogeneousLift K 2, F.forms = ![X 0 ^ 2, X 0 * X 1] := by
  rintro ⟨F, hF⟩
  refine F.eval_ne_zero (x := ![0, 1]) (by simp [funext_iff, Fin.forall_fin_two]) ?_
  ext i
  fin_cases i <;> simp [hF]

/-- A homogeneous lift of degree zero is the constant lift at a nonzero vector. -/
theorem exists_eq_ofConst (F : TauCeti.HomogeneousLift K 0) :
    ∃ (c : Fin 2 → K) (hc : c ≠ 0), F = ofConst c hc :=
  ⟨_, _, F.eq_ofConst⟩

/-- `X₀² + 2 X₁²` is homogeneous of degree `2`. -/
theorem isHomogeneous_X_sq_add_two :
    (X 0 ^ 2 + C 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 :=
  (isHomogeneous_X_pow 0 2).add ((isHomogeneous_X_pow 1 2).C_mul 2)

/-- `Res_{2,2}(X₀² + 2 X₁², X₀ X₁) = 2`. -/
theorem binaryResultant_X_sq_add_two_X_mul_X :
    (X 0 ^ 2 + C 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).binaryResultant (X 0 * X 1) 2 2 = 2 := by
  have eF : (aeval ![Polynomial.X, 1] (X 0 ^ 2 + C 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) : ℚ[X]) =
      Polynomial.X ^ 2 + Polynomial.C 2 := by simp
  have e₀ : (aeval ![Polynomial.X, 1] (X 0 : MvPolynomial (Fin 2) ℚ) : ℚ[X]) =
      Polynomial.X ^ 1 := by simp
  have e₁ : (aeval ![Polynomial.X, 1] (X 1 : MvPolynomial (Fin 2) ℚ) : ℚ[X]) = 1 := by simp
  have h₀ : (X 0 ^ 2 + C 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).binaryResultant (X 0) 2 1 = 2 := by
    rw [binaryResultant_comm, binaryResultant_def, e₀, eF,
      Polynomial.resultant_X_pow_left _ _ _ (by compute_degree!)]
    simp
  have h₁ : (X 0 ^ 2 + C 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).binaryResultant (X 1) 2 1 = 1 := by
    rw [binaryResultant_def, eF, e₁, Polynomial.resultant_one_right]
    simp [Polynomial.coeff_X_pow]
  rw [binaryResultant_mul_right (isHomogeneous_X ℚ 0) (isHomogeneous_X ℚ 1), h₀, h₁, mul_one]

/-- The lift `(X₀² + 2 X₁², X₀ X₁)` over `ℚ` of `z ↦ (z² + 2) / z`, of degree `2` and
resultant `2`. -/
noncomputable def sqAddTwoDiv : TauCeti.HomogeneousLift ℚ 2 where
  forms := ![X 0 ^ 2 + C 2 * X 1 ^ 2, X 0 * X 1]
  isHomogeneous_forms i := by
    fin_cases i
    · exact isHomogeneous_X_sq_add_two
    · exact (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)
  forms_ne_zero h := by simpa using congrFun h 1
  binaryResultant_forms_ne_zero := by simp [binaryResultant_X_sq_add_two_X_mul_X]

/-- The lift `(X₀² + 2 X₁², X₀ X₁)` sends `(1, 1)` to `(3, 1)`. -/
theorem eval_sqAddTwoDiv_one_one : sqAddTwoDiv.eval ![1, 1] = ![3, 1] := by
  ext i
  fin_cases i <;> norm_num [sqAddTwoDiv]

end TauCeti.Examples.HomogeneousLift
