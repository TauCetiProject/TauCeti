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
* `(X₀², X₁²) ∘ (X₀², X₁²) = (X₀⁴, X₁⁴)` (`TauCeti.Examples.HomogeneousLift.forms_sq_comp_sq`).
* Over `ℚ`, `(X₀², X₁²) ∘ (X₀ + X₁, X₁) ≠ (X₀ + X₁, X₁) ∘ (X₀², X₁²)`
  (`TauCeti.Examples.HomogeneousLift.forms_sq_comp_translate_ne`), while in characteristic `2`
  both composites are `(X₀² + X₁², X₁²)`
  (`TauCeti.Examples.HomogeneousLift.forms_sq_comp_translate_of_charP_two`).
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

@[simp]
theorem forms_sqAddTwoDiv : sqAddTwoDiv.forms = ![X 0 ^ 2 + C 2 * X 1 ^ 2, X 0 * X 1] :=
  (rfl)

/-- The lift `(X₀² + 2 X₁², X₀ X₁)` sends `(1, 1)` to `(3, 1)`. -/
theorem eval_sqAddTwoDiv_one_one : sqAddTwoDiv.eval ![1, 1] = ![3, 1] := by
  ext i
  fin_cases i <;> norm_num [sqAddTwoDiv]

/-! ### Composition -/

/-- `(X₀², X₁²) ∘ (X₀², X₁²) = (X₀⁴, X₁⁴)`: the lift of `z ↦ z⁴`. -/
theorem forms_sq_comp_sq : ((sq K).comp (sq K)).forms = ![X 0 ^ 4, X 1 ^ 4] := by
  ext1 i
  fin_cases i <;> simp [sq, ← pow_mul]

variable (K) in
/-- The lift `(X₀ + X₁, X₁)` of the translation `z ↦ z + 1`, of degree `1` and resultant `1`. -/
noncomputable def translate : TauCeti.HomogeneousLift K 1 where
  forms := ![X 0 + X 1, X 1]
  isHomogeneous_forms i := by
    fin_cases i
    · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)
    · exact isHomogeneous_X K 1
  forms_ne_zero h := X_ne_zero (1 : Fin 2) (congrFun h 1)
  binaryResultant_forms_ne_zero := by
    have h := binaryResultant_C_mul_X_add_C_mul_X (R := K) 1 1 0 1
    simp only [map_one, one_mul, map_zero, zero_mul, zero_add, mul_one, sub_zero] at h
    simp [h]

/-- Composition of lifts is not commutative: over `ℚ`, `(X₀², X₁²) ∘ (X₀ + X₁, X₁)`, a lift of
`z ↦ (z + 1)²`, and `(X₀ + X₁, X₁) ∘ (X₀², X₁²)`, a lift of `z ↦ z² + 1`, have different forms;
at `(1, 1)` their first forms take the values `4` and `2`. -/
theorem forms_sq_comp_translate_ne :
    ((sq ℚ).comp (translate ℚ)).forms ≠ ((translate ℚ).comp (sq ℚ)).forms := by
  intro h
  have h₀ := congrArg (fun P ↦ MvPolynomial.eval ![(1 : ℚ), 1] (P 0)) h
  simp only [← eval_apply, eval_comp] at h₀
  norm_num [sq, translate] at h₀

/-- In characteristic `2` the two composites `(X₀², X₁²) ∘ (X₀ + X₁, X₁)` and
`(X₀ + X₁, X₁) ∘ (X₀², X₁²)` are equal, both being `(X₀² + X₁², X₁²)`. -/
theorem forms_sq_comp_translate_of_charP_two [CharP K 2] :
    ((sq K).comp (translate K)).forms = ((translate K).comp (sq K)).forms := by
  ext1 i
  fin_cases i <;> simp [sq, translate, add_pow_char]

end TauCeti.Examples.HomogeneousLift
