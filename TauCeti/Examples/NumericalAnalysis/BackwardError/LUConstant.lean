/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.LU.Solve
import TauCeti.Analysis.Matrix.BackwardError

/-!
# The constant in the backward error of solving by LU factorization

A linear system `A z = b` is solved by computed LU factors `L`, `U` of `A` and two substitutions,
`L y = b` and `U x = y`. If every diagonal entry of `U` is nonzero and `n u < 1`, then
the computed `x` satisfies `(A + ΔA) x = b` with
`|ΔA| ≤ (3 γₙ + γₙ²) |L| |U|` (`TauCeti.IsRoundedLU.exists_solve_backwardError`). Higham's
Theorem 9.4 states the constant `2 γₙ`. This file shows that `2 γₙ` is too small under the standard
model of floating-point arithmetic, with the additions of the inner sums in any order.

The example has `n = 4`, unit roundoff `10⁻⁵`, and
`A = (I + e₃ e₀ᵀ) (I + e₀ e₃ᵀ - (1 - 10⁻³) e₃ e₃ᵀ)`, `b = 1.7 · A e₃`, so that the exact solution is
`z = 1.7 · e₃`. The additions and multiplications are rounded by one function
`TauCeti.LUConstantExample.rounding`, which changes ten arguments, each by a relative error at most
`10⁻⁵`, and fixes all other reals. The three divisions with a nonzero numerator that are not
exact, `a₃₀ / u₀₀`, the one by `u₃₃` that gives `x₃` and the one by `u₀₀` that gives `x₀`, are
rounded separately, as the predicates allow. In the sums for `u₃₃`, `y₃` and `x₀` the two products
that vanish are added to the first product before the right-hand side is, and each of these
additions rounds the partial sum once more. In the last row the residual is
`|b - A x|₃ ≈ 8.795 · 10⁻⁵ · (|L| |U| |x|)₃`, while `2 γ₄ ≈ 8.0003 · 10⁻⁵`.

The rounding function satisfies the standard model at every real number. It is not odd or monotone,
so the example does not concern rounding to nearest in a floating-point format.

## Main definitions

* `TauCeti.LUConstantExample.rounding`: the rounding function.
* `TauCeti.LUConstantExample.matA`, `vecB`: the linear system.
* `TauCeti.LUConstantExample.matL`, `matU`, `vecY`, `vecX`: the computed factors and vectors.

## Main results

* `TauCeti.LUConstantExample.hasRelativeError_rounding`: the standard model holds everywhere.
* `TauCeti.LUConstantExample.isRoundedLU`,
  `TauCeti.LUConstantExample.isRoundedUnitForwardSubstitution`,
  `TauCeti.LUConstantExample.isRoundedBackSubstitution`: the factors and vectors are computed
  values.
* `TauCeti.LUConstantExample.matA_eq_mul`, `matA_mulVec_single`: the exact factors of `A` and the
  exact solution of `A z = b`.
* `TauCeti.LUConstantExample.lt_abs_residual`: the last row of the residual exceeds
  `2 γ₄ |L| |U| |x|`.
* `TauCeti.not_forall_exists_solve_backwardError_two_mul`: the bound with the constant `2 γₙ` is
  false.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Theorem 9.4, (9.7), p. 175.
-/

public section

noncomputable section

namespace TauCeti

open Matrix FreeAddMagma

namespace LUConstantExample

/-! ### The rounding function -/

/-- The rounding function of the example. It changes ten real numbers, each by a relative error at
most `10⁻⁵`, and fixes every other real number. -/
def rounding (t : ℝ) : ℝ :=
  if t = 1.00001 then 1
  else if t = -1 then -0.99999
  else if t = -0.99999 then -0.9999801
  else if t = 1.700017 then 1.700034
  else if t = -1.700034 then -1.700051
  else if t = -1.700051 then -1.700068
  else if t = 1.6001409 then 1.6001569
  else if t = -1.6001569 then -1.6001729
  else if t = -1.6001729 then -1.6001889
  else if t = 0.0998111 then 0.0998102
  else t

/-- The values of the rounding function. -/
theorem rounding_def (t : ℝ) :
    rounding t =
      if t = 1.00001 then 1
      else if t = -1 then -0.99999
      else if t = -0.99999 then -0.9999801
      else if t = 1.700017 then 1.700034
      else if t = -1.700034 then -1.700051
      else if t = -1.700051 then -1.700068
      else if t = 1.6001409 then 1.6001569
      else if t = -1.6001569 then -1.6001729
      else if t = -1.6001729 then -1.6001889
      else if t = 0.0998111 then 0.0998102
      else t := (rfl)

/-- The unit roundoff `10⁻⁵` of the example. -/
def unitRoundoff : ℝ := 1 / 10 ^ 5

/-- The unit roundoff is `10⁻⁵`. -/
theorem unitRoundoff_def : unitRoundoff = 1 / 10 ^ 5 := (rfl)

/-- The unit roundoff is positive. -/
theorem unitRoundoff_pos : 0 < unitRoundoff := by norm_num [unitRoundoff_def]

/-- The rounding function satisfies the standard model with unit roundoff `10⁻⁵` at every real
number. -/
theorem hasRelativeError_rounding (t : ℝ) : HasRelativeError unitRoundoff t (rounding t) := by
  rw [rounding_def]
  split_ifs
  all_goals first
    | exact hasRelativeError_self unitRoundoff_pos.le
    | subst t
      exact (hasRelativeError_iff_abs_sub_le (by norm_num)).2
        (by norm_num [unitRoundoff_def, abs_le, abs_of_pos, abs_of_neg])

/-- The rounding function fixes `0`. -/
@[simp]
theorem rounding_zero : rounding 0 = 0 := by norm_num [rounding_def]

/-- The rounding function fixes `1`. -/
@[simp]
theorem rounding_one : rounding 1 = 1 := by norm_num [rounding_def]

/-- Every summation tree has a stable evaluation. -/
private theorem hasStableEvaluation_rounding {ι : Type*} (x : ι → ℝ) (t : FreeAddMagma ι) :
    t.HasStableEvaluation rounding x unitRoundoff := by
  induction t using FreeAddMagma.recOnAdd with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    exact hasStableEvaluation_add_iff.2 ⟨iha, ihb, by simpa using hasRelativeError_rounding _⟩

/-- If all products vanish and `c` is not changed by rounding, then `c` is a computed residual. -/
private theorem isComputedResidual_of_mul_eq_zero {k : ℕ} {c : ℝ} {a b : Fin k → ℝ}
    (hc : rounding c = c) (hab : ∀ p, a p * b p = 0) :
    IsComputedResidual rounding unitRoundoff c a b c := by
  refine isComputedResidual_iff.2 ⟨leftComb k, by simp, fun _ ↦ hasRelativeError_rounding _,
    hasStableEvaluation_rounding _ _, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (a := a ∘ Fin.castSucc) (b := b ∘ Fin.castSucc) fun p ↦ hab _
    have hterms : residualTerms rounding c a b ∘ Fin.castSucc =
        residualTerms rounding c (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
      ext p
      refine Fin.cases (by simp) (fun p ↦ ?_) p
      simp
    simp [hterms, ← h, ← Fin.succ_last, hab, hc]

/-- A computed residual with three products of which only the first is not `0`: the zero products
are added to the first product, and `c` is added last. -/
private theorem isComputedResidual_three {c y : ℝ} {a b : Fin 3 → ℝ} (h₁ : a 1 * b 1 = 0)
    (h₂ : a 2 * b 2 = 0)
    (hy : y = rounding (rounding (rounding (-rounding (a 0 * b 0))) + c)) :
    IsComputedResidual rounding unitRoundoff c a b y := by
  refine isComputedResidual_iff.2 ⟨of 1 + of 2 + of 3 + of 0, by
      simp only [leaves_add, leaves_of]
      decide,
    fun _ ↦ hasRelativeError_rounding _, hasStableEvaluation_rounding _ _, ?_⟩
  have h (i : Fin 3) (hi : a i * b i = 0) : residualTerms rounding c a b i.succ = 0 := by
    simp [hi]
  have h0 := residualTerms_succ rounding c a b 0
  have h1' := h 1 h₁
  have h2' := h 2 h₂
  have h3 : (2 : Fin 3).succ = 3 := by decide
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3] at h0 h1' h2'
  simp [h0, h1', h2', hy]

/-! ### The data and the computed quantities -/

/-- The matrix `A = (I + e₃ e₀ᵀ) (I + e₀ e₃ᵀ - (1 - 10⁻³) e₃ e₃ᵀ)`. -/
def matA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 1.001]

/-- The entries of `A`. -/
theorem matA_def : matA = !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 1.001] := (rfl)

/-- The right-hand side `b = 1.7 · A e₃`. -/
def vecB : Fin 4 → ℝ := ![1.7, 0, 0, 1.7017]

/-- The entries of `b`. -/
theorem vecB_def : vecB = ![1.7, 0, 0, 1.7017] := (rfl)

/-- The computed lower triangular factor. -/
def matL : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 1.00001, 0, 0, 1]

/-- The entries of `L`. -/
theorem matL_def : matL = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 1.00001, 0, 0, 1] := (rfl)

/-- The computed upper triangular factor. -/
def matU : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0.0010199]

/-- The entries of `U`. -/
theorem matU_def : matU = !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0.0010199] := (rfl)

/-- The computed solution of `L y = b`. -/
def vecY : Fin 4 → ℝ := ![1.7, 0, 0, 0.001632]

/-- The entries of `y`. -/
theorem vecY_def : vecY = ![1.7, 0, 0, 0.001632] := (rfl)

/-- The computed solution of `U x = y`. -/
def vecX : Fin 4 → ℝ := ![0.0998093, 0, 0, 1.6001409]

/-- The entries of `x`. -/
theorem vecX_def : vecX = ![0.0998093, 0, 0, 1.6001409] := (rfl)

/-- `A` is the product of the exact factors `I + e₃ e₀ᵀ` and `I + e₀ e₃ᵀ - (1 - 10⁻³) e₃ e₃ᵀ`. -/
theorem matA_eq_mul :
    matA = (1 + single 3 0 1) * (1 + single 0 3 1 - single 3 3 (1 - 1 / 10 ^ 3)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matA_def, Matrix.mul_apply, Fin.sum_univ_four, single_apply, one_apply]

/-- The vector `z = 1.7 · e₃` solves `A z = b` exactly. -/
theorem matA_mulVec_single : matA *ᵥ Pi.single 3 1.7 = vecB := by
  ext i
  fin_cases i <;> norm_num [matA_def, vecB_def]

/-- Away from the last diagonal entry, the products in the formulas for the factors vanish. -/
private theorem matL_mul_matU_eq_zero {i j p : Fin 4} (hpi : p < i) (hpj : p < j)
    (h : ¬(i = 3 ∧ j = 3)) : matL i p * matU p j = 0 := by
  fin_cases i <;> fin_cases p <;> fin_cases j <;> simp_all [matL_def, matU_def]

/-- `L` and `U` are computed LU factors of `A`. -/
theorem isRoundedLU : IsRoundedLU rounding unitRoundoff le_rfl matA matL matU := by
  refine isRoundedLU_iff.2 ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [matL_def]
  · obtain rfl : i = j := Fin.ext hij
    fin_cases i <;> simp [matL_def]
  · fin_cases i <;> fin_cases j <;> simp_all [matU_def]
  · by_cases h : i = 3 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := h
      exact isComputedResidual_three (by simp [matL_def]) (by simp [matL_def])
        (by norm_num [matA_def, matL_def, matU_def, rounding_def])
    · have hA : matU i j = matA i j ∧ rounding (matA i j) = matA i j := by
        fin_cases i <;> fin_cases j <;> simp_all [matA_def, matU_def]
      rw [hA.1]
      exact isComputedResidual_of_mul_eq_zero hA.2 fun p ↦
        matL_mul_matU_eq_zero (Fin.lt_def.2 p.isLt) (Fin.lt_def.2 (p.isLt.trans_le hij)) h
  · refine isComputedResidualQuotient_iff.2 ⟨matA i j, isComputedResidual_of_mul_eq_zero ?_
      fun p ↦ matL_mul_matU_eq_zero (Fin.lt_def.2 (p.isLt.trans hij)) (Fin.lt_def.2 p.isLt) ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [matA_def]
    · rintro ⟨rfl, rfl⟩
      exact lt_irrefl _ hij
    · -- Only the quotient `a₃₀ / u₀₀ = 1` is not `0`; its computed value is `1.00001`.
      fin_cases i <;> fin_cases j <;>
        simp_all [matA_def, matL_def, matU_def, hasRelativeError_one_left_iff] <;>
        norm_num [unitRoundoff_def, abs_of_pos]

/-- `y` is computed from `L y = b` by forward substitution. -/
theorem isRoundedUnitForwardSubstitution :
    IsRoundedUnitForwardSubstitution rounding unitRoundoff matL vecB vecY := by
  refine isRoundedUnitForwardSubstitution_iff.2 fun i ↦ ?_
  by_cases h : i = 3
  · subst h
    exact isComputedResidual_three (by simp [matL_def]) (by simp [matL_def])
      (by norm_num [vecB_def, matL_def, vecY_def, rounding_def])
  · have hb : vecY i = vecB i ∧ rounding (vecB i) = vecB i := by
      fin_cases i <;> simp_all [vecB_def, vecY_def]
      norm_num [rounding_def]
    rw [hb.1]
    refine isComputedResidual_of_mul_eq_zero hb.2 fun p ↦ ?_
    fin_cases i <;> fin_cases p <;> simp_all [matL_def]

/-- `x` is computed from `U x = y` by back substitution. -/
theorem isRoundedBackSubstitution :
    IsRoundedBackSubstitution rounding unitRoundoff matU vecY vecX := by
  refine isRoundedBackSubstitution_iff.2 (isRoundedForwardSubstitution_iff.2 fun i ↦
    isComputedResidualQuotient_iff.2 ?_)
  by_cases h : i = 3
  · subst h
    refine ⟨0.0998102, isComputedResidual_three (by simp [matU_def]) (by simp [matU_def])
      (by norm_num [vecY_def, matU_def, vecX_def, rounding_def]), ?_⟩
    exact (hasRelativeError_iff_abs_sub_le (by norm_num [matU_def])).2
      (by norm_num [matU_def, vecX_def, unitRoundoff_def, abs_of_pos, abs_of_neg])
  · refine ⟨vecY i.rev, isComputedResidual_of_mul_eq_zero ?_ fun p ↦ ?_, ?_⟩
    · fin_cases i <;> simp_all [vecY_def]
      norm_num [rounding_def]
    · fin_cases i <;> fin_cases p <;> simp_all [matU_def]
    · fin_cases i
      · exact (hasRelativeError_iff_abs_sub_le (by norm_num [vecY_def, matU_def])).2
          (by norm_num [vecY_def, matU_def, vecX_def, unitRoundoff_def, abs_of_pos, abs_of_neg])
      all_goals simp_all [vecY_def, vecX_def, matU_def, hasRelativeError_self unitRoundoff_pos.le]

/-- The last row of the residual `b - A x` exceeds the last row of `2 γ₄ |L| |U| |x|`. -/
theorem lt_abs_residual :
    2 * roundingGamma unitRoundoff 4 * ((matL.map abs * matU.map abs) *ᵥ |vecX|) 3 <
      |(vecB - matA *ᵥ vecX) 3| := by
  norm_num [roundingGamma_def, unitRoundoff_def, mulVec, dotProduct, Matrix.mul_apply,
    Fin.sum_univ_four, matA_def, matL_def, matU_def, vecB_def, vecX_def, abs_of_pos]

end LUConstantExample

open LUConstantExample in
/-- **The constant `2 γₙ` is too small.** It is not true that a system `A x = b` solved by computed
LU factors with nonzero pivots and two computed substitutions, `n u < 1`, always satisfies
`(A + ΔA) x = b` for some `ΔA` with `|ΔA| ≤ 2 γₙ |L| |U|` entrywise. This already fails for
`n = 4` and `u = 10⁻⁵`. -/
theorem not_forall_exists_solve_backwardError_two_mul :
    ¬ ∀ (rnd : ℝ → ℝ) (u : ℝ) (n : ℕ) (A L U : Matrix (Fin n) (Fin n) ℝ) (b y x : Fin n → ℝ),
      IsRoundedLU rnd u le_rfl A L U → IsRoundedUnitForwardSubstitution rnd u L b y →
      IsRoundedBackSubstitution rnd u U y x → (∀ j, U j j ≠ 0) → (n : ℝ) * u < 1 →
      ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, (A + ΔA) *ᵥ x = b ∧
        ∀ i j, |ΔA i j| ≤ 2 * roundingGamma u n * (L.map abs * U.map abs) i j := by
  intro h
  obtain ⟨ΔA, hΔA, hle⟩ := h rounding unitRoundoff 4 matA matL matU vecB vecY vecX isRoundedLU
    isRoundedUnitForwardSubstitution isRoundedBackSubstitution
    (fun j ↦ by fin_cases j <;> norm_num [matU_def]) (by norm_num [unitRoundoff_def])
  refine lt_abs_residual.not_ge ?_
  simpa [mulVec, dotProduct] using norm_sub_mulVec_apply_le (b := vecB) (Δb := 0) (f := 0) (hle 3)
    (by simp) (by simpa using congrFun hΔA 3)

end TauCeti
