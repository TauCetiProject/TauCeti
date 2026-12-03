/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Normalize
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Checks for the normalization of the time coefficient

* Constant `A⁰ = λ • 1` with `0 < λ`: `P = λ^{-1/2} • 1`, so `Aʲ' = Aʲ/λ` and `B' = B/λ`.
* `n = 1`, `A⁰ = diag(1, 4)`, `A¹ = 1`, `B = 0`: `P = diag(1, 1/2)`, `A¹' = diag(1, 1/4)` and
  `B' = 0`, so the components of the normalized system travel at speeds `1` and `1/4`; the least
  speed of both systems is `1`.
* `n = N = 1`, `A⁰ = e^{2t}`, `A¹ = 0`, `B = 0`: `P = e^{-t}` and `B' = P A⁰ ∂ₜP = -1`, while the
  wrong model `B' = P B P` would give `0`.
-/

public section

open Matrix
open scoped MatrixOrder

namespace TauCeti.SymmetricHyperbolic.Examples

variable {n N : ℕ}

/-- The system with constant time coefficient `c • 1`. -/
def scalarTimeSystem (c : ℝ) (A : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ) : LinearSystem n N :=
  ⟨fun _ _ ↦ c • 1, A, B⟩

example {c : ℝ} (hc : 0 < c)
    (A : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ) (j : Fin n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (scalarTimeSystem c A B).normalize.A j t x = c⁻¹ • A j t x ∧
      (scalarTimeSystem c A B).normalize.B t x = c⁻¹ • B t x := by
  have hP : (scalarTimeSystem c A B).invSqrtA0 = fun _ _ ↦ (√c)⁻¹ • 1 := by
    funext s y
    rw [LinearSystem.invSqrtA0_def, scalarTimeSystem, inv_sqrt_smul_one]
  have hc' : (√c)⁻¹ * (√c)⁻¹ = c⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hc.le]
  refine ⟨?_, ?_⟩
  · rw [LinearSystem.normalize_A, hP]
    simp [scalarTimeSystem, smul_smul, hc']
  · rw [LinearSystem.normalize_B, hP]
    simp [scalarTimeSystem, smul_smul, hc']

/-- The one-dimensional system with time coefficient `diag(1, 4)`, spatial coefficient `1` and
no zeroth-order coefficient. -/
noncomputable def diagTimeSystem : LinearSystem 1 2 :=
  ⟨fun _ _ ↦ diagonal ![1, 4], fun _ _ _ ↦ 1, fun _ _ ↦ 0⟩

example (j : Fin 1) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    diagTimeSystem.invSqrtA0 t x = diagonal ![1, 1 / 2] ∧
      diagTimeSystem.normalize.A j t x = diagonal ![1, 1 / 4] ∧
      diagTimeSystem.normalize.B t x = 0 := by
  have hP : diagTimeSystem.invSqrtA0 = fun _ _ ↦ diagonal ![1, 1 / 2] := by
    funext s y
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hs : CFC.sqrt (diagonal ![(1 : ℝ), 4]) = diagonal ![1, 2] := by
      rw [sqrt_diagonal (by intro i; fin_cases i <;> norm_num)]
      congr 1
      ext i
      fin_cases i <;> simp [h4]
    rw [LinearSystem.invSqrtA0_def, diagTimeSystem, hs]
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> norm_num
  refine ⟨by rw [hP], ?_, ?_⟩
  · rw [LinearSystem.normalize_A, hP]
    simp only [diagTimeSystem, Matrix.mul_one, diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> norm_num
  · rw [LinearSystem.normalize_B, hP]
    simp [diagTimeSystem]

/-- The least speed of the system with time coefficient `diag(1, 4)` is `1`. -/
theorem isPropagationSpeed_diagTimeSystem_iff (c : ℝ) :
    diagTimeSystem.IsPropagationSpeed c ↔ 1 ≤ c := by
  simp only [LinearSystem.isPropagationSpeed_iff, diagTimeSystem, Fin.sum_univ_one]
  constructor
  · rintro ⟨-, h⟩
    have h1 := h 0 0 (EuclideanSpace.single 0 1) (by simp) ![1, 0]
    simpa [dotProduct, Fin.sum_univ_two, mulVec, diagonal] using h1
  · intro hc
    refine ⟨zero_le_one.trans hc, fun _ _ direction hdir ξ ↦ ?_⟩
    have hd : |direction 0| ≤ 1 := by
      simpa using (PiLp.norm_apply_le direction 0).trans hdir
    simp only [dotProduct, mulVec, Fin.isValue, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      one_apply_eq, mul_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, mul_zero,
      zero_mul, add_zero, one_ne_zero, zero_add, diagonal_apply, ite_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, cons_val_zero, one_mul, cons_val_one, cons_val_fin_one]
    have hs : 0 ≤ ξ 0 * ξ 0 + ξ 1 * ξ 1 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hq : 0 ≤ ξ 0 * ξ 0 + ξ 1 * (4 * ξ 1) := by nlinarith [mul_self_nonneg (ξ 1)]
    calc |ξ 0 * (direction 0 * ξ 0) + ξ 1 * (direction 0 * ξ 1)|
        = |direction 0| * (ξ 0 * ξ 0 + ξ 1 * ξ 1) := by
          rw [← abs_of_nonneg hs, ← abs_mul]
          ring_nf
      _ ≤ 1 * (ξ 0 * ξ 0 + ξ 1 * (4 * ξ 1)) := by
          nlinarith [mul_le_mul_of_nonneg_right hd hs, mul_self_nonneg (ξ 1)]
      _ ≤ c * (ξ 0 * ξ 0 + ξ 1 * (4 * ξ 1)) := mul_le_mul_of_nonneg_right hc hq

/-- The least speed of the normalization of the system with time coefficient `diag(1, 4)` is also
`1`. -/
example (c : ℝ) : diagTimeSystem.normalize.IsPropagationSpeed c ↔ 1 ≤ c := by
  rw [diagTimeSystem.isPropagationSpeed_normalize_iff ?_, isPropagationSpeed_diagTimeSystem_iff]
  intro _ _
  exact posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num

/-- The one-dimensional system with time coefficient `e^{2t}` and no other coefficients. -/
noncomputable def expTimeSystem : LinearSystem 1 1 :=
  ⟨fun t _ ↦ Real.exp (2 * t) • 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩

example (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : expTimeSystem.normalize.B t x = -1 := by
  have hP : expTimeSystem.invSqrtA0 = fun s _ ↦ Real.exp (-s) • 1 := by
    funext s y
    rw [LinearSystem.invSqrtA0_def, expTimeSystem, inv_sqrt_smul_one,
      ← Real.exp_half, mul_div_cancel_left₀ s two_ne_zero, Real.exp_neg]
  have hdt : matDt (fun s (_ : EuclideanSpace ℝ (Fin 1)) ↦
      Real.exp (-s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t x = -Real.exp (-t) • 1 := by
    ext a b
    have hd : deriv (fun s ↦ Real.exp (-s)) t = -Real.exp (-t) := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).deriv
    simp only [matDt_apply, Matrix.smul_apply, smul_eq_mul]
    rw [deriv_mul_const_field, hd]
  have he : Real.exp (-t) * Real.exp (2 * t) * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    ring_nf
  rw [LinearSystem.normalize_B, hP]
  simp [expTimeSystem, hdt, smul_smul, he]

end TauCeti.SymmetricHyperbolic.Examples
