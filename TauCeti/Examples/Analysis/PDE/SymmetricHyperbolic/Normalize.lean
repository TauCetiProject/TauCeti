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
  `B' = 0`.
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
    rw [LinearSystem.invSqrtA0_def, scalarTimeSystem, inv_sqrt_smul_one hc.le]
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

/-- The one-dimensional system with time coefficient `e^{2t}` and no other coefficients. -/
noncomputable def expTimeSystem : LinearSystem 1 1 :=
  ⟨fun t _ ↦ Real.exp (2 * t) • 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩

example (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : expTimeSystem.normalize.B t x = -1 := by
  have hP : expTimeSystem.invSqrtA0 = fun s _ ↦ Real.exp (-s) • 1 := by
    funext s y
    rw [LinearSystem.invSqrtA0_def, expTimeSystem, inv_sqrt_smul_one (Real.exp_pos _).le,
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
