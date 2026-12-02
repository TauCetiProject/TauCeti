/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.Star.Real

/-!
# Further checks for linear symmetric hyperbolic systems

* The one-dimensional wave equation as the system with `A⁰ = 1` and `A¹ = [[0, -1], [-1, 0]]`:
  it is symmetric hyperbolic with constant `1` and has speed `1`.
* The Jordan block `A¹ = [[0, 1], [0, 0]]` has no symmetrizer: if `A⁰` and `A⁰ A¹` are symmetric,
  then `A⁰` is not positive definite.
* With `A⁰ = 1` and `N ≥ 1` the lower bound `λ` is admissible exactly when `0 < λ ≤ 1`.
* Junk values: `matDt` of `|t| • 1` at `t = 0` is `0`.
* For `T < 0` the slab `Icc 0 T ×ˢ univ` is empty and every function is a classical solution.
-/

open Matrix Set TauCeti.SymmetricHyperbolic

/-- The wave equation in one space dimension as a first-order system for `(w_t, w_x)`. -/
example : (⟨fun _ _ ↦ 1, fun _ _ _ ↦ !![0, -1; -1, 0], fun _ _ ↦ 0⟩ :
    LinearSystem 1 2).IsSymmetricHyperbolic 1 ∧
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ !![0, -1; -1, 0], fun _ _ ↦ 0⟩ :
      LinearSystem 1 2).IsPropagationSpeed 1 := by
  refine ⟨(LinearSystem.isSymmetricHyperbolic_iff _ _).mpr
    ⟨one_pos, fun _ _ ↦ ⟨isSymm_one, fun _ ↦ ?_, fun ξ ↦ by simp⟩⟩,
    (LinearSystem.isPropagationSpeed_iff _ _).mpr ⟨zero_le_one, ?_⟩⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> rfl
  · intro t x d hd ξ
    have hcoord : |d 0| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le d (0 : Fin 1)).trans hd
    have hq : ξ ⬝ᵥ ((d 0 • !![(0 : ℝ), -1; -1, 0]) *ᵥ ξ) = d 0 * (-2 * (ξ 0 * ξ 1)) := by
      simp [dotProduct, Fin.sum_univ_two, mulVec]
      ring
    have hξ : ξ ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ξ) = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]
      ring
    simp only [Fin.sum_univ_one, hq, hξ, one_mul]
    rw [abs_mul]
    have h2 : |-2 * (ξ 0 * ξ 1)| ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (ξ 0 - ξ 1), sq_nonneg (ξ 0 + ξ 1)]
    exact (mul_le_mul hcoord h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The Jordan block has no symmetrizer. -/
example (A0 : Matrix (Fin 2) (Fin 2) ℝ) (hsym : (A0 * !![0, 1; 0, 0]).IsSymm) :
    ¬ A0.PosDef := by
  intro hA
  have h01 := hsym.apply 0 1
  have h00 : A0 0 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01.symm
  have hpos := hA.dotProduct_mulVec_pos (x := Pi.single 0 1) (by simp)
  simp [h00] at hpos

/-- With `A⁰ = 1` and at least one unknown, the admissible lower bounds are `0 < λ ≤ 1`. -/
example (n N : ℕ) (hN : 0 < N) (c : ℝ) :
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N).IsSymmetricHyperbolic c ↔
      0 < c ∧ c ≤ 1 := by
  rw [LinearSystem.isSymmetricHyperbolic_iff]
  constructor
  · rintro ⟨hc, h⟩
    have := (h 0 0).2.2 (Pi.single ⟨0, hN⟩ 1)
    exact ⟨hc, by simpa using this⟩
  · rintro ⟨hc, hc1⟩
    refine ⟨hc, fun _ _ ↦ ⟨isSymm_one, fun _ ↦ isSymm_zero, fun ξ ↦ ?_⟩⟩
    have hξ : 0 ≤ ξ ⬝ᵥ ξ := by simpa only [star_trivial] using dotProduct_self_star_nonneg ξ
    simpa using mul_le_of_le_one_left hξ hc1

/-- `matDt` takes Mathlib's junk value `0` where the coefficient is not differentiable. -/
example (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    matDt (fun t _ ↦ |t| • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 x = 0 := by
  ext a b
  rw [matDt_apply]
  change deriv (fun s ↦ |s| * (1 : Matrix (Fin N) (Fin N) ℝ) a b) 0 = 0
  rw [deriv_mul_const_field, deriv_abs_zero, zero_mul]

/-- For `T < 0` every function is a classical solution. -/
example {n N : ℕ} (S : LinearSystem n N) (F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    {T : ℝ} (hT : T < 0) : S.IsClassicalSolution F T u := by
  refine (LinearSystem.isClassicalSolution_iff _ _ _ _).mpr ⟨?_, fun t ht ↦ ?_⟩
  · rw [Icc_eq_empty (not_le.mpr hT), empty_prod]
    exact contDiffOn_empty
  · exact absurd (ht.1.trans ht.2) (not_lt.mpr hT.le)
