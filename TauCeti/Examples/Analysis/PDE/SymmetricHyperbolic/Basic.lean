/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.Star.Real

/-!
# Checks for symmetric hyperbolicity

For the system with time coefficient the identity and all other coefficients zero, the
lower bound can be taken to be one. When there is an unknown, a zero time coefficient
cannot have a positive lower bound. The system with the identity time coefficient admits
every sufficiently smooth time-independent profile as a classical solution. Scalar
transport with unit spatial coefficient admits speed one.

Further checks:

* The one-dimensional wave equation as the system with `A⁰ = 1` and `A¹ = [[0, -1], [-1, 0]]`:
  it is symmetric hyperbolic with constant `1` and has speed `1`.
* The Jordan block `A¹ = [[0, 1], [0, 0]]` has no symmetrizer: if `A⁰ A¹` is symmetric, then
  `A⁰` is not positive definite.
* With `A⁰ = 1`, `Aʲ = B = 0` and `N ≥ 1` the lower bound `λ` is admissible exactly when
  `0 < λ ≤ 1`.
* Junk values: `matDt` of `|t| • 1` at `t = 0` is `0`.
* For `T < 0` the slab `Icc 0 T ×ˢ univ` is empty and every function is a classical solution.
-/

open Matrix Set TauCeti.SymmetricHyperbolic
open scoped ContDiff

example (n N : ℕ) :
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N).IsSymmetricHyperbolic 1 := by
  refine (LinearSystem.isSymmetricHyperbolic_iff _ _).mpr
    ⟨zero_lt_one, fun _ _ ↦ ⟨isSymm_one, fun _ ↦ isSymm_zero, ?_⟩⟩
  intro ξ
  simp

example (n N : ℕ) (i : Fin N) (c : ℝ) :
    ¬ (⟨fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N).IsSymmetricHyperbolic c := by
  intro hS
  obtain ⟨hc, h⟩ := (LinearSystem.isSymmetricHyperbolic_iff _ _).mp hS
  have hle := (h 0 0).2.2 (Pi.single i (1 : ℝ))
  exact hc.not_ge (by simpa using hle)

example {n N : ℕ} (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    (hg : ContDiff ℝ 1 g) :
    LinearSystem.IsClassicalSolution (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N)
      (fun _ _ ↦ 0) T (fun _ x ↦ g x) := by
  apply (LinearSystem.isClassicalSolution_iff _ _ _ _).mpr
  refine ⟨(hg.comp contDiff_snd).contDiffOn, ?_⟩
  intro t _ x
  simp [LinearSystem.apply_def]

example {n N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (j : Fin n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin N) :
    matDt (fun _ _ ↦ M) t x a b = 0 ∧ matDx (fun _ _ ↦ M) j t x a b = 0 := by
  simp

example :
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ ↦ 0⟩ : LinearSystem 1 1).IsPropagationSpeed 1 := by
  apply (LinearSystem.isPropagationSpeed_iff _ 1).mpr
  refine ⟨zero_le_one, ?_⟩
  intro t x direction hd v
  have hcoord : |direction 0| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le direction (0 : Fin 1)).trans hd
  have hv : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_self_star_nonneg v
  dsimp only
  simp only [Fin.sum_univ_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, abs_mul, abs_of_nonneg hv, one_mul]
  exact mul_le_of_le_one_left hv hcoord

example {S : LinearSystem 1 1} {F u v : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ}
    {T T' : ℝ} (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution F T v)
    (hT : T' ≤ T) : S.IsClassicalSolution 0 T' (fun t x ↦ u t x - v t x) :=
  (hu.sub_of_same_source hv).mono hT

/-- The wave equation in one space dimension as a first-order system for `(w_t, w_x)`. -/
example : (⟨fun _ _ ↦ 1, fun _ _ _ ↦ !![0, -1; -1, 0], fun _ _ ↦ 0⟩ :
    LinearSystem 1 2).IsSymmetricHyperbolic 1 ∧
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ !![0, -1; -1, 0], fun _ _ ↦ 0⟩ :
      LinearSystem 1 2).IsPropagationSpeed 1 := by
  have hS : (⟨fun _ _ ↦ 1, fun _ _ _ ↦ !![0, -1; -1, 0], fun _ _ ↦ 0⟩ :
      LinearSystem 1 2).IsSymmetricHyperbolic 1 :=
    (LinearSystem.isSymmetricHyperbolic_iff _ _).mpr
      ⟨one_pos, fun _ _ ↦ ⟨isSymm_one,
        fun _ ↦ IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun ξ ↦ by simp⟩⟩
  have hA : ∀ ξ : Fin 2 → ℝ, |ξ ⬝ᵥ (!![(0 : ℝ), -1; -1, 0] *ᵥ ξ)| ≤ 1 * (ξ ⬝ᵥ ξ) := by
    intro ξ
    have hq : ξ ⬝ᵥ (!![(0 : ℝ), -1; -1, 0] *ᵥ ξ) = -2 * (ξ 0 * ξ 1) := by
      simp [dotProduct, Fin.sum_univ_two, mulVec]
      ring
    have hξ : ξ ⬝ᵥ ξ = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]
      ring
    rw [hq, hξ, one_mul, abs_le]
    constructor <;> nlinarith [sq_nonneg (ξ 0 - ξ 1), sq_nonneg (ξ 0 + ξ 1)]
  exact ⟨hS, by simpa using hS.isPropagationSpeed_of_bound zero_le_one fun _ _ _ ↦ hA⟩

/-- The Jordan block has no symmetrizer. -/
example (A0 : Matrix (Fin 2) (Fin 2) ℝ) (hsym : (A0 * !![0, 1; 0, 0]).IsSymm) :
    ¬ A0.PosDef := by
  intro hA
  have h00 : A0 0 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using (hsym.apply 0 1).symm
  exact (hA.diag_pos (i := 0)).ne' h00

/-- With `A⁰ = 1`, `Aʲ = B = 0` and at least one unknown, the admissible lower bounds are exactly
`0 < λ ≤ 1`. -/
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
  simp only [matDt_apply, Matrix.smul_apply, smul_eq_mul]
  rw [deriv_mul_const_field, deriv_abs_zero, zero_mul, Matrix.zero_apply]

/-- For `T < 0` every function is a classical solution. -/
example {n N : ℕ} (S : LinearSystem n N) (F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    {T : ℝ} (hT : T < 0) : S.IsClassicalSolution F T u := by
  refine (LinearSystem.isClassicalSolution_iff _ _ _ _).mpr ⟨?_, fun t ht ↦ ?_⟩
  · rw [Icc_eq_empty (not_le.mpr hT), empty_prod]
    exact contDiffOn_empty
  · exact absurd (ht.1.trans ht.2) (not_lt.mpr hT.le)
