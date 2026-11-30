/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Ring

/-!
# Checks for symmetric hyperbolicity

For the system with time coefficient the identity and all other coefficients zero, the
lower bound can be taken to be one. When there is an unknown, a zero time coefficient
cannot have a positive lower bound. The system with the identity time coefficient admits
every sufficiently smooth time-independent profile as a classical solution. Scalar
transport with unit spatial coefficient admits speed one.
-/

open Matrix TauCeti.SymmetricHyperbolic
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
  have hcoord : |direction 0| ≤ ‖direction‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le direction (0 : Fin 1)
  have hquad : v ⬝ᵥ (v : Fin 1 → ℝ) = v 0 * v 0 := Fin.sum_univ_one _
  have hsymbol : v ⬝ᵥ ((∑ j : Fin 1, direction j •
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v) = direction 0 * (v ⬝ᵥ v) := by
    rw [Fin.sum_univ_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  change |v ⬝ᵥ ((∑ j : Fin 1, direction j •
    (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v)| ≤ 1 * (v ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ v))
  rw [hsymbol, Matrix.one_mulVec, hquad, abs_mul, abs_of_nonneg (mul_self_nonneg (v 0)), one_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcoord.trans hd) (mul_self_nonneg (v 0))

example {S : LinearSystem 1 1} {F u v : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ}
    {T T' : ℝ} (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution F T v)
    (hT : T' ≤ T) : S.IsClassicalSolution 0 T' (fun t x ↦ u t x - v t x) :=
  (hu.sub_of_same_source hv).mono hT
