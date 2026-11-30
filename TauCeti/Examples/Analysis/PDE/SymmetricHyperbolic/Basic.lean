/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Checks for symmetric hyperbolicity

For the system with time coefficient the identity and all other coefficients zero, the
lower bound can be taken to be one. When there is an unknown, a zero time coefficient
cannot have a positive lower bound. The system with the identity time coefficient admits
every sufficiently smooth time-independent profile as a classical solution.
-/

open Matrix TauCeti.SymmetricHyperbolic
open scoped ContDiff

example (n N : ℕ) :
    IsSymmetricHyperbolic (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N)
      1 := by
  refine (isSymmetricHyperbolic_iff _ _).mpr
    ⟨zero_lt_one, fun _ _ ↦ ⟨isSymm_one, fun _ ↦ isSymm_zero, ?_⟩⟩
  intro ξ
  simp

example (n N : ℕ) (i : Fin N) (c : ℝ) :
    ¬ IsSymmetricHyperbolic (⟨fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N)
      c := by
  intro hS
  obtain ⟨hc, h⟩ := (isSymmetricHyperbolic_iff _ _).mp hS
  have hle := (h 0 0).2.2 (Pi.single i (1 : ℝ))
  exact hc.not_ge (by simpa using hle)

example {n N : ℕ} (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    (hg : ContDiff ℝ 1 g) :
    IsClassicalSolution (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N)
      (fun _ _ ↦ 0) T (fun _ x ↦ g x) := by
  apply (isClassicalSolution_iff _ _ _ _).mpr
  refine ⟨(hg.comp contDiff_snd).contDiffOn, ?_⟩
  intro t _ x
  simp [LinearSystem.apply_def]

example {n N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (j : Fin n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin N) :
    matDt (fun _ _ ↦ M) t x a b = 0 ∧ matDx (fun _ _ ↦ M) j t x a b = 0 := by
  simp [matDt_apply, matDx_apply]
