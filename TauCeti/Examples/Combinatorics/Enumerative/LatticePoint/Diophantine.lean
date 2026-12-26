/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Cone

/-!
# Regression examples: solution monoids and solution cones

The equation `a = b` has the solutions `(a, a)`, among them positive ones, and its solution cone is
the ray through `(1, 1)`, of dimension `2 - 1`. The equation `a + b = 0` has only the zero solution
in natural numbers, so both coordinates vanish on all of its solutions; its solution cone has
dimension `0` rather than `2 - 1`, so the dimension formula needs a positive solution. The
inequality `t ≥ 2 a` becomes the equation `t - 2 a - s = 0` with the slack variable `s`.
-/

open Matrix

-- The solutions of `a - b = 0` are the vectors `(a, a)`.
example (α : Fin 2 → ℕ) :
    α ∈ (!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid ↔ α 0 = α 1 := by
  simp [funext_iff, dotProduct, add_neg_eq_zero]

-- The solution cone of `a - b = 0` has dimension one.
example : Module.finrank ℝ (Submodule.span ℝ
    ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionCone : Set (Fin 2 → ℝ))) = 1 := by
  rw [finrank_span_solutionCone ⟨fun _ => 1, by simp [funext_iff, dotProduct]⟩]
  have h : LinearIndependent ℚ
      ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)).row :=
    .of_subsingleton 0 fun h => by simpa using congrFun h 0
  simp [h.rank_matrix]

-- The only solution of `a + b = 0` in natural numbers is zero.
example : (!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid = ⊥ := by
  ext α
  simp only [mem_solutionMonoid, AddSubmonoid.mem_bot, funext_iff, Fin.forall_fin_one,
    Fin.forall_fin_two]
  simp [mulVec, dotProduct]
  omega

-- The solutions of `t - 2 a - s = 0` are the solutions of `t ≥ 2 a` with `s = t - 2 a`.
example (a t : ℕ) : ![a, t] ∈ (0 : Matrix (Fin 0) (Fin 2) ℤ).inequalitySolutionMonoid
    (!![-2, 1] : Matrix (Fin 1) (Fin 2) ℤ) ↔ 2 * a ≤ t := by
  simp [Pi.le_def, dotProduct]
  omega
