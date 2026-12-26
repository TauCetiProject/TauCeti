/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Cone

/-!
# Regression examples: solution monoids and solution cones

The equation `a = b` has the solutions `(a, a)`, among them positive ones, and its solution cone is
the ray through `(1, 1)`, of dimension `2 - 1`. The equation `a + b = 0` has only the zero solution
in natural numbers, so both coordinates vanish on all of its solutions; its solution cone has
dimension `0` rather than `2 - 1`, so the dimension formula needs a positive solution. The
inequality `t ≥ 2 a` becomes the equation `t - 2 a - s = 0` with the slack variable `s`, whose value
at a solution is `t - 2 a`.
-/

open Matrix

-- The solutions of `a - b = 0` are the vectors `(a, a)`.
example (α : Fin 2 → ℕ) :
    α ∈ (!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid ↔ α 0 = α 1 := by
  simp [funext_iff, dotProduct, add_neg_eq_zero]

-- The solution cone of `a - b = 0` is the ray through `(1, 1)`.
example (x : Fin 2 → ℝ) :
    x ∈ (!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionCone ↔ ∃ c : ℝ, 0 ≤ c ∧ x = c • ![1, 1] := by
  simp only [mem_solutionCone, Pi.le_def, funext_iff, Fin.forall_fin_one, Fin.forall_fin_two]
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  simp only [map_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
    Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Int.cast_one, Int.cast_neg]
  exact ⟨fun h => ⟨x 0, h.1.1, by ring, by linarith [h.2]⟩,
    fun ⟨c, hc, h0, h1⟩ => ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩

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

-- The solution cone of `a + b = 0` has dimension zero, although `2 - 1 = 1`.
example : Module.finrank ℝ (Submodule.span ℝ
    ((!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ).solutionCone : Set (Fin 2 → ℝ))) = 0 := by
  have h (x : Fin 2 → ℝ) (hx : x ∈ (!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ).solutionCone) :
      x = 0 := by
    obtain ⟨hx0, hx⟩ := mem_solutionCone.1 hx
    have h0 : 0 ≤ x 0 := hx0 0
    have h1 : 0 ≤ x 1 := hx0 1
    have hsum : x 0 + x 1 = 0 := by simpa [mulVec, dotProduct] using congrFun hx 0
    exact funext (Fin.forall_fin_two.2 ((add_eq_zero_iff_of_nonneg_left h0 h1).1 hsum))
  rw [Submodule.span_eq_bot.2 h, finrank_bot]

-- The vector `(a, t)` satisfies the inequality `t ≥ 2 a`.
example (a t : ℕ) : ![a, t] ∈ (0 : Matrix (Fin 0) (Fin 2) ℤ).inequalitySolutionMonoid
    (!![-2, 1] : Matrix (Fin 1) (Fin 2) ℤ) ↔ 2 * a ≤ t := by
  simp [Pi.le_def, dotProduct]
  omega

-- The system with a slack variable `s` is the equation `t = 2 a + s`.
example (a t s : ℕ) : Sum.elim ![a, t] ![s] ∈
    (fromBlocks (0 : Matrix (Fin 0) (Fin 2) ℤ) 0 (!![-2, 1] : Matrix (Fin 1) (Fin 2) ℤ)
      (-1 : Matrix (Fin 1) (Fin 1) ℤ)).solutionMonoid ↔ t = 2 * a + s := by
  rw [mem_solutionMonoid_fromBlocks_neg_one]
  simp [funext_iff, dotProduct]
  omega

-- The slack variable of a solution `(a, t)` of `t ≥ 2 a` is `t - 2 a`.
example (α : (0 : Matrix (Fin 0) (Fin 2) ℤ).inequalitySolutionMonoid
    (!![-2, 1] : Matrix (Fin 1) (Fin 2) ℤ)) :
    ((((0 : Matrix (Fin 0) (Fin 2) ℤ).slackEquiv !![-2, 1]).symm α : Fin 2 ⊕ Fin 1 → ℕ)
      (.inr 0) : ℤ) = (α : Fin 2 → ℕ) 1 - 2 * (α : Fin 2 → ℕ) 0 := by
  rw [coe_slackEquiv_symm_apply_inr]
  simp [mulVec, dotProduct]
  ring
