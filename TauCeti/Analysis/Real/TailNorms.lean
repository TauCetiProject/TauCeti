/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Pi.BlockTuple
import TauCeti.Order.Fin.Basic

/-!
# Nonincreasing sequences as norms of tails

The Euclidean norms of the tails `(g_k, …, g_(n-1))` of a vector `g ∈ ℝⁿ` do not increase with `k`.
Conversely, every finite sequence `f₀ ≥ ⋯ ≥ f_(n-1) ≥ 0` consists of the norms of the tails of some
vector, for instance the one with the coordinates `√(f_j² - f_(j+1)²)`, where `f_n = 0`. This
prescribes the error norms of a method whose errors are the tails of one vector, such as the
residual norms of GMRES (`Matrix.exists_isGMRESIterate_residual_eq`).

## Main results

* `Antitone.exists_sum_Ici_sq_eq_sq`: a nonnegative nonincreasing finite sequence consists of the
  Euclidean norms of the tails of a vector.
-/

public section

/-- For every finite sequence `f₀ ≥ ⋯ ≥ f_(n-1) ≥ 0` there is a vector `g` whose tails
`(g_k, …, g_(n-1))` have the Euclidean norms `f_k`. -/
theorem Antitone.exists_sum_Ici_sq_eq_sq {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f)
    (hf₀ : ∀ k, 0 ≤ f k) :
    ∃ g : Fin n → ℝ, ∀ k, ∑ j ∈ Finset.Ici k, g j ^ 2 = f k ^ 2 := by
  -- `F` extends the squares of `f` by zero.
  let F : Fin (n + 1) → ℝ := Fin.snoc (fun k ↦ f k ^ 2) 0
  have hF : Antitone F := Fin.monotone_snoc (α := ℝᵒᵈ)
    (fun i j hij ↦ pow_le_pow_left₀ (hf₀ j) (hf hij) 2) fun k ↦ sq_nonneg (f k)
  refine ⟨fun j ↦ √(F j.castSucc - F j.succ), fun k ↦ ?_⟩
  simp only [Real.sq_sqrt (sub_nonneg.2 (hF (Fin.castSucc_le_succ _)))]
  -- The differences telescope from the index `k` on.
  rw [← Finset.filter_le_eq_Ici, Finset.sum_filter]
  simpa [F, Nat.lt_succ_iff] using congrFun (TauCeti.const_add_sum_blockTuple ℝ F) k.castSucc
