/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.BlockAverage.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Algebra.CharP.Invertible

/-!
# Consecutive dyadic block means

`dyadicBlockMean x n k` averages the `2 ^ n` entries of `x` beginning at `k * 2 ^ n`.
The parent mean is the midpoint of the two child means. The mean belongs to the convex
hull of its block and inherits every common norm bound on the entries. These facts allow
successive binary revelation of a block to be represented by a bounded martingale.

The definition specializes `TauCeti.Probability.blockAverage`; its algebraic and convex
identities need only a real module.
-/

public section

noncomputable section

open Set

namespace TauCeti

variable {E : Type*}

section Algebra

variable [AddCommGroup E] [Module ℝ E]

private local instance blockMeanNNRatModule : Module ℚ≥0 E :=
  Module.compHom E (algebraMap ℚ≥0 ℝ)

/-- The mean of the consecutive block of `2 ^ n` vectors starting at `k * 2 ^ n`,
as a finite empirical average. -/
def dyadicBlockMean (x : ℕ → E) (n k : ℕ) : E :=
  Probability.blockAverage (fun i (_ : Unit) => x i)
    (fun j : Fin (2 ^ n) => k * 2 ^ n + j) ()

/-- A dyadic block mean as a normalized sum over its consecutive indices. -/
theorem dyadicBlockMean_eq_smul_sum (x : ℕ → E) (n k : ℕ) :
    dyadicBlockMean x n k = (2 ^ n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range (2 ^ n), x (k * 2 ^ n + i) := by
  rw [dyadicBlockMean, Probability.blockAverage_apply_eq_smul_sum ℝ,
    Fin.sum_univ_eq_sum_range (fun i => x (k * 2 ^ n + i))]
  simp

/-- A block of length one has its single vector as mean. -/
@[simp]
theorem dyadicBlockMean_zero (x : ℕ → E) (k : ℕ) : dyadicBlockMean x 0 k = x k := by
  simp [dyadicBlockMean_eq_smul_sum]

/-- The mean of a block is the midpoint of the means of its two children. -/
theorem dyadicBlockMean_succ (x : ℕ → E) (n k : ℕ) :
    dyadicBlockMean x (n + 1) k =
      midpoint ℝ (dyadicBlockMean x n (2 * k)) (dyadicBlockMean x n (2 * k + 1)) := by
  simp only [dyadicBlockMean_eq_smul_sum, midpoint_eq_smul_add, invOf_eq_inv]
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by omega
  rw [hpow, Finset.sum_range_add]
  have hleft : k * (2 ^ n + 2 ^ n) = 2 * k * 2 ^ n := by ring
  have hright : ∀ i, 2 * k * 2 ^ n + (2 ^ n + i) = (2 * k + 1) * 2 ^ n + i :=
    fun i => by ring
  simp only [hleft, hright]
  have hscalar : (2 ^ (n + 1) : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (2 ^ n : ℝ)⁻¹ := by
    rw [pow_succ, mul_inv_rev]
  rw [hscalar]
  module

/-- A dyadic block mean belongs to every convex set containing the vectors in that block. -/
theorem _root_.Convex.dyadicBlockMean_mem {x : ℕ → E} {s : Set E} (hs : Convex ℝ s) (n k : ℕ)
    (hx : ∀ i ∈ Ico (k * 2 ^ n) ((k + 1) * 2 ^ n), x i ∈ s) :
    dyadicBlockMean x n k ∈ s := by
  induction n generalizing k with
  | zero => simpa using hx k (by simp)
  | succ n ih =>
    rw [dyadicBlockMean_succ]
    refine hs.midpoint_mem (ih (2 * k) fun i hi => hx i ?_)
      (ih (2 * k + 1) fun i hi => hx i ?_) <;>
      simp only [mem_Ico, pow_succ] at * <;> constructor <;> nlinarith [hi.1, hi.2]

/-- The mean lies in the convex hull of precisely its consecutive block. -/
theorem dyadicBlockMean_mem_convexHull (x : ℕ → E) (n k : ℕ) :
    dyadicBlockMean x n k ∈ convexHull ℝ (x '' Ico (k * 2 ^ n) ((k + 1) * 2 ^ n)) :=
  (convex_convexHull ℝ _).dyadicBlockMean_mem n k fun i hi =>
    subset_convexHull ℝ _ ⟨i, hi, rfl⟩

end Algebra

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common norm bound on the vectors bounds every dyadic block mean. -/
theorem norm_dyadicBlockMean_le {x : ℕ → E} {C : ℝ} (hx : ∀ i, ‖x i‖ ≤ C) (n k : ℕ) :
    ‖dyadicBlockMean x n k‖ ≤ C := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (convex_closedBall (0 : E) C).dyadicBlockMean_mem n k
      (fun i _ => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx i)

end TauCeti
