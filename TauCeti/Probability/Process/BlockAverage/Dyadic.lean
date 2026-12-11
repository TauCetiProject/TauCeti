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

The definition specializes `TauCeti.Probability.blockAverage`; its algebraic identities
also apply to nonnegative rational semimodules, and its convex identities apply over any
linearly ordered field.
-/

public section

noncomputable section

open Set

namespace TauCeti

variable {E : Type*}

section Average

variable [AddCommMonoid E] [Module ℚ≥0 E]

/-- The mean of the consecutive block of `2 ^ n` vectors starting at `k * 2 ^ n`,
as a finite empirical average. -/
def dyadicBlockMean (x : ℕ → E) (n k : ℕ) : E :=
  Probability.blockAverage (fun i (_ : Unit) => x i)
    (fun j : Fin (2 ^ n) => k * 2 ^ n + j) ()

/-- A dyadic mean is the empirical average over its consecutive block selection. -/
theorem dyadicBlockMean_def (x : ℕ → E) (n k : ℕ) :
    dyadicBlockMean x n k = Probability.blockAverage (fun i (_ : Unit) => x i)
      (fun j : Fin (2 ^ n) => k * 2 ^ n + j) () := (rfl)

/-- A dyadic block mean as a normalized sum over its consecutive indices. -/
theorem dyadicBlockMean_eq_smul_sum (R : Type*) [DivisionSemiring R] [Module R E]
    (x : ℕ → E) (n k : ℕ) :
    dyadicBlockMean x n k = (2 ^ n : R)⁻¹ •
      ∑ i ∈ Finset.range (2 ^ n), x (k * 2 ^ n + i) := by
  rw [dyadicBlockMean_def, Probability.blockAverage_apply_eq_smul_sum R,
    Fin.sum_univ_eq_sum_range (fun i => x (k * 2 ^ n + i))]
  simp

/-- A block of length one has its single vector as mean. -/
@[simp]
theorem dyadicBlockMean_zero (x : ℕ → E) (k : ℕ) : dyadicBlockMean x 0 k = x k := by
  simp [dyadicBlockMean_eq_smul_sum ℚ≥0]

end Average

section Algebra

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module ℚ≥0 E] [Module R E]

/-- The mean of a block is the midpoint of the means of its two children. -/
theorem dyadicBlockMean_succ (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Module R E] (x : ℕ → E) (n k : ℕ) :
    dyadicBlockMean x (n + 1) k =
      midpoint R (dyadicBlockMean x n (2 * k)) (dyadicBlockMean x n (2 * k + 1)) := by
  simp only [dyadicBlockMean_eq_smul_sum R, midpoint_eq_smul_add, invOf_eq_inv]
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by omega
  rw [hpow, Finset.sum_range_add]
  have hleft : k * (2 ^ n + 2 ^ n) = 2 * k * 2 ^ n := by ring
  have hright : ∀ i, 2 * k * 2 ^ n + (2 ^ n + i) = (2 * k + 1) * 2 ^ n + i :=
    fun i => by ring
  simp only [hleft, hright]
  have hscalar : (2 ^ (n + 1) : R)⁻¹ = (2 : R)⁻¹ * (2 ^ n : R)⁻¹ := by
    rw [pow_succ, mul_inv_rev]
  rw [hscalar]
  module

/-- A dyadic block mean belongs to every convex set containing the vectors in that block. -/
theorem _root_.Convex.dyadicBlockMean_mem {x : ℕ → E} {s : Set E} (hs : Convex R s) (n k : ℕ)
    (hx : ∀ i ∈ Ico (k * 2 ^ n) ((k + 1) * 2 ^ n), x i ∈ s) :
    dyadicBlockMean x n k ∈ s := by
  rw [dyadicBlockMean_eq_smul_sum R]
  have hpos : 0 < ∑ _i ∈ Finset.range (2 ^ n), (1 : R) := by simp
  simpa [Finset.centerMass] using hs.centerMass_mem (t := Finset.range (2 ^ n))
    (w := fun _ => (1 : R)) (fun _ _ => zero_le_one) hpos (fun i hi =>
      hx (k * 2 ^ n + i) ⟨Nat.le_add_right _ _, by
        rw [Finset.mem_range] at hi
        simpa [Nat.add_mul] using Nat.add_lt_add_left hi (k * 2 ^ n)⟩)

/-- The mean lies in the convex hull of precisely its consecutive block. -/
theorem dyadicBlockMean_mem_convexHull (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Module R E] (x : ℕ → E) (n k : ℕ) :
    dyadicBlockMean x n k ∈ convexHull R (x '' Ico (k * 2 ^ n) ((k + 1) * 2 ^ n)) :=
  (convex_convexHull R _).dyadicBlockMean_mem n k fun i hi =>
    subset_convexHull R _ ⟨i, hi, rfl⟩

end Algebra

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Module ℚ≥0 E]

/-- A common norm bound on the vectors bounds every dyadic block mean. -/
theorem norm_dyadicBlockMean_le {x : ℕ → E} {C : ℝ} (n k : ℕ)
    (hx : ∀ i ∈ Ico (k * 2 ^ n) ((k + 1) * 2 ^ n), ‖x i‖ ≤ C) :
    ‖dyadicBlockMean x n k‖ ≤ C := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (convex_closedBall (0 : E) C).dyadicBlockMean_mem n k
      (fun i hi => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx i hi)

/-- Separation at the cut between two sibling blocks separates their means. Only the tail
up to the end of the right child is needed. -/
theorem le_norm_dyadicBlockMean_sub {x : ℕ → E} {δ : ℝ} (n k : ℕ)
    (hsep : ∀ u ∈ convexHull ℝ (x '' Iic ((2 * k + 1) * 2 ^ n - 1)),
      ∀ v ∈ convexHull ℝ (x '' Ioo ((2 * k + 1) * 2 ^ n - 1) ((2 * k + 2) * 2 ^ n)),
        δ ≤ ‖u - v‖) :
    δ ≤ ‖dyadicBlockMean x n (2 * k) - dyadicBlockMean x n (2 * k + 1)‖ := by
  have hc : 0 < (2 * k + 1) * 2 ^ n := by positivity
  refine hsep _ (convexHull_mono (image_mono ?_)
    (dyadicBlockMean_mem_convexHull ℝ x n (2 * k))) _
    (convexHull_mono (image_mono ?_) (dyadicBlockMean_mem_convexHull ℝ x n (2 * k + 1)))
  · intro i hi
    simp only [mem_Ico, mem_Iic] at hi ⊢
    omega
  · intro i hi
    simp only [mem_Ico, mem_Ioo] at hi ⊢
    exact ⟨by omega, by simpa [Nat.add_assoc] using hi.2⟩

end TauCeti
