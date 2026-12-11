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

`dyadicBlockAverage x n k` averages the `2 ^ n` entries of `x` beginning at `k * 2 ^ n`.
The parent mean is the midpoint of the two child means. The mean belongs to the convex
hull of its block and inherits every common norm bound on the entries. These facts allow
successive binary revelation of a block to be represented by a bounded martingale.

The definition specializes `TauCeti.Probability.blockAverage`; its algebraic identities
also apply to nonnegative rational semimodules. The parent/child midpoint identity holds
over any ring in which `2` is invertible, and the convex identities apply over any
linearly ordered field.
-/

public section

noncomputable section

open Set

namespace TauCeti.Probability

/-- An offset below the dyadic block length gives an index in that block. -/
theorem add_mem_Ico_dyadicBlock {n k i : ℕ} (hi : i < 2 ^ n) :
    k * 2 ^ n + i ∈ Ico (k * 2 ^ n) ((k + 1) * 2 ^ n) := by
  simp only [mem_Ico, Nat.add_mul, one_mul]
  omega

/-- The right endpoint of a dyadic sub-block lies within its containing prefix. -/
theorem dyadicBlockEnd_le (N n k : ℕ) (hn : n ≤ N) (hk : k < 2 ^ n) :
    (k + 1) * 2 ^ (N - n) ≤ 2 ^ N := by
  calc
    (k + 1) * 2 ^ (N - n) ≤ 2 ^ n * 2 ^ (N - n) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
    _ = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le hn]

variable {E : Type*}

section Average

variable [AddCommMonoid E] [Module ℚ≥0 E]

/-- The mean of the consecutive block of `2 ^ n` vectors starting at `k * 2 ^ n`,
as a finite empirical average. -/
def dyadicBlockAverage (x : ℕ → E) (n k : ℕ) : E :=
  blockAverage (fun i (_ : Unit) => x i)
    (fun j : Fin (2 ^ n) => k * 2 ^ n + j) ()

/-- A dyadic mean is the empirical average over its consecutive block selection. -/
theorem dyadicBlockAverage_def (x : ℕ → E) (n k : ℕ) :
    dyadicBlockAverage x n k = blockAverage (fun i (_ : Unit) => x i)
      (fun j : Fin (2 ^ n) => k * 2 ^ n + j) () := (rfl)

/-- A dyadic block mean as a normalized sum over its consecutive indices. -/
theorem dyadicBlockAverage_eq_smul_sum (R : Type*) [DivisionSemiring R] [Module R E]
    (x : ℕ → E) (n k : ℕ) :
    dyadicBlockAverage x n k = (2 ^ n : R)⁻¹ •
      ∑ i ∈ Finset.range (2 ^ n), x (k * 2 ^ n + i) := by
  rw [dyadicBlockAverage_def, blockAverage_apply_eq_smul_sum R,
    Fin.sum_univ_eq_sum_range (fun i => x (k * 2 ^ n + i))]
  simp

/-- Changing entries outside a dyadic block does not change its average. -/
theorem dyadicBlockAverage_congr {x y : ℕ → E} (n k : ℕ)
    (hxy : ∀ i ∈ Ico (k * 2 ^ n) ((k + 1) * 2 ^ n), x i = y i) :
    dyadicBlockAverage x n k = dyadicBlockAverage y n k := by
  simp only [dyadicBlockAverage_eq_smul_sum ℚ≥0]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply hxy
  exact add_mem_Ico_dyadicBlock (Finset.mem_range.mp hi)

/-- A block of length one has its single vector as mean. -/
@[simp]
theorem dyadicBlockAverage_zero (x : ℕ → E) (k : ℕ) : dyadicBlockAverage x 0 k = x k := by
  simp [dyadicBlockAverage_eq_smul_sum ℚ≥0]

end Average

section Algebra

variable [AddCommGroup E] [Module ℚ≥0 E]

/-- The mean of a block is the midpoint of the means of its two children. -/
theorem dyadicBlockAverage_succ (R : Type*) [Ring R] [Invertible (2 : R)]
    [Module R E] (x : ℕ → E) (n k : ℕ) :
    dyadicBlockAverage x (n + 1) k =
      midpoint R (dyadicBlockAverage x n (2 * k)) (dyadicBlockAverage x n (2 * k + 1)) := by
  have hdouble : dyadicBlockAverage x (n + 1) k + dyadicBlockAverage x (n + 1) k =
      dyadicBlockAverage x n (2 * k) + dyadicBlockAverage x n (2 * k + 1) := by
    simp only [dyadicBlockAverage_eq_smul_sum ℚ≥0]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by omega
    rw [hpow, Finset.sum_range_add]
    have hleft : k * (2 ^ n + 2 ^ n) = 2 * k * 2 ^ n := by ring
    have hright : ∀ i, 2 * k * 2 ^ n + (2 ^ n + i) = (2 * k + 1) * 2 ^ n + i :=
      fun i => by ring
    simp only [hleft, hright]
    have hscalar : (2 : ℚ≥0) * (2 ^ (n + 1) : ℚ≥0)⁻¹ = (2 ^ n : ℚ≥0)⁻¹ := by
      simp [pow_succ, mul_inv_rev]
    rw [← two_smul ℚ≥0, smul_smul, hscalar, smul_add]
  have h := congrArg (fun v : E => (⅟2 : R) • v) hdouble
  simpa only [← smul_add, ← two_smul R, invOf_smul_smul, midpoint_eq_smul_add] using h

/-- A dyadic block mean belongs to every convex set containing the vectors in that block. -/
theorem _root_.Convex.dyadicBlockAverage_mem {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Module R E] {x : ℕ → E} {s : Set E} (hs : Convex R s) (n k : ℕ)
    (hx : ∀ i ∈ Ico (k * 2 ^ n) ((k + 1) * 2 ^ n), x i ∈ s) :
    dyadicBlockAverage x n k ∈ s := by
  rw [dyadicBlockAverage_eq_smul_sum R]
  have hpos : 0 < ∑ _i ∈ Finset.range (2 ^ n), (1 : R) := by simp
  simpa [Finset.centerMass] using hs.centerMass_mem (t := Finset.range (2 ^ n))
    (w := fun _ => (1 : R)) (fun _ _ => zero_le_one) hpos (fun i hi =>
      hx (k * 2 ^ n + i) (add_mem_Ico_dyadicBlock (Finset.mem_range.mp hi)))

/-- The mean lies in the convex hull of precisely its consecutive block. -/
theorem dyadicBlockAverage_mem_convexHull (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Module R E] (x : ℕ → E) (n k : ℕ) :
    dyadicBlockAverage x n k ∈ convexHull R (x '' Ico (k * 2 ^ n) ((k + 1) * 2 ^ n)) :=
  (convex_convexHull R _).dyadicBlockAverage_mem n k fun i hi =>
    subset_convexHull R _ ⟨i, hi, rfl⟩

end Algebra

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Module ℚ≥0 E]

/-- A common norm bound on the vectors bounds every dyadic block mean. -/
theorem norm_dyadicBlockAverage_le {x : ℕ → E} {C : ℝ} (n k : ℕ)
    (hx : ∀ i ∈ Ico (k * 2 ^ n) ((k + 1) * 2 ^ n), ‖x i‖ ≤ C) :
    ‖dyadicBlockAverage x n k‖ ≤ C := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (convex_closedBall (0 : E) C).dyadicBlockAverage_mem n k
      (fun i hi => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx i hi)

/-- Separation at the cut between two sibling blocks separates their means. Only the tail
up to the end of the right child is needed. -/
theorem le_norm_dyadicBlockAverage_sub {x : ℕ → E} {δ : ℝ} (n k : ℕ)
    (hsep : ∀ u ∈ convexHull ℝ (x '' Iic ((2 * k + 1) * 2 ^ n - 1)),
      ∀ v ∈ convexHull ℝ (x '' Ioo ((2 * k + 1) * 2 ^ n - 1) ((2 * k + 2) * 2 ^ n)),
        δ ≤ ‖u - v‖) :
    δ ≤ ‖dyadicBlockAverage x n (2 * k) - dyadicBlockAverage x n (2 * k + 1)‖ := by
  have hc : 0 < (2 * k + 1) * 2 ^ n := by positivity
  refine hsep _ (convexHull_mono (image_mono ?_)
    (dyadicBlockAverage_mem_convexHull ℝ x n (2 * k))) _
    (convexHull_mono (image_mono ?_) (dyadicBlockAverage_mem_convexHull ℝ x n (2 * k + 1)))
  · intro i hi
    simp only [mem_Ico, mem_Iic] at hi ⊢
    omega
  · intro i hi
    simp only [mem_Ico, mem_Ioo] at hi ⊢
    exact ⟨by omega, by simpa [Nat.add_assoc] using hi.2⟩

end TauCeti.Probability
