/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.Convergence

/-!
# Repeated nodes in the Pólya–Steklov criterion

The distinctness assumption in `TauCeti.tendsto_sum_mul_integral_iff` is essential for
necessity. Add two copies of the left endpoint with opposite weights to the midpoint rule
on the unit interval. Their contributions cancel for every integrand, but the sum of
absolute weights grows without bound.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- With repeated nodes in the unit interval, a rule can converge on all continuous functions
even though the sum of absolute weights is `2n + 1` at stage `n`. -/
theorem exists_tendsto_sum_mul_integral_and_unbounded_sum_abs :
    ∃ w x : (n : ℕ) → Fin (n + 3) → ℝ,
      (∀ n i, x n i ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, x n 0 = 0 ∧ x n 1 = 0) ∧
      (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
        Tendsto (fun n ↦ ∑ i, w n i * f (x n i)) atTop (𝓝 (∫ y in (0 : ℝ)..1, f y))) ∧
      (∀ n, ∑ i, |w n i| = 2 * (n : ℝ) + 1) ∧
      ¬ ∃ C, ∀ n, ∑ i, |w n i| ≤ C := by
  let d (n : ℕ) := 1 / (n + 1 : ℝ)
  let w (n : ℕ) : Fin (n + 3) → ℝ := Fin.cons (n : ℝ) (Fin.cons (-(n : ℝ)) fun _ ↦ d n)
  let x (n : ℕ) : Fin (n + 3) → ℝ :=
    Fin.cons 0 (Fin.cons 0 fun i : Fin (n + 1) ↦ ((i : ℝ) + 1 / 2) * d n)
  have mass (n : ℕ) : ∑ i, |w n i| = 2 * (n : ℝ) + 1 := by
    have hd : 0 < d n := by unfold d; positivity
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ, abs_neg, Nat.abs_cast, abs_of_pos hd,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    unfold d
    field_simp
    ring
  refine ⟨w, x, ?_, fun n ↦ ⟨rfl, rfl⟩, ?_, mass, ?_⟩
  · intro n i
    refine Fin.cases (by simp [x]) (fun j ↦ ?_) i
    refine Fin.cases (by simp [x]) (fun k ↦ ?_) j
    simp only [x, Fin.cons_succ, mem_Icc, d, ← mul_div_assoc, mul_one]
    have hk : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  · intro f hf
    have hc : ContinuousOn f (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    refine (hc.tendsto_midpointRule.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [w, x, Fin.cons_zero, Fin.cons_succ, neg_mul, add_neg_cancel_left,
      Function.comp_apply, midpointRule_def, sub_zero, zero_add, Nat.cast_add, Nat.cast_one,
      ← Fin.sum_univ_eq_sum_range, ← Finset.mul_sum, d]
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h := hC n
    rw [mass] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]

end TauCeti
