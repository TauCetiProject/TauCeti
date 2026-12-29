/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import TauCeti.Topology.Order.Cadlag.GridSum
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousLimit
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Sums over the jumps of a càdlàg path in a time window

Let `G` vanish on a ball around `0`. For a càdlàg path `x : ℝ≥0 → E` the sum
`∑_{a < s ≤ b} G(x s - x (s-))` over the jumps in a window `(a, b]` is a finite sum. This file
proves that for a Borel function `G` it is a measurable function of the window `s ↦ x s - x a`,
`s ∈ [a, b]`, of the path, the same function for every càdlàg path
(`TauCeti.exists_stronglyMeasurable_finsum_mem_jump_eq`). So for a process with independent
increments, the sums over the jumps in disjoint windows are independent.

For a continuous `G` this holds because the sum is the limit of the sums of `G` over the increments
along uniform grids (`IsCadlag.tendsto_sum_grid`). The sum passes to pointwise limits in `G`
(`IsCadlag.tendsto_finsum_mem_jump`), which gives the result for every Borel `G`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace F]

/-- The continuous case of `exists_stronglyMeasurable_finsum_mem_jump_eq`: the sum over the jumps
is the limit of the sums over the increments along uniform grids. -/
private theorem exists_stronglyMeasurable_finsum_mem_jump_eq_of_continuous {G : E → F}
    (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) (hG0 : ∀ y, ‖y‖ < ε → G y = 0) {a b : ℝ≥0}
    (hab : a ≤ b) :
    ∃ Φ : (Icc a b → E) → F, StronglyMeasurable Φ ∧ ∀ x : ℝ≥0 → E, IsCadlag x →
      ∑ᶠ s ∈ Ioc a b, G (x s - leftLim x s) = Φ fun s ↦ x s - x a := by
  -- `y` extended to all times by its value at the nearest point of `[a, b]`
  let S : ℕ → (Icc a b → E) → F := fun n y ↦ ∑ i ∈ Finset.range n,
    G (y (projIcc a b hab (a + (i + 1) * ((b - a) / n))) -
      y (projIcc a b hab (a + i * ((b - a) / n))))
  have hS (n : ℕ) : StronglyMeasurable (S n) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ hG.stronglyMeasurable.comp_measurable
      ((measurable_pi_apply _).sub (measurable_pi_apply _))
  refine ⟨fun y ↦ limUnder atTop (S · y), .limUnder hS, fun x hx ↦ ?_⟩
  refine ((hx.tendsto_sum_grid hG hε hG0 hab).congr fun n ↦ ?_).limUnder_eq.symm
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
  have hmem (k : ℕ) (hk : k ≤ n) : a + k * ((b - a) / n) ∈ Icc a b := by
    refine ⟨le_self_add, ?_⟩
    calc a + k * ((b - a) / n) ≤ a + n * ((b - a) / n) := by gcongr
      _ = b := by
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega : n ≠ 0)), add_tsub_cancel_of_le hab]
  have h₁ := hmem i (by omega)
  have h₂ := hmem (i + 1) hi'
  rw [Nat.cast_succ] at h₂
  simp only [projIcc_of_mem hab h₁, projIcc_of_mem hab h₂, sub_sub_sub_cancel_right]

/-- **The sum over the jumps in a window is a measurable function of the window.** Let `G` be
strongly measurable and vanish on a ball around `0`. There is a strongly measurable `Φ` such that
`∑_{a < s ≤ b} G(x s - x (s-)) = Φ(s ↦ x s - x a, s ∈ [a, b])` for every càdlàg path `x`. -/
theorem exists_stronglyMeasurable_finsum_mem_jump_eq [NormedSpace ℝ F] {G : E → F}
    (hG : StronglyMeasurable G) {ε : ℝ} (hε : 0 < ε) (hG0 : ∀ y, ‖y‖ < ε → G y = 0)
    {a b : ℝ≥0} (hab : a ≤ b) :
    ∃ Φ : (Icc a b → E) → F, StronglyMeasurable Φ ∧ ∀ x : ℝ≥0 → E, IsCadlag x →
      ∑ᶠ s ∈ Ioc a b, G (x s - leftLim x s) = Φ fun s ↦ x s - x a := by
  have hball (f : E → F) (hf : EqOn f 0 (Metric.closedBall 0 (ε / 2))) (y : E)
      (hy : ‖y‖ < ε / 2) : f y = 0 :=
    hf (mem_closedBall_zero_iff.2 hy.le)
  refine hG.induction_continuous_tendsto_of_eqOn_zero (K := Metric.closedBall 0 (ε / 2))
    Metric.isClosed_closedBall
    (motive := fun f ↦ ∃ Φ : (Icc a b → E) → F, StronglyMeasurable Φ ∧ ∀ x : ℝ≥0 → E, IsCadlag x →
      ∑ᶠ s ∈ Ioc a b, f (x s - leftLim x s) = Φ fun s ↦ x s - x a)
    (fun f hf hf0 ↦ exists_stronglyMeasurable_finsum_mem_jump_eq_of_continuous hf (half_pos hε)
      (hball f hf0) hab)
    (fun f g _ hf0 hlim ih ↦ ?_) fun y hy ↦
      hG0 y ((mem_closedBall_zero_iff.1 hy).trans_lt (half_lt_self hε))
  choose Φ hΦ hΦeq using ih
  refine ⟨fun y ↦ limUnder atTop (Φ · y), .limUnder hΦ, fun x hx ↦ ?_⟩
  exact ((hx.tendsto_finsum_mem_jump (half_pos hε) (fun n ↦ hball _ (hf0 n)) hlim a b).congr
    fun n ↦ hΦeq n x hx).limUnder_eq.symm

end TauCeti
