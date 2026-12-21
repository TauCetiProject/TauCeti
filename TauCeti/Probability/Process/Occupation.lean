/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.SuccessorArray
public import TauCeti.Probability.Process.PathLaw.Shift
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Occupation counts and finite shifts

The expected occupation count is the sum of the individual visit probabilities.
Deleting finitely many initial observations does not change a limiting visit frequency.
This pathwise fact allows occupation limits to pass through a finite entrance time.
The same holds for partial sums of an observable divided by the number of visits to a state
that the path visits infinitely often.
The count `visitCount x y n` includes times zero through `n - 1`; shifting once gives the
positive-time convention, counting times one through `n`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti.Probability

variable {α : Type*}

/-- Deleting any finite prefix preserves and reflects convergence of the visit frequency. -/
theorem tendsto_visitCount_shift_iterate_div_iff (x : ℕ → α) (y : α) (k : ℕ) (r : ℝ) :
    Tendsto (fun n => (visitCount ((shift α)^[k] x) y n : ℝ) / n) atTop (𝓝 r) ↔
      Tendsto (fun n => (visitCount x y n : ℝ) / n) atTop (𝓝 r) := by
  classical
  have hone (z : ℕ → α) :
      Tendsto (fun n => (visitCount (shift α z) y n : ℝ) / n) atTop (𝓝 r) ↔
        Tendsto (fun n => (visitCount z y n : ℝ) / n) atTop (𝓝 r) := by
    have hd : Tendsto (fun n =>
        (visitCount (shift α z) y n : ℝ) / n - (visitCount z y n : ℝ) / n)
        atTop (𝓝 0) := by
      have hb : Bornology.IsBounded (Set.range (fun w : ℕ → α =>
          if w 0 = y then (1 : ℝ) else 0)) := by
        refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
        rintro _ ⟨w, rfl⟩
        dsimp only
        split_ifs <;> norm_num
      have havg (w : ℕ → α) (n : ℕ) :
          birkhoffAverage ℝ (shift α) (fun v => if v 0 = y then (1 : ℝ) else 0) n w =
            (visitCount w y n : ℝ) / n := by
        rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
        simp only [birkhoffAverage, birkhoffSum, shift_iterate_apply, zero_add,
          Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, smul_eq_mul,
          div_eq_inv_mul]
      simpa only [havg] using
        tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb (shift α) z
    constructor
    · intro h
      simpa only [sub_zero, sub_sub_cancel] using h.sub hd
    · intro h
      simpa only [zero_add, sub_add_cancel] using hd.add h
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using (hone ((shift α)^[k] x)).trans ih

/-- **Partial sums against visit counts through a finite prefix.** Let the path shifted by `m`
visit `y` infinitely often. If, along the shifted path, the partial sums of `h` divided by the
number of visits to `y` tend to `L`, then the same holds along the original path: the deleted
prefix adds a fixed number of visits and a fixed sum, both negligible against the growing visit
count. -/
theorem tendsto_inv_visitCount_smul_sum_of_shift {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℕ → α} {y : α} {m : ℕ}
    (hx : {n | (shift α)^[m] x n = y}.Infinite) {h : α → E} {L : E}
    (hL : Tendsto (fun n => (visitCount ((shift α)^[m] x) y n : ℝ)⁻¹ •
      ∑ k ∈ Finset.range n, h ((shift α)^[m] x k)) atTop (𝓝 L)) :
    Tendsto (fun n => (visitCount x y n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, h (x k)) atTop (𝓝 L) := by
  have hv : (shift α)^[m] x = fun i => x (m + i) :=
    funext fun i => by rw [shift_iterate_apply, add_comm]
  rw [hv] at hx hL
  have hN := tendsto_visitCount_atTop_of_infinite hx
  -- With `c` visits in the prefix and `N` after it, the shifted average is rescaled by
  -- `N / (N + c) → 1`.
  have hinv : Tendsto (fun n => ((visitCount (fun i => x (m + i)) y n : ℝ) +
      visitCount x y m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp hN))
  have hratio := (tendsto_natCast_div_add_atTop (visitCount x y m : ℝ)).comp hN
  have hlim := (hinv.smul_const (∑ k ∈ Finset.range m, h (x k))).add (hratio.smul hL)
  rw [zero_smul, zero_add, one_smul] at hlim
  rw [← tendsto_add_atTop_iff_nat m]
  refine hlim.congr' ?_
  filter_upwards [hN.eventually_ne_atTop 0] with n hn
  have hn' : (visitCount (fun i => x (m + i)) y n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Function.comp_apply]
  rw [add_comm n m, visitCount_add, Finset.sum_range_add, smul_add, smul_smul, Nat.cast_add,
    add_comm (visitCount x y m : ℝ), div_mul_eq_mul_div, mul_inv_cancel₀ hn', one_div]

/-- The expected number of visits in the first `n` observations is the sum of their
probabilities. The initial observation is included. A finite measure suffices. -/
theorem integral_visitCount {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : ℕ → Ω → α) (hX : ∀ i, Measurable (X i)) (y : α) (n : ℕ) :
    ∫ ω, (visitCount (fun k => X k ω) y n : ℝ) ∂μ =
      ∑ i ∈ Finset.range n, μ.real {ω | X i ω = y} := by
  classical
  have heq (ω : Ω) : (visitCount (fun k => X k ω) y n : ℝ) =
      ∑ i ∈ Finset.range n, {ω | X i ω = y}.indicator (fun _ => (1 : ℝ)) ω := by
    rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [heq]
  have hs (i : ℕ) : MeasurableSet {ω | X i ω = y} :=
    (measurableSet_singleton y).preimage (hX i)
  rw [integral_finsetSum _ (fun i _ => (integrable_const (1 : ℝ)).indicator (hs i))]
  exact Finset.sum_congr rfl fun i _ =>
    integral_indicator_one ((measurableSet_singleton y).preimage (hX i))

end TauCeti.Probability
