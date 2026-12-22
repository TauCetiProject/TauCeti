/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Data.Finset.Sort
import TauCeti.Probability.Martingale.Basic

/-!
# Doob's maximal inequality for the lower values of a submartingale

Doob's maximal inequality bounds the probability that a submartingale `f` reaches a high level by
its positive part at the last time. This file bounds the probability that it reaches a low level:
if `S` is a countable set of times before `T` and `c ≤ E[f_t]` for all `t ∈ S`, then
`ε P(∃ t ∈ S, f_t ≤ -ε) ≤ E[f_T⁺] - c`.

A lower bound on the expectations has to appear, since a submartingale may start very low with
`f_T⁺ = 0`. When `S` has a lower bound `r` in the time set, one can take `c = E[f_r]`, which is the
usual form of the inequality. The form with `c` also applies to times decreasing to a limit.

## Main results

* `MeasureTheory.Submartingale.mul_measure_exists_mem_le_neg_le`: the inequality above.

## References

* J. L. Doob, *Stochastic Processes*, Wiley, 1953, Chapter VII, Theorem 3.2.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Theorem 1.3.8 (ii).
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory.Submartingale

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The lower maximal inequality on `ℕ`, from optional stopping at the first time at which the
submartingale is at most `-ε`. -/
private theorem mul_measureReal_exists_le_le_neg_le {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Submartingale f ℱ μ) (ε : ℝ) (n : ℕ) :
    ε * μ.real {ω | ∃ k ≤ n, f k ω ≤ -ε} ≤ ∫ ω, (f⁺) n ω ∂μ - ∫ ω, f 0 ω ∂μ := by
  set A : Set Ω := {ω | ∃ k ≤ n, f k ω ≤ -ε}
  have hA : MeasurableSet A := by
    have : A = ⋃ k ∈ Iic n, {ω | f k ω ≤ -ε} := by ext; simp [A]
    rw [this]
    exact .biUnion (to_countable _) fun k _ ↦
      measurableSet_le ((hf.stronglyMeasurable k).measurable.mono (ℱ.le k) le_rfl) measurable_const
  let τ : Ω → WithTop ℕ := fun ω ↦ ((f · ω).hittingBtwn (Iic (-ε)) 0 n : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hf.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Iic
  have hτn (ω : Ω) : τ ω ≤ n := WithTop.coe_le_coe.2 ((f · ω).hittingBtwn_le _ _ _)
  have hstop : ∫ ω, f 0 ω ∂μ ≤ ∫ ω, stoppedValue f τ ω ∂μ :=
    hf.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ (fun _ ↦ zero_le) hτn
  have hle (ω : Ω) : stoppedValue f τ ω ≤ (f⁺) n ω - A.indicator (fun _ ↦ ε) ω := by
    by_cases hω : ω ∈ A
    · have hmem : stoppedValue f τ ω ∈ Iic (-ε) :=
        stoppedValue_hittingBtwn_mem (by simpa [A] using hω)
      rw [indicator_of_mem hω]
      linarith [mem_Iic.1 hmem, show 0 ≤ (f⁺) n ω from posPart_nonneg (f n ω)]
    · have hend : (f · ω).hittingBtwn (Iic (-ε)) 0 n = n := by
        refine (f · ω).hittingBtwn_eq_end_iff.2 fun h ↦ absurd ?_ hω
        simpa [A] using h
      rw [indicator_of_notMem hω, sub_zero]
      -- `stoppedValue` evaluates `f` at the finite value of `τ`, definitionally.
      have hval : stoppedValue f τ ω = f n ω := congrArg (f · ω) hend
      exact hval.trans_le (le_posPart (f n ω))
  have hint : Integrable (A.indicator fun _ ↦ ε) μ := (integrable_const ε).indicator hA
  have h := hstop.trans (integral_mono (hf.integrable_stoppedValue hτ hτn)
    ((hf.pos.integrable n).sub hint) hle)
  rw [integral_sub' (hf.pos.integrable n) hint, integral_indicator_const _ hA, smul_eq_mul] at h
  linarith

variable [LinearOrder ι] {ℱ : Filtration ι mΩ} {f : ι → Ω → ℝ}

/-- **Doob's maximal inequality for the lower values of a submartingale.** Let `S` be a countable
set of times `t ≤ T` at which the expectation of the submartingale `f` is at least `c`. The
probability that `f` is at most `-ε` at some time of `S` is at most `(E[f_T⁺] - c) / ε`. If `r` is a
time before all those of `S`, one can take `c = E[f_r]`. -/
theorem mul_measure_exists_mem_le_neg_le (hf : Submartingale f ℱ μ) (ε : ℝ≥0) {S : Set ι}
    (hS : S.Countable) {T : ι} (hT : ∀ t ∈ S, t ≤ T) {c : ℝ} (hc : ∀ t ∈ S, c ≤ ∫ ω, f t ω ∂μ) :
    ε * μ {ω | ∃ t ∈ S, f t ω ≤ -ε} ≤
      ENNReal.ofReal (∫ ω, (f⁺) T ω ∂μ - c) := by
  -- The event for `S` is the increasing union of the events for the finite subsets of `S`.
  have := hS.to_subtype
  have hUnion : {ω | ∃ t ∈ S, f t ω ≤ -ε} = ⋃ F : Finset S, ⋃ t ∈ F, {ω | f t ω ≤ -ε} := by
    rw [← iUnion_eq_iUnion_finset]
    ext
    simp
  have hdir : Directed (· ⊆ ·) fun F : Finset S ↦ ⋃ t ∈ F, {ω | f t ω ≤ -ε} :=
    Monotone.directed_le fun F G h ↦ biUnion_subset_biUnion_left h
  rw [hUnion, hdir.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun F ↦ ?_
  obtain rfl | hF := F.eq_empty_or_nonempty
  · simp
  -- Along an increasing enumeration of `F`, this is the inequality on `ℕ`.
  obtain ⟨τ, hτ, -, -, himage, -⟩ := F.exists_strictMonoOn_Iic_surj hF
  have hmono : Monotone fun j ↦ (τ j : ι) := fun _ _ h ↦ hτ h
  set n := F.card - 1
  have hset : ⋃ t ∈ F, {ω | f t ω ≤ -ε} = {ω | ∃ k ≤ n, f (τ k) ω ≤ -ε} := by
    ext ω
    simp [← Finset.mem_coe, ← himage]
  have hpos : ∫ ω, (f⁺) (τ n) ω ∂μ ≤ ∫ ω, (f⁺) T ω ∂μ := by
    simpa using hf.pos.setIntegral_le (hT _ (τ n).property) MeasurableSet.univ
  rw [hset, ← ofReal_measureReal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal
    (((hf.comp hmono).mul_measureReal_exists_le_le_neg_le ε n).trans
      (sub_le_sub hpos (hc _ (τ 0).property)))

end MeasureTheory.Submartingale
