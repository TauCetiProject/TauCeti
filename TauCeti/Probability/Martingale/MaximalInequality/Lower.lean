/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Algebra.Order.Group.Lattice
import TauCeti.Data.Finset.Sort
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import TauCeti.Probability.Martingale.OnCover.Submartingale
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Doob's maximal inequality for the lower values of a submartingale

Doob's maximal inequality bounds the measure of the event that a submartingale `f` reaches a high
level by its positive part at the last time. This file bounds the measure of the event that it
reaches a low level: if `S` is a countable set of times before `T` and `c ≤ E[f_t]` for all
`t ∈ S`, then `ε μ(∃ t ∈ S, f_t ≤ -ε) ≤ (E[f_T⁺] - c)⁺`. The outer positive part only matters when
`S` is empty.

A lower bound on the expectations has to appear, since a submartingale may start very low with
`f_T⁺ = 0`. When `S` has a lower bound `r` in the time set, one can take `c = E[f_r]`, which is the
usual form of the inequality. The form with `c` also applies to times decreasing to a limit.

With the upper inequality this gives a two-sided one: if `E[f_t] ≥ 0` for all `t ∈ S`, then
`ε μ(∃ t ∈ S, ε < |f_t|) ≤ 2 E[|f_T|]`. The measure need not be finite, only σ-finite on every
σ-algebra of the filtration.

## Main results

* `MeasureTheory.Submartingale.mul_measure_exists_mem_le_neg_le`: the inequality for the lower
  values.
* `MeasureTheory.Submartingale.mul_measure_exists_mem_lt_norm_le`: the two-sided inequality.

## References

* J. L. Doob, *Stochastic Processes*, Wiley, 1953, Chapter VII, Theorem 3.2.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Theorem 1.3.8 (ii).
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory.Submartingale

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The lower maximal inequality on `ℕ`, from optional stopping at the first time at which the
submartingale is at most `-ε`. -/
private theorem mul_measure_exists_le_le_neg_le {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {f : ℕ → Ω → ℝ} (hf : Submartingale f ℱ μ) (ε : ℝ≥0) (n : ℕ) :
    ε * μ {ω | ∃ k ≤ n, f k ω ≤ -ε} ≤ ENNReal.ofReal (∫ ω, (f⁺) n ω ∂μ - ∫ ω, f 0 ω ∂μ) := by
  obtain rfl | hε := eq_zero_or_pos ε
  · simp
  set A : Set Ω := {ω | ∃ k ≤ n, f k ω ≤ -ε}
  have hAU : A = ⋃ k ∈ Iic n, {ω | f k ω ≤ -ε} := by ext; simp [A]
  have hAtop : μ A ≠ ∞ := by
    rw [hAU]
    exact ((measure_biUnion_lt_top (finite_Iic n) fun k _ ↦
      (hf.integrable k).measure_le_lt_top (neg_lt_zero.2 (NNReal.coe_pos.2 hε)))).ne
  have hA : MeasurableSet A := by
    rw [hAU]
    exact .biUnion (to_countable _) fun k _ ↦
      measurableSet_le ((hf.stronglyMeasurable k).measurable.mono (ℱ.le k) le_rfl) measurable_const
  let τ : Ω → WithTop ℕ := fun ω ↦ ((f · ω).hittingBtwn (Iic (-(ε : ℝ))) 0 n : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hf.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Iic
  have hτn (ω : Ω) : τ ω ≤ n := WithTop.coe_le_coe.2 ((f · ω).hittingBtwn_le _ _ _)
  have hstop : ∫ ω, f 0 ω ∂μ ≤ ∫ ω, stoppedValue f τ ω ∂μ := by
    simpa only [stoppedValue_const] using
      hf.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ (fun _ ↦ zero_le) hτn
  have hle (ω : Ω) : stoppedValue f τ ω ≤ (f⁺) n ω - A.indicator (fun _ ↦ (ε : ℝ)) ω := by
    rw [Pi.posPart_apply, Pi.posPart_apply]
    by_cases hω : ω ∈ A
    · have hmem : stoppedValue f τ ω ∈ Iic (-(ε : ℝ)) :=
        stoppedValue_hittingBtwn_mem (by simpa [A] using hω)
      rw [indicator_of_mem hω]
      linarith [mem_Iic.1 hmem, posPart_nonneg (f n ω)]
    · have hend : (f · ω).hittingBtwn (Iic (-(ε : ℝ))) 0 n = n := by
        refine (f · ω).hittingBtwn_eq_end_iff.2 fun h ↦ absurd ?_ hω
        simpa [A] using h
      rw [indicator_of_notMem hω, sub_zero]
      have hτω : τ ω = n := WithTop.coe_inj.2 hend
      exact (stoppedValue_of_eq hτω).trans_le (le_posPart (f n ω))
  have hint : Integrable (A.indicator fun _ ↦ (ε : ℝ)) μ :=
    (integrable_indicator_iff hA).2 (integrableOn_const hAtop)
  have h := hstop.trans (integral_mono (hf.integrable_stoppedValue hτ hτn)
    ((hf.pos.integrable n).sub hint) hle)
  rw [integral_sub' (hf.pos.integrable n) hint, integral_indicator_const _ hA, smul_eq_mul] at h
  rw [← ofReal_measureReal hAtop, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable [LinearOrder ι] {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {f : ι → Ω → ℝ}

/-- **Doob's maximal inequality for the lower values of a submartingale.** Let `S` be a countable
set of times `t ≤ T` at which the expectation of the submartingale `f` is at least `c`. Then `ε`
times the measure of the event that `f` is at most `-ε` at some time of `S` is at most the positive
part of `E[f_T⁺] - c`. If `r` is a time before all those of `S`, one can take `c = E[f_r]`. The
measure need not be finite. -/
theorem mul_measure_exists_mem_le_neg_le (hf : Submartingale f ℱ μ) (ε : ℝ≥0) {S : Set ι}
    (hS : S.Countable) {T : ι} (hT : ∀ t ∈ S, t ≤ T) {c : ℝ} (hc : ∀ t ∈ S, c ≤ ∫ ω, f t ω ∂μ) :
    ε * μ {ω | ∃ t ∈ S, f t ω ≤ -ε} ≤
      ENNReal.ofReal (∫ ω, (f⁺) T ω ∂μ - c) := by
  -- By continuity from below, it is enough to treat the finite subsets of `S`.
  refine TauCeti.mul_measure_le_of_forall_finset (G := fun S ↦ {ω | ∃ t ∈ S, f t ω ≤ -ε})
    (fun _ _ h _ ⟨t, ht, hω⟩ ↦ ⟨t, h ht, hω⟩) hS ?_ fun F hF ↦ ?_
  · ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨t, ht, hω⟩ ↦ ⟨⟨{t}, by simpa using ht⟩, t, by simp, hω⟩,
      fun ⟨F, t, ht, hω⟩ ↦ ⟨t, F.property ht, hω⟩⟩
  obtain rfl | hFne := F.eq_empty_or_nonempty
  · simp
  -- Along an increasing enumeration of `F`, this is the inequality on `ℕ`.
  obtain ⟨τ, hτ, -, hτF, himage, -⟩ := F.exists_strictMonoOn_Iic_surj hFne
  set n := F.card - 1
  have hset : {ω | ∃ t ∈ (F : Set ι), f t ω ≤ -ε} = {ω | ∃ k ≤ n, f (τ k) ω ≤ -ε} := by
    ext ω
    simp [← himage]
  have hpos : ∫ ω, (f⁺) (τ n) ω ∂μ ≤ ∫ ω, (f⁺) T ω ∂μ := by
    simpa using hf.pos.setIntegral_le (hT _ (hF (hτF n))) MeasurableSet.univ
  rw [hset]
  exact ((hf.comp hτ).mul_measure_exists_le_le_neg_le ε n).trans
    (ENNReal.ofReal_le_ofReal (sub_le_sub hpos (hc _ (hF (hτF 0)))))

/-- **Two-sided maximal inequality for a submartingale with nonnegative expectations.** Let `S` be a
countable set of times `t ≤ T` at which the expectation of the submartingale `f` is nonnegative.
Then `ε` times the measure of the event that `|f|` exceeds `ε` at some time of `S` is at most twice
the `L¹` norm of `f_T`. The measure need not be finite. -/
theorem mul_measure_exists_mem_lt_norm_le (hf : Submartingale f ℱ μ) (ε : ℝ≥0) {S : Set ι}
    (hS : S.Countable) {T : ι} (hT : ∀ t ∈ S, t ≤ T) (h0 : ∀ t ∈ S, 0 ≤ ∫ ω, f t ω ∂μ) :
    ε * μ {ω | ∃ t ∈ S, ε < ‖f t ω‖} ≤ 2 * eLpNorm (f T) 1 μ := by
  have hsub : {ω | ∃ t ∈ S, ε < ‖f t ω‖} ⊆
      {ω | ∃ t ∈ S, (ε : ℝ) < f t ω} ∪ {ω | ∃ t ∈ S, f t ω ≤ -ε} := by
    rintro ω ⟨t, ht, h⟩
    obtain h | h := lt_abs.1 h
    exacts [.inl ⟨t, ht, h⟩, .inr ⟨t, ht, (lt_neg.1 h).le⟩]
  grw [two_mul, measure_mono hsub, measure_union_le, mul_add]
  gcongr
  · -- The first-crossing inequality for the positive parts, sampled at the times of `S` and `T`.
    have := (hS.insert T).to_subtype
    have hg := hf.comp (Subtype.val_monotone (· ∈ insert T S))
    have h := TauCeti.mul_measure_lt_iSup_le_setLIntegral (μ := μ)
      (u := fun (t : ↥(insert T S)) ω ↦ ENNReal.ofReal (f t ω)) (n := ⟨T, mem_insert T S⟩)
      (fun j _ ↦ (hg.stronglyMeasurable j).measurable.ennreal_ofReal)
      (fun j hj s hs ↦ hg.submartingaleOnCover.setLIntegral_ofReal_le hj hs) ε
    refine (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _).trans
      (h.trans ((setLIntegral_le_lintegral _ _).trans ?_))
    · obtain ⟨t, ht, hlt⟩ := hω
      exact (ENNReal.coe_lt_ofReal.2 hlt).trans_le
        (le_iSup₂_of_le ⟨t, mem_insert_of_mem T ht⟩ (hT t ht) le_rfl)
    · rw [eLpNorm_one_eq_lintegral_eNorm (hf.integrable T).aestronglyMeasurable]
      exact lintegral_mono fun ω ↦ Real.ofReal_le_eNorm _
  · refine (hf.mul_measure_exists_mem_le_neg_le ε hS hT h0).trans ?_
    rw [sub_zero, (hf.integrable T).eLpNorm_one_eq_ofReal_integral_norm]
    refine ENNReal.ofReal_le_ofReal (integral_mono (hf.pos.integrable T) (hf.integrable T).norm
      fun ω ↦ ?_)
    simpa only [Pi.posPart_apply, Real.norm_eq_abs] using TauCeti.posPart_le_abs (f T ω)

end MeasureTheory.Submartingale
