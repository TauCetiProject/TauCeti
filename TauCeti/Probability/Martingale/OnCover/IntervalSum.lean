/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.LinearLocallyFinite

/-!
# Reconstructing martingales on a cover from interval sums

On a locally finite linear time order, summing differences over `(k, n]` gives a process
that vanishes up to time `k`. The criterion `TauCeti.martingaleOnCover_sum_Ioc_iff` tests
only the differences after `k`, even when the time order has no first element. This allows
one to construct transforms on the original filtration without reindexing at each starting
time. For an initial value held fixed up to `k`, use
`TauCeti.martingaleOnCover_add_sum_Ioc_iff`.

The construction generalizes the interval-sum argument in
`TauCeti.MartingaleOnCover.sum_Ioc_clm_apply_sub` (adapted proof from
[Tau Ceti at 4deea3d](https://github.com/TauCetiProject/TauCeti/blob/4deea3d41f597524d7b6cdd6b61674423567a762/TauCeti/Probability/Martingale/OnCover/OperatorField.lean#L80)).
See Hytönen, van Neerven, Veraar and Weis, *Analysis in Banach Spaces I*, §3.1.
-/

public section

open MeasureTheory Order Finset

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] {m : MeasurableSpace Ω}
  {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι m} {k : ι} {d : ι → Ω → E}

/-- The interval sums are a martingale on a cover exactly when each summand after the
starting time is measurable when revealed, σ-integrable at every level and has relative
conditional mean zero at the immediately preceding level. -/
theorem martingaleOnCover_sum_Ioc_iff :
    MartingaleOnCover (fun n ω ↦ ∑ j ∈ Ioc k n, d j ω) ℱ μ ↔
      ∀ j, k < j → StronglyMeasurable[ℱ j] (d j) ∧ (∀ t, SigmaIntegrable (ℱ t) (d j) μ) ∧
        ∀ i, i ⋖ j → IsRelativeCondExp (ℱ.le i) μ (d j) 0 := by
  let := LinearLocallyFiniteOrder.succOrder ι
  let := LinearLocallyFiniteOrder.predOrder ι
  let f := fun n ω ↦ ∑ j ∈ Ioc k n, d j ω
  have jump {i j : ι} (hki : k ≤ i) (hij : i ⋖ j) : f j - f i = d j := by
    have hset : Ioc k j = insert j (Ioc k i) := by
      simpa only [succ_eq_of_covBy hij] using
        (insert_Ioc_right_eq_Ioc_succ_of_not_isMax hki hij.lt.not_isMax).symm
    funext ω
    simp [f, hset, hij.lt.not_ge]
  constructor
  · intro hf j hj
    rw [← jump (le_pred_of_lt hj) (pred_covBy_of_not_isMin hj.not_isMin)]
    refine ⟨(hf.stronglyAdapted j).sub ((hf.stronglyAdapted _).mono (ℱ.mono (pred_le j))),
      fun t ↦ (hf.sigmaIntegrable_of_linearOrder t j).sub (hf.sigmaIntegrable_of_linearOrder t _),
      fun i hij ↦ ?_⟩
    rw [pred_eq_of_covBy hij]
    exact hf.isRelativeCondExp_sub hij.le
  · intro hd
    refine MartingaleOnCover.of_succ_sub (fun n ↦ ?_) (fun t n _ ↦ ?_) fun i ↦ ?_
    · exact Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hd j (mem_Ioc.mp hj).1).1.mono (ℱ.mono (mem_Ioc.mp hj).2)
    · rw [← Finset.sum_fn]
      exact Finset.sum_induction _ (fun u ↦ SigmaIntegrable (ℱ t) u μ) (fun _ _ ↦ .add)
        (integrable_zero Ω E μ).sigmaIntegrable fun j hj ↦ (hd j (mem_Ioc.mp hj).1).2.1 t
    · by_cases hi : IsMax i
      · rw [succ_eq_iff_isMax.mpr hi, sub_self]
        exact isRelativeCondExp_zero
      rcases le_or_gt k i with hki | hik
      · have hij := covBy_succ_of_not_isMax hi
        rw [jump hki hij]
        exact (hd _ (hki.trans_lt hij.lt)).2.2 i hij
      · simp [Ioc_eq_empty_of_le (succ_le_of_lt hik), Ioc_eq_empty_of_le hik.le]

/-- An initial value can be added to the interval sums exactly when it is strongly
measurable and σ-integrable at every level and the summands satisfy the difference
criterion. On an interval starting at `k` it suffices to check the initial value at `k`. -/
theorem martingaleOnCover_add_sum_Ioc_iff {u : Ω → E} :
    MartingaleOnCover (fun n ω ↦ u ω + ∑ j ∈ Ioc k n, d j ω) ℱ μ ↔
      (∀ i, StronglyMeasurable[ℱ i] u) ∧ (∀ i, SigmaIntegrable (ℱ i) u μ) ∧
      ∀ j, k < j → StronglyMeasurable[ℱ j] (d j) ∧ (∀ t, SigmaIntegrable (ℱ t) (d j) μ) ∧
        ∀ i, i ⋖ j → IsRelativeCondExp (ℱ.le i) μ (d j) 0 := by
  rw [← martingaleOnCover_sum_Ioc_iff]
  constructor
  · intro hf
    have hu : MartingaleOnCover (fun _ ↦ u) ℱ μ := by
      simpa only [Ioc_eq_empty_of_le (min_le_right _ k), sum_empty, add_zero] using hf.min_const k
    refine ⟨hu.stronglyAdapted, fun i ↦ hu.sigmaIntegrable (i := i) le_rfl, ?_⟩
    simpa only [Pi.sub_def, add_sub_cancel_left] using hf.sub hu
  · rintro ⟨hm, hσ, hd⟩
    exact (martingaleOnCover_const_fun hm hσ).add hd

end TauCeti
