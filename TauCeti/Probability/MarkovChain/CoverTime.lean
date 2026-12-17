/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Order.Lattice
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Cover times of a Markov chain

The `Finset.coverTime` of a finite set along a path is the supremum of
its singleton `hittingAfter` times, counting time zero. The
`ProbabilityTheory.Kernel.meanCoverTime` is its extended nonnegative expectation
under `TauCeti.Probability.markovChainLaw`. In particular,
`ProbabilityTheory.Kernel.meanHittingTime_le_meanCoverTime` bounds the mean time to
hit a target state by the mean time to cover the target set.

Along a path, `Finset.isStoppingTime_coverTime` shows that the cover time is a stopping time.
For `y ∈ B`, `Finset.toENNReal_coverTime_eq_add_indicator` writes the cover time of `B` as the
cover time `T` of `B.erase y` plus, if `y` is not visited by time `T`, the entrance time of `y` by
the path seen from time `T`; `Finset.pairwiseDisjoint_setOf_coverTime_erase_lt` shows that on each
path this happens for at most one `y ∈ B`, and `Finset.exists_coverTime_erase_lt_hittingAfter`
that it happens for exactly one when `B` is covered and the path does not start in `B`. The state
at the cover time of a nonempty set lies in it (`Finset.apply_coverTime_mem`), and seen from a
time no later than its entrance into `A`, the path covers `A` no later
(`Finset.coverTime_shift_iterate_le`). These are the pathwise steps of Matthews' bounds.
From a fixed state `x`, `ProbabilityTheory.Kernel.meanCoverTime_dirac_insert_self` shows that
adding `x` to the target does not change the mean cover time.

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., §11.1.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Finset

variable {S : Type*}

/-- The time by which the path `ω` has visited every state in `A`, counting time zero.
It is zero for the empty set and infinite if any state of `A` is never visited. -/
noncomputable def coverTime (A : Finset S) (ω : ℕ → S) : WithTop ℕ :=
  A.sup fun y => Function.hittingAfter ω {y} 0

/-- The `coverTime` is the finite supremum of singleton hitting times. -/
theorem coverTime_eq_sup (A : Finset S) (ω : ℕ → S) :
    coverTime A ω = A.sup fun y => Function.hittingAfter ω {y} 0 :=
  (rfl)

/-- The `coverTime` of the empty set is zero along every path. -/
@[simp] theorem coverTime_empty (ω : ℕ → S) : coverTime ∅ ω = 0 := by
  rw [coverTime_eq_sup, Finset.sup_empty, bot_eq_zero]

/-- Covering a singleton takes exactly the first hitting time of its state. -/
@[simp] theorem coverTime_singleton (y : S) (ω : ℕ → S) :
    coverTime {y} ω = Function.hittingAfter ω {y} 0 := by
  rw [coverTime_eq_sup, Finset.sup_singleton]

/-- Covering an enlarged target takes the maximum of the old cover time and the
first hitting time of the inserted state. -/
@[simp] theorem coverTime_insert [DecidableEq S] (A : Finset S) (y : S) (ω : ℕ → S) :
    coverTime (insert y A) ω =
      max (Function.hittingAfter ω {y} 0) (coverTime A ω) := by
  simp only [coverTime_eq_sup, Finset.sup_insert]

/-- A path covers the target by a given time exactly when it hits each target state by then. -/
@[simp] theorem coverTime_le_iff {A : Finset S} {ω : ℕ → S} {t : WithTop ℕ} :
    coverTime A ω ≤ t ↔
      ∀ y ∈ A, Function.hittingAfter ω {y} 0 ≤ t := by
  rw [coverTime_eq_sup, Finset.sup_le_iff]

/-- The cover time is infinite exactly when the path never visits some target state. -/
@[simp] theorem coverTime_eq_top_iff {A : Finset S} {ω : ℕ → S} :
    coverTime A ω = ⊤ ↔ ∃ y ∈ A, ∀ n, ω n ≠ y := by
  rw [coverTime_eq_sup, Finset.sup_eq_top_iff]
  simp only [Function.hittingAfter_eq_top_iff, zero_le, true_implies, Set.mem_singleton_iff]

/-- The cover time is finite exactly when the path visits every target state. -/
@[simp] theorem coverTime_lt_top_iff {A : Finset S} {ω : ℕ → S} :
    coverTime A ω < ⊤ ↔ ∀ y ∈ A, ∃ n, ω n = y := by
  rw [lt_top_iff_ne_top, ne_eq, coverTime_eq_top_iff]
  push Not
  rfl

/-- The cover time is measurable if each singleton in the target is measurable. -/
theorem measurable_coverTime [MeasurableSpace S] {A : Finset S}
    (hA : ∀ y ∈ A, MeasurableSet ({y} : Set S)) : Measurable (coverTime A) := by
  rw [funext (coverTime_eq_sup A)]
  exact A.measurable_sup_apply fun y hy => measurable_hittingAfter_coord (hA y hy) 0

/-- Enlarging the target set cannot decrease the `coverTime` along a fixed path. -/
theorem coverTime_mono {A B : Finset S} (hAB : A ⊆ B) (ω : ℕ → S) :
    coverTime A ω ≤ coverTime B ω := by
  rw [coverTime_eq_sup, coverTime_eq_sup]
  exact Finset.sup_mono hAB

/-- Every state `y ∈ A` is first hit no later than the `coverTime` of `A`. -/
theorem hittingAfter_le_coverTime {A : Finset S} {y : S} (hy : y ∈ A) (ω : ℕ → S) :
    Function.hittingAfter ω {y} 0 ≤ coverTime A ω :=
  coverTime_le_iff.mp le_rfl y hy

/-- At its first visit to `z`, at a finite time `n`, the path is at `z`. -/
private theorem apply_eq_of_hittingAfter_eq {ω : ℕ → S} {z : S} {n : ℕ}
    (h : Function.hittingAfter ω {z} 0 = n) : ω n = z := by
  have hmem := Function.hittingAfter_mem_of_ne_top (h.trans_ne WithTop.coe_ne_top)
  simpa only [h, Nat.cast_withTop, WithTop.untopA, WithTop.untopD_coe, Set.mem_singleton_iff]
    using hmem

/-- At the cover time of a nonempty set, the path is in that set: it is at the state of the set
that it visits last. -/
theorem apply_coverTime_mem {B : Finset S} (hB : B.Nonempty) {ω : ℕ → S} {n : ℕ}
    (h : coverTime B ω = n) : ω n ∈ B := by
  obtain ⟨z, hz, hsup⟩ := B.exists_mem_eq_sup hB fun y => Function.hittingAfter ω {y} 0
  rw [← coverTime_eq_sup, h] at hsup
  rwa [apply_eq_of_hittingAfter_eq hsup.symm]

/-- For `y ∈ B`, the cover time of `B` is the cover time `T` of `B.erase y`, plus, on the event
that `y` is not visited by time `T`, the entrance time of `y` by the path seen from time `T`. -/
theorem toENNReal_coverTime_eq_add_indicator [DecidableEq S] {B : Finset S} {y : S}
    (hy : y ∈ B) (ω : ℕ → S) :
    ENat.toENNReal (coverTime B ω) = ENat.toENNReal (coverTime (B.erase y) ω) +
      {w | coverTime (B.erase y) w < Function.hittingAfter w {y} 0}.indicator
        (fun w => ENat.toENNReal (Function.hittingAfter
          (stoppedValue (fun n => (shift S)^[n]) (coverTime (B.erase y)) w) {y} 0)) ω := by
  have hB : coverTime B ω = max (Function.hittingAfter ω {y} 0) (coverTime (B.erase y) ω) := by
    rw [← coverTime_insert, insert_erase hy]
  by_cases hlt : coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
    -- Since `y` is not visited before time `n`, its entrance time is `n` plus that of the path
    -- seen from time `n`.
    have hshift := hittingAfter_coord_add {y} 0 n ω
    rw [zero_add, Function.hittingAfter_eq_of_le_hittingAfter (Nat.zero_le n) (hn ▸ hlt.le)]
      at hshift
    rw [Set.indicator_of_mem hlt, hB, max_eq_left hlt.le, stoppedValue_of_eq hn.symm, ← hn,
      hshift, add_comm]
    exact ENat.toENNReal_add _ _
  · rw [Set.indicator_of_notMem hlt, add_zero, hB, max_eq_right (not_lt.mp hlt)]

/-- On each path, at most one state `y ∈ B` is still unvisited when the other states of `B`
have all been visited: the events `{coverTime (B.erase y) < τ_y}`, `y ∈ B`, are pairwise
disjoint. -/
theorem pairwiseDisjoint_setOf_coverTime_erase_lt [DecidableEq S] (B : Finset S) :
    (B : Set S).PairwiseDisjoint fun y =>
      {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} := by
  intro y hy z hz hyz
  refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
  rw [Set.mem_ofPred_eq] at h1 h2
  have hzy := hittingAfter_le_coverTime (mem_erase.mpr ⟨Ne.symm hyz, hz⟩) ω
  have hyz' := hittingAfter_le_coverTime (mem_erase.mpr ⟨hyz, hy⟩) ω
  exact lt_irrefl _ (((hzy.trans_lt h1).trans_le hyz').trans h2)

/-- If a path covers a nonempty set `B` but does not start in `B`, then some `y ∈ B` is still
unvisited when the other states of `B` have all been visited: the state of `B` visited last. -/
theorem exists_coverTime_erase_lt_hittingAfter [DecidableEq S] {B : Finset S} (hB : B.Nonempty)
    {ω : ℕ → S} (h0 : ω 0 ∉ B) (hfin : coverTime B ω ≠ ⊤) :
    ∃ y ∈ B, coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0 := by
  obtain ⟨y, hy, hsup⟩ := B.exists_mem_eq_sup hB fun y => Function.hittingAfter ω {y} 0
  rw [← coverTime_eq_sup] at hsup
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hyn : ω n = y := apply_eq_of_hittingAfter_eq (hsup.symm.trans hn.symm)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact h0 (hyn ▸ hy)
  refine ⟨y, hy, ?_⟩
  rw [← hsup, ← hn, coverTime_eq_sup, Finset.sup_lt_iff
    (by rw [← WithTop.coe_bot, WithTop.coe_lt_coe]; exact bot_lt_iff_ne_bot.mpr hn0)]
  intro z hz
  refine lt_of_le_of_ne (hn ▸ hittingAfter_le_coverTime (mem_of_mem_erase hz) ω) fun hzn => ?_
  exact ne_of_mem_erase hz ((apply_eq_of_hittingAfter_eq hzn).symm.trans hyn)

/-- Seen from a time `n` no later than its entrance into `A`, the path covers `A` no later than
it does itself. -/
theorem coverTime_shift_iterate_le {A : Finset S} {ω : ℕ → S} {n : ℕ}
    (h : (n : WithTop ℕ) ≤ Function.hittingAfter ω (A : Set S) 0) :
    coverTime A ((shift S)^[n] ω) ≤ coverTime A ω := by
  refine coverTime_le_iff.mpr fun z hz => ?_
  have hz' : (n : WithTop ℕ) ≤ Function.hittingAfter ω {z} 0 :=
    h.trans (Function.hittingAfter_set_antitone ω 0 (Set.singleton_subset_iff.mpr hz))
  have hshift := hittingAfter_coord_add {z} 0 n ω
  rw [zero_add, Function.hittingAfter_eq_of_le_hittingAfter (Nat.zero_le n) hz'] at hshift
  exact le_self_add.trans (hshift.symm.trans_le (hittingAfter_le_coverTime hz ω))

/-- The cover time of a finite set of measurable singletons is a stopping time of the natural
filtration of the path. -/
theorem isStoppingTime_coverTime [MeasurableSpace S] (A : Finset S)
    (hA : ∀ y ∈ A, MeasurableSet ({y} : Set S)) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) (coverTime A) := by
  rw [funext (coverTime_eq_sup A)]
  exact A.isStoppingTime_sup fun y hy =>
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (hA y hy)

/-- The event that a measurable singleton `{y}` is not yet visited when `A` is covered belongs to
the σ-algebra of the cover time of `A`. -/
theorem measurableSet_coverTime_lt_hittingAfter [MeasurableSpace S] {A : Finset S}
    (hA : ∀ z ∈ A, MeasurableSet ({z} : Set S)) {y : S} (hy : MeasurableSet ({y} : Set S)) :
    MeasurableSet[(isStoppingTime_coverTime A hA).measurableSpace]
      {ω | coverTime A ω < Function.hittingAfter ω {y} 0} := by
  simpa only [Set.compl_ofPred, not_le] using (IsStoppingTime.measurableSet_stopping_time_le
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter hy) (isStoppingTime_coverTime A hA)).compl

end Finset

namespace ProbabilityTheory.Kernel

open Finset

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
  {ν : Measure S}

/-- The expected `coverTime` of `A` for the chain with transition kernel `κ`
and initial law `ν`, allowing an infinite expectation. -/
noncomputable def meanCoverTime (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) (A : Finset S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (coverTime A ω) ∂markovChainLaw ν κ

/-- `meanCoverTime` is the lower integral of the converted pathwise `coverTime`. -/
theorem meanCoverTime_def (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) (A : Finset S) :
    κ.meanCoverTime ν A = ∫⁻ ω, ENat.toENNReal (coverTime A ω) ∂markovChainLaw ν κ :=
  (rfl)

/-- The `meanCoverTime` of the empty set is zero for every initial law and Markov kernel. -/
@[simp] theorem meanCoverTime_empty : κ.meanCoverTime ν ∅ = 0 := by
  have hzero : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero
  simp only [meanCoverTime_def, coverTime_empty, hzero, lintegral_zero]

/-- The `meanCoverTime` of a singleton equals the `meanHittingTime` of that state. -/
@[simp] theorem meanCoverTime_singleton (y : S) :
    κ.meanCoverTime ν {y} = κ.meanHittingTime ν {y} := by
  simp only [meanCoverTime_def, coverTime_singleton, meanHittingTime_def]

/-- Enlarging the target set cannot decrease the mean cover time. -/
theorem meanCoverTime_mono {A B : Finset S} (hAB : A ⊆ B) :
    κ.meanCoverTime ν A ≤ κ.meanCoverTime ν B := by
  simp only [meanCoverTime_def]
  exact lintegral_mono fun ω => ENat.toENNReal_mono (coverTime_mono hAB ω)

/-- The mean time to hit a target state is bounded by the mean time to cover the target. -/
theorem meanHittingTime_le_meanCoverTime {A : Finset S} {y : S} (hy : y ∈ A) :
    κ.meanHittingTime ν {y} ≤ κ.meanCoverTime ν A := by
  rw [meanHittingTime_def, meanCoverTime_def]
  exact lintegral_mono fun ω => ENat.toENNReal_mono (hittingAfter_le_coverTime hy ω)

/-- From a fixed state `x` with a measurable singleton `{x}`, covering `insert x A` takes as long
as covering `A`. -/
@[simp] theorem meanCoverTime_dirac_insert_self [DecidableEq S] {x : S}
    (hx : MeasurableSet ({x} : Set S)) (A : Finset S) :
    κ.meanCoverTime (Measure.dirac x) (insert x A) = κ.meanCoverTime (Measure.dirac x) A := by
  rw [meanCoverTime_def, meanCoverTime_def]
  refine lintegral_congr_ae
    ((markovChainLaw_dirac_ae_apply_zero_mem_iff (κ := κ) hx x).mono fun ω hω => ?_)
  simp only [Set.mem_singleton_iff, iff_true] at hω
  have hx : Function.hittingAfter ω {x} 0 ≤ coverTime A ω :=
    (Function.hittingAfter_le_of_mem le_rfl (Set.mem_singleton_iff.mpr hω)).trans
      (by exact_mod_cast zero_le)
  simp only [coverTime_insert, max_eq_right hx]

end ProbabilityTheory.Kernel
