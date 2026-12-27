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

One plus the cover time of a nonempty target counts the positions of the path that are needed to
visit the target: `Finset.natCast_lt_coverTime_add_one_iff` shows that it exceeds `t` exactly when
the first `t` positions miss a target state. If the positions are independent, a union bound over
the missed states gives `Finset.measureReal_lt_coverTime_add_one_le`, the tail bound of the coupon
collector's problem with unequal probabilities.

Along a path, `Finset.isStoppingTime_coverTime` shows that the cover time is a stopping time, and
`Finset.exists_mem_coverTime_eq` that the cover time of a nonempty set is the first hitting time of
one of its states.
For `y ∈ B`, `Finset.toENNReal_coverTime_eq_add_indicator` writes the cover time of `B` as the
cover time `T` of `B.erase y` plus, if `y` is not visited by time `T`, the entrance time of `y` by
the path seen from time `T`; `Finset.pairwiseDisjoint_setOf_coverTime_erase_lt` shows that on each
path this happens for at most one `y ∈ B`, and `Finset.exists_coverTime_erase_lt_hittingAfter`
that it happens for exactly one when `B` has at least two states and is covered. At time `T` the
path is at a state of `B.erase y` (`Finset.apply_untopA_coverTime_mem`). If a path does not visit
`A` before time `n`, then `Finset.coverTime_eq_coverTime_shift_iterate_add` writes its cover time
of `A` as `n` plus the cover time of `A` by the path seen from time `n`. These are the pathwise
steps of Matthews' bounds.
From a fixed state `x`, `ProbabilityTheory.Kernel.meanCoverTime_dirac_insert_self` shows that
adding `x` to the target does not change the mean cover time.

The mean cover time `E_ν τ_cov^A` of a finite set `A` from an initial probability law `ν` satisfies
a triangle inequality (`ProbabilityTheory.Kernel.meanCoverTime_le_meanHittingTime_add`): for every
state `y` it is at most the mean time to hit `y` plus the mean cover time of `A` from `y`,

`E_ν τ_cov^A ≤ E_ν τ_y + E_y τ_cov^A`.

Indeed, for every path and every `n`, the cover time of `A` is at most `n` plus the cover time of
`A` by the path seen from time `n` (`Finset.coverTime_le_coverTime_shift_iterate_add`). When `n` is
the time of the first visit to `y`, the path seen from then on has, by the strong Markov property,
the law of the chain started at `y`.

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

/-- The cover time of a nonempty finite set is the first hitting time of one of its states, the
one visited last. -/
theorem exists_mem_coverTime_eq {A : Finset S} (hA : A.Nonempty) (ω : ℕ → S) :
    ∃ y ∈ A, coverTime A ω = Function.hittingAfter ω {y} 0 :=
  exists_mem_eq_sup A hA fun y => Function.hittingAfter ω {y} 0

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

/-- Counting visited times instead of the last of them: `t` is smaller than one plus the cover time
of a nonempty target exactly when the first `t` positions of the path miss some target state. -/
theorem natCast_lt_coverTime_add_one_iff {A : Finset S} (hA : A.Nonempty) {ω : ℕ → S} {t : ℕ} :
    (t : WithTop ℕ) < coverTime A ω + 1 ↔ ∃ y ∈ A, ∀ s < t, ω s ≠ y := by
  cases t with
  | zero => simpa using hA.exists_mem
  | succ t =>
    rw [Nat.cast_succ, WithTop.add_lt_add_iff_right WithTop.one_ne_top, ← not_le, coverTime_le_iff]
    push Not
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    rw [← not_le, Nat.cast_withTop, Function.hittingAfter_le_iff]
    simp

/-- **The union bound for the cover time by independent draws.** Let `J 0, J 1, …` be independent,
and suppose that each of them is equal to `y` with probability at least `p y`, for every state `y`
of a nonempty target `A`. Then one plus the cover time of `A` exceeds `t`, that is, the first `t`
draws miss some state of `A`, with probability at most `∑ y ∈ A, (1 - p y) ^ t`. -/
theorem measureReal_lt_coverTime_add_one_le [MeasurableSpace S] {A : Finset S} (hA : A.Nonempty)
    (hmeas : ∀ y ∈ A, MeasurableSet ({y} : Set S)) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {J : ℕ → Ω → S} (hJ : ∀ n, AEMeasurable (J n) P) (hindep : iIndepFun J P)
    {p : S → ℝ} (hp : ∀ n, ∀ y ∈ A, p y ≤ P.real (J n ⁻¹' {y})) (t : ℕ) :
    P.real {ω | (t : WithTop ℕ) < coverTime A (fun n ↦ J n ω) + 1} ≤ ∑ y ∈ A, (1 - p y) ^ t := by
  have := hindep.isProbabilityMeasure
  have hset : {ω | (t : WithTop ℕ) < coverTime A (fun n ↦ J n ω) + 1} =
      ⋃ y ∈ A, ⋂ s ∈ range t, J s ⁻¹' {y}ᶜ := by
    ext ω
    simp [natCast_lt_coverTime_add_one_iff hA]
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun y hy ↦ ?_)
  -- The draws miss `y` independently, each with probability at most `1 - p y`.
  have hmiss (s : ℕ) : P.real (J s ⁻¹' {y}ᶜ) ≤ 1 - p y := by
    rw [Set.preimage_compl,
      probReal_compl_eq_one_sub₀ ((hJ s).nullMeasurableSet_preimage (hmeas y hy))]
    exact sub_le_sub_left (hp s y hy) 1
  calc P.real (⋂ s ∈ range t, J s ⁻¹' {y}ᶜ) = ∏ s ∈ range t, P.real (J s ⁻¹' {y}ᶜ) := by
        simp only [measureReal_def]
        rw [hindep.meas_biInter fun s _ ↦ ⟨_, (hmeas y hy).compl, rfl⟩, ENNReal.toReal_prod]
    _ ≤ ∏ _s ∈ range t, (1 - p y) :=
        prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun s _ ↦ hmiss s
    _ = (1 - p y) ^ t := by rw [prod_const, card_range]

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

/-- For `y ∈ B`, the cover time of `B` equals the cover time `T` of `B.erase y` plus, if `y` is not
visited by time `T`, the entrance time of `y` by the path seen from time `T`. -/
theorem toENNReal_coverTime_eq_add_indicator [DecidableEq S] {B : Finset S} {y : S} (hy : y ∈ B)
    (ω : ℕ → S) :
    ENat.toENNReal (coverTime B ω) = ENat.toENNReal (coverTime (B.erase y) ω) +
      {w | coverTime (B.erase y) w < Function.hittingAfter w {y} 0}.indicator
        (fun w => ENat.toENNReal (Function.hittingAfter
          (stoppedValue (fun n => (shift S)^[n]) (coverTime (B.erase y)) w) {y} 0)) ω := by
  have hB : coverTime B ω =
      max (Function.hittingAfter ω {y} 0) (coverTime (B.erase y) ω) := by
    rw [← coverTime_insert, insert_erase hy]
  by_cases hlt : coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0
  · rw [Set.indicator_of_mem hlt, hB, max_eq_left hlt.le]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
    -- Since `y` is not visited before time `n`, its entrance time counts from time `n`.
    rw [stoppedValue_of_eq hn.symm,
      hittingAfter_eq_hittingAfter_shift_iterate_add (s := {y}) (x := ω) (m := 0) (n := n)
        (by rw [zero_add]; exact hn.trans_le hlt.le), ← hn, add_comm]
    exact ENat.toENNReal_add _ _
  · rw [Set.indicator_of_notMem hlt, add_zero, hB, max_eq_right (not_lt.mp hlt)]

/-- If a path visits every state of a nonempty finite set `A`, then its state at the cover time of
`A` lies in `A`. -/
theorem apply_untopA_coverTime_mem {A : Finset S} (hA : A.Nonempty) {ω : ℕ → S}
    (h : coverTime A ω ≠ ⊤) : ω (coverTime A ω).untopA ∈ A := by
  obtain ⟨y, hy, hyeq⟩ := exists_mem_coverTime_eq hA ω
  rw [hyeq] at h ⊢
  rwa [Set.mem_singleton_iff.mp (Function.hittingAfter_mem_of_ne_top h)]

/-- If a path visits every state of a finite set `B` with at least two states, then some state
`y ∈ B`, the last one visited, is still unvisited when the other states of `B` have all been
visited. -/
theorem exists_coverTime_erase_lt_hittingAfter [DecidableEq S] {B : Finset S} (hB : 1 < #B)
    {ω : ℕ → S} (h : coverTime B ω ≠ ⊤) :
    ∃ y ∈ B, coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0 := by
  obtain ⟨y, hy, hyeq⟩ := exists_mem_coverTime_eq (A := B) (card_pos.mp (by omega)) ω
  have hne : Function.hittingAfter ω {y} 0 ≠ ⊤ := hyeq ▸ h
  -- Distinct states are first visited at distinct times, so every other state of `B` is visited
  -- strictly before `y`.
  have hlt : ∀ z ∈ B.erase y,
      Function.hittingAfter ω {z} 0 < Function.hittingAfter ω {y} 0 := by
    intro z hz
    obtain ⟨hzy, hz⟩ := mem_erase.mp hz
    refine lt_of_le_of_ne (hyeq ▸ hittingAfter_le_coverTime hz ω) fun heq => hzy ?_
    have hz' := Function.hittingAfter_mem_of_ne_top (heq ▸ hne)
    rw [heq] at hz'
    exact (Set.mem_singleton_iff.mp hz').symm.trans
      (Set.mem_singleton_iff.mp (Function.hittingAfter_mem_of_ne_top hne))
  obtain ⟨z, hz⟩ : (B.erase y).Nonempty := by
    rw [← card_pos, card_erase_of_mem hy]
    omega
  refine ⟨y, hy, ?_⟩
  rw [coverTime_eq_sup, Finset.sup_lt_iff (bot_le.trans_lt (hlt z hz))]
  exact hlt

/-- A path covers `A` at the latest when the path seen from time `n` does: the cover time of `A` is
at most `n` plus the cover time of `A` by the path seen from time `n`. -/
theorem coverTime_le_coverTime_shift_iterate_add (A : Finset S) (ω : ℕ → S) (n : ℕ) :
    coverTime A ω ≤ coverTime A ((shift S)^[n] ω) + n := by
  refine coverTime_le_iff.mpr fun z hz => ?_
  calc Function.hittingAfter ω {z} 0 ≤ Function.hittingAfter ω {z} n :=
        Function.hittingAfter_start_monotone ω {z} n.zero_le
    _ = Function.hittingAfter ((shift S)^[n] ω) {z} 0 + n := by
        rw [← hittingAfter_coord_add, zero_add]
    _ ≤ coverTime A ((shift S)^[n] ω) + n := by
        gcongr
        exact hittingAfter_le_coverTime hz _

/-- If a path does not visit a nonempty finite set `A` before time `n`, then its cover time of `A`
is the cover time of `A` by the path seen from time `n`, plus `n`. -/
theorem coverTime_eq_coverTime_shift_iterate_add {A : Finset S} (hA : A.Nonempty) {ω : ℕ → S}
    {n : ℕ} (hn : (n : WithTop ℕ) ≤ Function.hittingAfter ω (A : Set S) 0) :
    coverTime A ω = coverTime A ((shift S)^[n] ω) + n := by
  refine le_antisymm (coverTime_le_coverTime_shift_iterate_add A ω n) ?_
  obtain ⟨z, hz, hzeq⟩ := exists_mem_coverTime_eq hA ((shift S)^[n] ω)
  rw [hzeq, ← hittingAfter_eq_hittingAfter_shift_iterate_add (s := {z}) (x := ω) (m := 0)
    (n := n) (by
      rw [zero_add]
      exact hn.trans (Function.hittingAfter_set_antitone ω 0 (Set.singleton_subset_iff.mpr hz)))]
  exact hittingAfter_le_coverTime hz ω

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

/-- The event that a measurable singleton `{y}` is not yet visited when the measurable singletons
of `A` are all visited is measurable. -/
theorem measurableSet_setOf_coverTime_lt_hittingAfter [MeasurableSpace S] {A : Finset S}
    (hA : ∀ z ∈ A, MeasurableSet ({z} : Set S)) {y : S} (hy : MeasurableSet ({y} : Set S)) :
    MeasurableSet {ω | coverTime A ω < Function.hittingAfter ω {y} 0} :=
  (isStoppingTime_coverTime A hA).measurableSpace_le _
    (measurableSet_coverTime_lt_hittingAfter hA hy)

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

/-- **The triangle inequality for mean cover times.** From any initial probability law, the mean
time to cover a finite set `A` is at most the mean time to hit a state `y` plus the mean time to
cover `A` from `y`. For `A = {z}` this is the triangle inequality `E_ν τ_z ≤ E_ν τ_y + E_y τ_z` for
mean hitting times. -/
theorem meanCoverTime_le_meanHittingTime_add [IsProbabilityMeasure ν] {A : Finset S}
    (hA : ∀ z ∈ A, MeasurableSet ({z} : Set S)) {y : S} (hy : MeasurableSet ({y} : Set S)) :
    κ.meanCoverTime ν A ≤ κ.meanHittingTime ν {y} + κ.meanCoverTime (Measure.dirac y) A := by
  set τ : (ℕ → S) → WithTop ℕ := fun ω => Function.hittingAfter ω {y} 0
  set θ := stoppedValue (fun n => (shift S)^[n]) τ
  have hτ : Measurable τ := measurable_hittingAfter_coord hy 0
  have hθ : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hτ
  have hτm : Measurable fun ω => ENat.toENNReal (τ ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp hτ
  have hg : Measurable fun ω : ℕ → S => ENat.toENNReal (coverTime A ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp (measurable_coverTime hA)
  -- At time `τ` the chain is at `y`, so its path from then on is that of the chain from `y`.
  have hfuture : ∫⁻ ω in {ω | τ ω ≠ ⊤}, ENat.toENNReal (coverTime A (θ ω)) ∂markovChainLaw ν κ ≤
      κ.meanCoverTime (Measure.dirac y) A := by
    have hlaw := Measure.markovChainLaw_restrict_map_successiveVisit_eq_smul ν κ hy 0
    simp only [successiveVisit_zero] at hlaw
    rw [← MeasureTheory.lintegral_map hg hθ, hlaw, lintegral_smul_measure, smul_eq_mul,
      meanCoverTime_def]
    exact mul_le_of_le_one_left' prob_le_one
  calc κ.meanCoverTime ν A
      ≤ ∫⁻ ω, ENat.toENNReal (τ ω) + {ω | τ ω ≠ ⊤}.indicator
          (fun ω => ENat.toENNReal (coverTime A (θ ω))) ω ∂markovChainLaw ν κ := by
        rw [meanCoverTime_def]
        refine lintegral_mono fun ω => ?_
        rcases eq_or_ne (τ ω) ⊤ with h | h
        · rw [ENat.toENNReal_eq_top.2 h, top_add]
          exact le_top
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
        have hθω : θ ω = (shift S)^[n] ω := stoppedValue_of_eq hn.symm
        rw [Set.indicator_of_mem h, hθω, ← hn, add_comm]
        exact (ENat.toENNReal_mono (coverTime_le_coverTime_shift_iterate_add A ω n)).trans_eq
          (ENat.toENNReal_add _ _)
    _ ≤ κ.meanHittingTime ν {y} + κ.meanCoverTime (Measure.dirac y) A := by
        rw [lintegral_add_left hτm,
          lintegral_indicator (measurableSet_hittingAfter_coord_ne_top hy 0), ← meanHittingTime_def]
        gcongr

end ProbabilityTheory.Kernel
