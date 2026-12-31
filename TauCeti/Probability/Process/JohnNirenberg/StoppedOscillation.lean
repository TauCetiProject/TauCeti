/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Order.SuccPred.Int
import TauCeti.MeasureTheory.Function.LpSeminorm.GeometricTail
import TauCeti.Probability.Process.Adapted
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Stopped oscillation bounds and their geometric tails

Let `f : ℤ → Ω → E` be strongly adapted to a filtration `ℱ` indexed by `ℤ`. For a time `k`, the
*running oscillation after `k`* is `⨆ n ≥ k, ‖fₙ - fₖ₋₁‖`: it measures how far the sequence moves
from the last value `fₖ₋₁` known before time `k`.

`TauCeti.StoppedOscillationBound μ ℱ f a η` says that the oscillation from time `k` stopped at an
arbitrary stopping time `τ ≥ k` exceeds the height `a` on at most the fraction `η` of every
`ℱₖ`-measurable set. Only finite values of `τ` count. The bound is unfolded by
`TauCeti.stoppedOscillationBound_def` and applied to a given stopping time by
`TauCeti.StoppedOscillationBound.measure_inter_le`. Testing with the first time the oscillation
exceeds `a`, this is equivalent to the same bound for the running oscillation itself
(`TauCeti.stoppedOscillationBound_iff`). A bound at deterministic times `n ≥ k` alone gives the
stopped bound at double the height and fraction
(`TauCeti.stoppedOscillationBound_two_mul_of_measure_inter_lt_le`): above height `2a` at the
stopping time `j`, the oscillation exceeds `a` either at a later deterministic time `L` or from
`j` to `L`, and the second event is controlled on the `ℱⱼ`-measurable stopping sets.

Successive crossings turn such a bound into recursive decay of the running oscillation
(`TauCeti.StoppedOscillationBound.measure_inter_add_lt_iSup_le`): on `A ∈ ℱₖ`,

`μ (A ∩ {t + a < ⨆ n ≥ k, ‖fₙ - fₖ₋₁‖}) ≤ η μ (A ∩ {t < ⨆ n ≥ k, ‖fₙ - fₖ₋₁‖})`

for every level `t`. Indeed, split according to the first time `j` the oscillation exceeds `t`.
Before `j` the oscillation stays below `t`, so exceeding `t + a` afterwards forces the oscillation
restarted at `j` to exceed `a`. The bound applies to each crossing set, which lies in `ℱⱼ`.
Combined with `TauCeti.eLpNorm_le_of_measure_lt_add_le`, this bounds every moment of the running
oscillation on `A` by `a (1 - η^(1/p))⁻¹ μ(A)^(1/p)`
(`TauCeti.StoppedOscillationBound.eLpNorm_restrict_iSup_le`). This is the recursive half of the
John–Nirenberg inequality for adapted sequences, in which a bound on stopped moments of the
oscillation produces the stopped bound by Markov's inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Section 3.2.d, pp. 187–191.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} [SeminormedAddCommGroup E] {μ : Measure Ω}
  {F : Filtration ℤ m} {f : ℤ → Ω → E} {a : ℝ≥0} {η : ℝ≥0∞}

/-- A distributional bound on the oscillation of `f`, tested at arbitrary stopping times. For every
time `k`, every `ℱₖ`-measurable set `A` and every stopping time `τ ≥ k` on `A`, the stopped
oscillation `‖f_τ - fₖ₋₁‖` exceeds `a` on at most the fraction `η` of `A`. Only finite values of
the stopping time count. -/
def StoppedOscillationBound (μ : Measure Ω) (F : Filtration ℤ m) (f : ℤ → Ω → E) (a : ℝ≥0)
    (η : ℝ≥0∞) : Prop :=
  ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → ∀ τ : Ω → WithTop ℤ, IsStoppingTime F τ →
    (∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) →
    μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ (a : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}) ≤ η * μ A

/-- Unfolding of `TauCeti.StoppedOscillationBound`, for proving the bound directly from its
stopped-tail estimate. -/
theorem stoppedOscillationBound_def : StoppedOscillationBound μ F f a η ↔
    ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → ∀ τ : Ω → WithTop ℤ, IsStoppingTime F τ →
      (∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) →
      μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ (a : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}) ≤ η * μ A :=
  Iff.rfl

/-- Apply a stopped oscillation bound at a time `k`, a set `A ∈ ℱₖ` and a stopping time `τ ≥ k`
on `A`: the oscillation stopped at `τ` exceeds `a` on at most the fraction `η` of `A`. -/
theorem StoppedOscillationBound.measure_inter_le (h : StoppedOscillationBound μ F f a η)
    {k : ℤ} {A : Set Ω} (hA : MeasurableSet[F k] A) {τ : Ω → WithTop ℤ} (hτ : IsStoppingTime F τ)
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) :
    μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ (a : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}) ≤ η * μ A :=
  h k A hA τ hτ hk

/-- The first time after `k` at which the oscillation `‖fₙ - fₖ₋₁‖` exceeds `t` is a stopping
time. -/
private theorem isStoppingTime_firstCrossing (hf : StronglyAdapted F f) (k : ℤ) (t : ℝ≥0∞) :
    IsStoppingTime F
      (fun ω ↦ Function.hittingAfter (fun n ↦ ‖f n ω - f (k - 1) ω‖ₑ) (Ioi t) k) :=
  isStoppingTime_hittingAfter_of_measurableSet fun n hn ↦
    measurableSet_lt measurable_const (hf.measurable_eNorm_sub_of_le le_rfl (by omega))

/-- Where the running oscillation after `k` exceeds `t`, the first time after `k` at which the
oscillation `‖fₙ - fₖ₋₁‖` exceeds `t` is finite. -/
private theorem exists_firstCrossing_eq {k : ℤ} {t : ℝ≥0∞} {ω : Ω}
    (h : t < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ) :
    ∃ j : ℤ, Function.hittingAfter (fun n ↦ ‖f n ω - f (k - 1) ω‖ₑ) (Ioi t) k = j := by
  simp only [lt_iSup_iff, exists_prop] at h
  obtain ⟨n, hkn, hn⟩ := h
  have hne : Function.hittingAfter (fun n ↦ ‖f n ω - f (k - 1) ω‖ₑ) (Ioi t) k ≠ ⊤ := fun htop ↦
    Function.hittingAfter_eq_top_iff.1 htop n hkn hn
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 hne
  exact ⟨j, hj.symm⟩

/-- The first time after `k` at which the oscillation `‖fₙ - fₖ₋₁‖` exceeds `t` is `j` exactly
when the oscillation exceeds `t` at `j ≥ k` and at no time in `[k, j)`. -/
private theorem firstCrossing_eq_iff {k j : ℤ} {t : ℝ≥0∞} {ω : Ω} :
    Function.hittingAfter (fun n ↦ ‖f n ω - f (k - 1) ω‖ₑ) (Ioi t) k = j ↔
      k ≤ j ∧ t < ‖f j ω - f (k - 1) ω‖ₑ ∧ ∀ i ∈ Ico k j, ¬t < ‖f i ω - f (k - 1) ω‖ₑ :=
  Function.hittingAfter_eq_iff

/-- A stopped oscillation bound controls the running oscillation itself: test it with the first
time the oscillation exceeds `a`. -/
theorem StoppedOscillationBound.measure_inter_lt_iSup_le (hf : StronglyAdapted F f)
    (h : StoppedOscillationBound μ F f a η) {k : ℤ} {A : Set Ω} (hA : MeasurableSet[F k] A) :
    μ (A ∩ {ω | (a : ℝ≥0∞) < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ}) ≤ η * μ A := by
  refine le_trans (measure_mono ?_) (h.measure_inter_le hA (isStoppingTime_firstCrossing hf k a)
    fun ω _ ↦ Function.start_le_hittingAfter _ _ _)
  rintro ω ⟨hωA, hω⟩
  obtain ⟨j, hj⟩ := exists_firstCrossing_eq hω
  exact ⟨hωA, j, hj, (firstCrossing_eq_iff.1 hj).2.1⟩

/-- The running-oscillation bound implies the stopped oscillation bound, since the stopped
oscillation is one of the values over which the running oscillation is a supremum. -/
theorem stoppedOscillationBound_of_measure_inter_lt_iSup_le
    (h : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A →
      μ (A ∩ {ω | (a : ℝ≥0∞) < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ}) ≤ η * μ A) :
    StoppedOscillationBound μ F f a η := by
  refine stoppedOscillationBound_def.2 fun k A hA τ _ hk ↦ ?_
  refine le_trans (measure_mono ?_) (h k A hA)
  rintro ω ⟨hωA, j, hj, hlt⟩
  have hkj : k ≤ j := by simpa [hj] using hk ω hωA
  exact ⟨hωA, lt_of_lt_of_le hlt (le_iSup₂_of_le j hkj le_rfl)⟩

/-- For a strongly adapted sequence, a stopped oscillation bound is equivalent to the same bound
for the running oscillation `⨆ n ≥ k, ‖fₙ - fₖ₋₁‖`. -/
theorem stoppedOscillationBound_iff (hf : StronglyAdapted F f) :
    StoppedOscillationBound μ F f a η ↔ ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A →
      μ (A ∩ {ω | (a : ℝ≥0∞) < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ}) ≤ η * μ A :=
  ⟨fun h _ _ hA ↦ h.measure_inter_lt_iSup_le hf hA,
    stoppedOscillationBound_of_measure_inter_lt_iSup_le⟩

/-- The part of `A` where the oscillation `‖fₙ - fₖ₋₁‖` first exceeds the level `t` at time `j`:
the fibre over `j` of the first time after `k` at which the oscillation exceeds `t`. -/
private def firstCrossing (f : ℤ → Ω → E) (k : ℤ) (t : ℝ≥0∞) (A : Set Ω) (j : ℤ) : Set Ω :=
  A ∩ {ω | Function.hittingAfter (fun n ↦ ‖f n ω - f (k - 1) ω‖ₑ) (Ioi t) k = j}

private theorem measurableSet_firstCrossing (hf : StronglyAdapted F f) {k : ℤ} {A : Set Ω}
    (hA : MeasurableSet[F k] A) (t : ℝ≥0∞) (j : ℤ) :
    MeasurableSet[F j] (firstCrossing f k t A j) := by
  by_cases hkj : k ≤ j
  · exact (F.mono hkj _ hA).inter ((isStoppingTime_firstCrossing hf k t).measurableSet_eq j)
  · have hB : firstCrossing f k t A j = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ hkj (firstCrossing_eq_iff.1 hω.2).1
    simp [hB]

private theorem pairwise_disjoint_firstCrossing (k : ℤ) (t : ℝ≥0∞) (A : Set Ω) :
    Pairwise (Function.onFun Disjoint (firstCrossing f k t A)) := fun _ _ hij ↦
  disjoint_left.2 fun _ hi hj ↦ hij (WithTop.coe_injective (hi.2.symm.trans hj.2))

/-- The first-crossing sets exhaust the part of `A` where the running oscillation exceeds `t`. -/
private theorem iUnion_firstCrossing (k : ℤ) (t : ℝ≥0∞) (A : Set Ω) :
    ⋃ j, firstCrossing f k t A j = A ∩ {ω | t < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ} := by
  simp only [firstCrossing, ← inter_iUnion]
  congr 1
  ext ω
  simp only [mem_iUnion, mem_ofPred_eq]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, exists_firstCrossing_eq⟩
  obtain ⟨hkj, hjt, -⟩ := firstCrossing_eq_iff.1 hj
  exact lt_of_lt_of_le hjt (le_iSup₂_of_le j hkj le_rfl)

/-- After the first crossing of `t` at time `j`, exceeding `t + a` forces the oscillation
restarted at `j` above `a`. -/
private theorem firstCrossing_inter_subset (k : ℤ) (t : ℝ≥0∞) (A : Set Ω) (j : ℤ) :
    firstCrossing f k t A j ∩ {ω | t + a < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ} ⊆
      firstCrossing f k t A j ∩ {ω | (a : ℝ≥0∞) < ⨆ n ≥ j, ‖f n ω - f (j - 1) ω‖ₑ} := by
  rintro ω ⟨hωB, hω⟩
  refine ⟨hωB, ?_⟩
  obtain ⟨hkj, -, hbefore⟩ := firstCrossing_eq_iff.1 hωB.2
  simp only [mem_ofPred_eq, lt_iSup_iff, exists_prop] at hω ⊢
  obtain ⟨n, hkn, hn⟩ := hω
  have hjn : j ≤ n := not_lt.1 fun hnj ↦
    hbefore n ⟨hkn, hnj⟩ (lt_of_le_of_lt le_self_add hn)
  have hprev : ‖f (j - 1) ω - f (k - 1) ω‖ₑ ≤ t := by
    rcases hkj.eq_or_lt with rfl | hlt
    · simp
    · exact not_lt.1 (hbefore (j - 1) ⟨by omega, by omega⟩)
  have htri : ‖f n ω - f (k - 1) ω‖ₑ ≤ ‖f n ω - f (j - 1) ω‖ₑ + ‖f (j - 1) ω - f (k - 1) ω‖ₑ := by
    simpa only [sub_add_sub_cancel] using
      eNorm_add_le (f n ω - f (j - 1) ω) (f (j - 1) ω - f (k - 1) ω)
  refine ⟨n, hjn, lt_of_not_ge fun hle ↦ ?_⟩
  have := hn.trans_le (htri.trans (add_le_add hle hprev))
  rw [add_comm] at this
  exact lt_irrefl _ this

/-- **Successive crossings.** Under a stopped oscillation bound with height `a` and fraction `η`,
raising the level of the running oscillation after time `k` by `a` multiplies the measure of its
superlevel set inside any `A ∈ ℱₖ` by at most `η`. -/
theorem StoppedOscillationBound.measure_inter_add_lt_iSup_le (hf : StronglyAdapted F f)
    (h : StoppedOscillationBound μ F f a η) {k : ℤ} {A : Set Ω} (hA : MeasurableSet[F k] A)
    (t : ℝ≥0∞) :
    μ (A ∩ {ω | t + a < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ}) ≤
      η * μ (A ∩ {ω | t < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ}) := by
  -- Split according to the first time `j` at which the oscillation exceeds `t`.
  have hsub : A ∩ {ω | t + a < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ} =
      ⋃ j, firstCrossing f k t A j ∩ {ω | t + a < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ} := by
    rw [← iUnion_inter, iUnion_firstCrossing, inter_assoc]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hω ↦ ⟨lt_of_le_of_lt le_self_add hω, hω⟩, fun hω ↦ hω.2⟩
  calc μ (A ∩ {ω | t + a < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ})
      ≤ ∑' j, μ (firstCrossing f k t A j ∩
          {ω | t + a < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ}) := by
        rw [hsub]
        exact measure_iUnion_le _
    _ ≤ ∑' j, η * μ (firstCrossing f k t A j) := tsum_le_tsum fun j ↦
        (measure_mono (firstCrossing_inter_subset k t A j)).trans
          (h.measure_inter_lt_iSup_le hf (measurableSet_firstCrossing hf hA t j))
    _ = η * μ (A ∩ {ω | t < ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ}) := by
        rw [ENNReal.tsum_mul_left, ← iUnion_firstCrossing, measure_iUnion
          (pairwise_disjoint_firstCrossing k t A)
          fun j ↦ F.le j _ (measurableSet_firstCrossing hf hA t j)]

/-- **Moments of the running oscillation.** Under a stopped oscillation bound with height `a > 0`
and fraction `η`, the `Lᵖ` norm on `A ∈ ℱₖ` of the running oscillation after time `k` is at most
`a (1 - η^(1/p))⁻¹ μ(A)^(1/p)`, for every `1 ≤ p`. The bound is finite when `η < 1`, `p < ∞` and
`μ A < ∞`. -/
theorem StoppedOscillationBound.eLpNorm_restrict_iSup_le (hf : StronglyAdapted F f)
    (h : StoppedOscillationBound μ F f a η) (ha : 0 < a) {k : ℤ} {A : Set Ω}
    (hA : MeasurableSet[F k] A) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ⨆ n ≥ k, ‖f n ω - f (k - 1) ω‖ₑ) p (μ.restrict A) ≤
      a * (1 - η ^ (1 / p.toReal))⁻¹ * μ A ^ (1 / p.toReal) := by
  have hA' : MeasurableSet A := F.le k _ hA
  refine (eLpNorm_le_of_measure_lt_add_le (η := η)
    (hf.measurable_iSup_eNorm_sub k (k - 1)).aemeasurable ha (fun t _ ↦ ?_) hp).trans ?_
  · rw [Measure.restrict_apply' hA', Measure.restrict_apply' hA', inter_comm, inter_comm _ A]
    exact h.measure_inter_add_lt_iSup_le hf hA t
  · refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by positivity)) _
    rw [Measure.restrict_apply' hA']
    exact measure_mono inter_subset_right

/-- Above height `2a` at a time `j ≤ L`, the oscillation from `k` exceeds `a` either at the horizon
`L` or from `j` to `L`. -/
private theorem stopped_two_mul_subset {k L : ℤ} {A : Set Ω} {τ : Ω → WithTop ℤ}
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) :
    A ∩ {ω | ∃ j : ℤ, j ≤ L ∧ τ ω = j ∧ ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ} ⊆
      A ∩ {ω | (a : ℝ≥0∞) < ‖f L ω - f (k - 1) ω‖ₑ} ∪
        ⋃ j ∈ Finset.Ico k L, A ∩ {ω | τ ω = j} ∩
          {ω | ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ} ∩
          {ω | (a : ℝ≥0∞) < ‖f L ω - f j ω‖ₑ} := by
  have htwo : ((2 * a : ℝ≥0) : ℝ≥0∞) = a + a := by push_cast; ring
  rintro ω ⟨hωA, j, hjL, hτj, hj⟩
  by_cases hL : (a : ℝ≥0∞) < ‖f L ω - f (k - 1) ω‖ₑ
  · exact Or.inl ⟨hωA, hL⟩
  have hjL' : j < L := by
    refine lt_of_le_of_ne hjL fun hjL ↦ hL ?_
    rw [← hjL]
    exact lt_of_le_of_lt (by rw [htwo]; exact le_self_add) hj
  have hkj : k ≤ j := by simpa [hτj] using hk ω hωA
  refine Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_Ico.2 ⟨hkj, hjL'⟩, ⟨⟨hωA, hτj⟩, hj⟩, ?_⟩)
  rw [mem_ofPred_eq]
  refine lt_of_not_ge fun hle ↦ (lt_irrefl (a + a : ℝ≥0∞)) ?_
  calc (a + a : ℝ≥0∞) = ((2 * a : ℝ≥0) : ℝ≥0∞) := htwo.symm
    _ < ‖f j ω - f (k - 1) ω‖ₑ := hj
    _ ≤ ‖f L ω - f j ω‖ₑ + ‖f L ω - f (k - 1) ω‖ₑ := by
        simpa only [eNorm_sub_rev (f j ω) (f L ω), sub_add_sub_cancel] using
          eNorm_add_le (f j ω - f L ω) (f L ω - f (k - 1) ω)
    _ ≤ a + a := add_le_add hle (not_lt.1 hL)

/-- At a fixed horizon `k + N`, a deterministic-time oscillation bound with height `a` and fraction
`η` controls the oscillation stopped at a time `τ ≥ k` that is at most the horizon, at height `2a`
and fraction `2η`. -/
private theorem measure_stopped_le_horizon (hf : StronglyAdapted F f)
    (h : ∀ k n : ℤ, k ≤ n → ∀ A : Set Ω, MeasurableSet[F k] A →
      μ (A ∩ {ω | (a : ℝ≥0∞) < ‖f n ω - f (k - 1) ω‖ₑ}) ≤ η * μ A)
    {k : ℤ} {A : Set Ω} (hA : MeasurableSet[F k] A) {τ : Ω → WithTop ℤ} (hτ : IsStoppingTime F τ)
    (hk : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) (N : ℕ) :
    μ (A ∩ {ω | ∃ j : ℤ, j ≤ k + N ∧ τ ω = j ∧
      ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}) ≤ 2 * η * μ A := by
  set L : ℤ := k + N
  -- `C j` is the part of `A` stopped at time `j` above height `2a`.
  set C : ℤ → Set Ω := fun j ↦
    A ∩ {ω | τ ω = j} ∩ {ω | ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}
  have hC : ∀ j, k ≤ j → MeasurableSet[F j] (C j) := fun j hkj ↦
    ((F.mono hkj _ hA).inter (hτ.measurableSet_eq j)).inter
      (measurableSet_lt measurable_const (hf.measurable_eNorm_sub_of_le le_rfl (by omega)))
  have hdisj : PairwiseDisjoint (↑(Finset.Ico k L) : Set ℤ) C := fun i _ j _ hij ↦
    disjoint_left.2 fun ω hi hj ↦ hij (WithTop.coe_injective (hi.1.2.symm.trans hj.1.2))
  calc μ (A ∩ {ω | ∃ j : ℤ, j ≤ L ∧ τ ω = j ∧
        ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ})
      ≤ μ (A ∩ {ω | (a : ℝ≥0∞) < ‖f L ω - f (k - 1) ω‖ₑ}) +
          ∑ j ∈ Finset.Ico k L, μ (C j ∩ {ω | (a : ℝ≥0∞) < ‖f L ω - f j ω‖ₑ}) :=
        (measure_mono (stopped_two_mul_subset hk)).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_biUnion_finset_le _ _) _))
    _ ≤ η * μ A + ∑ j ∈ Finset.Ico k L, η * μ (C j) := by
        gcongr with j hj
        · exact h k L (by omega) A hA
        · have hj' := Finset.mem_Ico.1 hj
          simpa using h (j + 1) L (by omega) (C j) (F.mono (by omega) _ (hC j hj'.1))
    _ ≤ η * μ A + η * μ A := by
        rw [← Finset.mul_sum, ← measure_biUnion_finset hdisj fun j hj ↦
          F.le j _ (hC j (Finset.mem_Ico.1 hj).1)]
        gcongr
        exact iUnion₂_subset fun j _ ↦ inter_subset_left.trans inter_subset_left
    _ = 2 * η * μ A := by ring

/-- **Stopping a deterministic-time oscillation bound.** If for all times `k ≤ n` and all
`A ∈ ℱₖ` the oscillation `‖fₙ - fₖ₋₁‖` exceeds `a` on at most the fraction `η` of `A`, then `f`
satisfies the stopped oscillation bound at height `2a` with fraction `2η`. -/
theorem stoppedOscillationBound_two_mul_of_measure_inter_lt_le (hf : StronglyAdapted F f)
    (h : ∀ k n : ℤ, k ≤ n → ∀ A : Set Ω, MeasurableSet[F k] A →
      μ (A ∩ {ω | (a : ℝ≥0∞) < ‖f n ω - f (k - 1) ω‖ₑ}) ≤ η * μ A) :
    StoppedOscillationBound μ F f (2 * a) (2 * η) := by
  intro k A hA τ hτ hk
  -- Exhaust the stopped event by the horizons `k + N`.
  set S : ℕ → Set Ω := fun N ↦ A ∩ {ω | ∃ j : ℤ, j ≤ k + N ∧ τ ω = j ∧
    ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}
  have hS : Monotone S := fun N N' hNN' ω ⟨hωA, j, hj, hτj, hlt⟩ ↦
    ⟨hωA, j, hj.trans (by gcongr), hτj, hlt⟩
  have hunion : ⋃ N, S N = A ∩ {ω | ∃ j : ℤ, τ ω = j ∧
      ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ} := by
    ext ω
    simp only [S, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨N, hωA, j, -, hτj, hlt⟩
      exact ⟨hωA, j, hτj, hlt⟩
    · rintro ⟨hωA, j, hτj, hlt⟩
      exact ⟨(j - k).toNat, hωA, j, by omega, hτj, hlt⟩
  rw [← hunion]
  exact le_of_tendsto' (tendsto_measure_iUnion_atTop hS) fun N ↦
    measure_stopped_le_horizon hf h hA hτ hk N

end TauCeti
