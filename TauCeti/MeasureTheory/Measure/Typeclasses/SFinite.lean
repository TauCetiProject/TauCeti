/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# σ-finite restrictions, completions, and coordinate pushforwards

A measure that is finite on compact sets is σ-finite on a σ-compact space
(`MeasureTheory.SigmaFinite.of_isFiniteMeasureOnCompacts`). This file records the relative
version: such a measure has σ-finite restriction to every σ-compact set, even when the measure
itself is not σ-finite. For instance, a Haar measure on a locally compact group that is not
σ-compact is not σ-finite, but its restriction to a σ-compact open subgroup is, so Fubini's
theorem applies there. No separation or measurability assumptions on the space are needed:
compact sets are replaced by their measurable envelopes.

An exhaustion by finite-measure sets with compact closure supplies test windows for proving
uniqueness in law of determinantal point processes.

The file also reduces almost-everywhere statements for an s-finite measure to its finite summands
`sfiniteSeq μ n`, the s-finite counterpart of `ae_of_forall_measure_lt_top_ae_restrict`, and
shows that s-finiteness, unlike σ-finiteness, passes to the trim of a measure to a sub-σ-algebra.

For a σ-finite measure, there is a measurable map with σ-finite pushforward whose coordinates
agree almost everywhere with the corresponding functions, separately for each index. The
construction uses a natural-number coordinate from a finite-measure exhaustion.

## Main results

* `Measure.exists_monotone_isCompact_closure_measure_ne_top`: on a σ-compact R₁ space with
  measurable open sets, every σ-finite measure admits an increasing measurable exhaustion
  by sets of finite measure with compact closure.
* `MeasureTheory.Measure.exists_ae_subset_biUnion_countable_of_nullMeasurableSet` gives a countable
  subfamily that covers each null measurable set in the family almost everywhere.

* `Measure.exists_sigmaFinite_map_coordinate_factorization`: a measurable map with σ-finite
  pushforward and coordinatewise almost-everywhere agreement with a given family of functions.
* `IsSigmaCompact.sigmaFinite_restrict`: a measure that is finite on compact sets has σ-finite
  restriction to every σ-compact set.
* `Measure.sigmaFinite_restrict_iUnion`: the restriction to a countable union of finite-measure
  sets is sigma-finite.
* `TauCeti.sigmaFinite_restrict_pos_of_measure_lt_ne_top`: if every superlevel set
  `{f > 1 / (n + 1)}` has finite measure, then `μ` restricted to `{f > 0}` is σ-finite.
* `Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite`: the restriction to a countable union of
  sets with sigma-finite restrictions is sigma-finite.
* `MeasureTheory.sigmaFinite_of_ae_exists_ne_zero`: a measure is σ-finite if the supports of
  countably many a.e. measurable functions with finite integrals cover almost every point.
* `sigmaFinite_iff_of_forall_apply_eq`: measures, possibly for different σ-algebras, with the same
  value on every set are σ-finite together.
* `Measure.sigmaFinite_completion_restrict_iff`: the completion of a measure has σ-finite
  restriction to a set exactly when the measure does.
* `sfinite_trim`: the trim of an s-finite measure to a sub-σ-algebra is s-finite.
* `Measure.ae_iff_forall_ae_sfiniteSeq`: a property holds almost everywhere for an s-finite measure
  if and only if it does for each finite summand `sfiniteSeq μ n`.
* `TauCeti.ae_eq_of_forall_measure_inter_eq`: for a σ-finite measure, null measurable sets with the
  same intersections with all sets of finite measure are a.e. equal.
* `Measure.isCountablySpanning_measurableSet_measure_lt_top` and
  `Measure.generateFrom_measurableSet_measure_lt_top`: for a σ-finite measure, the measurable sets
  of finite measure contain a countable cover of the space, and they generate the σ-algebra. They
  form a π-system for every measure (`Measure.isPiSystem_measurableSet_measure_lt_top`).
* `TauCeti.measure_inter_eq_zero_of_forall_measure_eq_zero_or_top`: a purely infinite measurable
  set, all of whose measurable subsets have measure zero or infinity, meets every set with
  σ-finite restriction in a null set.

## References

* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.MSp.isGrothendieck_of_standard`
  (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
-/

public section

open Set MeasureTheory
open scoped ENNReal

/-- A σ-finite measure on a σ-compact R₁ space with measurable opens admits an increasing
measurable exhaustion by sets of finite measure with compact closure. -/
theorem MeasureTheory.Measure.exists_monotone_isCompact_closure_measure_ne_top {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] (ν : Measure S) [SigmaFinite ν] :
    ∃ W : ℕ → Set S, (∀ n, MeasurableSet (W n)) ∧ (∀ n, IsCompact (closure (W n))) ∧
      (∀ n, ν (W n) ≠ ⊤) ∧ Monotone W ∧ ⋃ n, W n = Set.univ := by
  have hmono : Monotone fun n ↦ closure (compactCovering S n) :=
    (monotone_closure S).comp (compactCovering_subset S)
  have hm (n : ℕ) : MeasurableSet (closure (compactCovering S n) ∩ spanningSets ν n) :=
    isClosed_closure.measurableSet.inter (measurableSet_spanningSets ν n)
  refine ⟨fun n ↦ closure (compactCovering S n) ∩ spanningSets ν n, hm,
    fun n ↦ (isCompact_compactCovering S n).closure.closure_of_subset Set.inter_subset_left,
    fun n ↦ ?_, hmono.inter (monotone_spanningSets ν), ?_⟩
  · exact ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)).ne
  · rw [Set.iUnion_inter_of_monotone hmono (monotone_spanningSets ν),
      iUnion_closure_compactCovering, iUnion_spanningSets, Set.inter_univ]

/-- For a σ-finite source measure, there is a measurable map with σ-finite pushforward whose
coordinates agree almost everywhere with the given functions, separately for each index.

Adapted from the coordinate construction in `GM.MSp.isGrothendieck_of_standard` in
P. van den Bosch’s formalization. -/
theorem MeasureTheory.Measure.exists_sigmaFinite_map_coordinate_factorization {α ι : Type*}
    {β : ι → Type*} [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (μ : Measure α) [SigmaFinite μ] (f : ∀ i, α → β i) (hf : ∀ i, AEMeasurable (f i) μ) :
    ∃ T : α → ℕ × (∀ i, β i), Measurable T ∧ SigmaFinite (μ.map T) ∧
      ∀ i, (fun x ↦ (T x).2 i) =ᵐ[μ] f i := by
  let T (x : α) : ℕ × (∀ i, β i) := (spanningSetsIndex μ x, fun i ↦ (hf i).mk (f i) x)
  have hT : Measurable T :=
    (measurableSet_spanningSetsIndex μ).prodMk (Measurable.of_eval fun i ↦
        (hf i).measurable_mk)
  refine ⟨T, hT, ?_, fun i ↦ (hf i).ae_eq_mk.symm⟩
  let U (n : ℕ) : Set (ℕ × (∀ i, β i)) := {y | y.1 ≤ n}
  have hU (n : ℕ) : MeasurableSet (U n) :=
    measurable_fst (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | k ≤ n})
  refine FiniteSpanningSetsIn.sigmaFinite (C := univ)
    { set := U
      set_mem := fun _ ↦ mem_univ _
      finite := fun n ↦ ?_
      spanning := ?_ }
  · rw [Measure.map_apply hT (hU n)]
    exact (measure_mono fun x hx ↦ mem_spanningSets_of_index_le μ x hx).trans_lt
      (measure_spanningSets_lt_top μ n)
  · ext y
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, U]
    exact ⟨y.1, le_rfl⟩

/-- Restriction to a countable union of finite-measure sets is sigma-finite. -/
theorem MeasureTheory.Measure.sigmaFinite_restrict_iUnion {α ι : Type*} [MeasurableSpace α]
    [Countable ι] (μ : Measure α) (s : ι → Set α) (hfin : ∀ i, μ (s i) < ∞) :
    SigmaFinite (μ.restrict (⋃ i, s i)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iUnion_of_empty, Measure.restrict_empty]
    infer_instance
  -- Enumerate the sets, then cover them by measurable envelopes of the same finite measure.
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iUnion_comp]
  let T := fun n ↦ toMeasurable μ (s (e n))
  have hsT : ⋃ n, s (e n) ⊆ ⋃ n, T n := iUnion_mono fun n ↦ subset_toMeasurable μ (s (e n))
  refine ⟨⟨⟨fun n ↦ T n ∪ (⋃ n, T n)ᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hmeas : MeasurableSet (T n ∪ (⋃ n, T n)ᶜ) :=
      (measurableSet_toMeasurable μ _).union (MeasurableSet.iUnion fun n ↦
        measurableSet_toMeasurable μ _).compl
    rw [Measure.restrict_apply hmeas, union_inter_distrib_right,
      (disjoint_compl_left.mono_right hsT).inter_eq, union_empty]
    exact (measure_mono inter_subset_left).trans_lt
      ((measure_toMeasurable (s (e n))).trans_lt (hfin (e n)))
  · rw [← iUnion_union, union_compl_self]

/-- If no superlevel set `{f > 1 / (n + 1)}` has infinite measure, then `μ` restricted to
`{f > 0}` is σ-finite: these superlevel sets exhaust `{f > 0}`. -/
theorem TauCeti.sigmaFinite_restrict_pos_of_measure_lt_ne_top
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    (h : ∀ n : ℕ, μ {x | ((n : ℝ≥0∞) + 1)⁻¹ < f x} ≠ ∞) :
    SigmaFinite (μ.restrict {x | 0 < f x}) := by
  have hlevel : {x | 0 < f x} = ⋃ n : ℕ, {x | ((n : ℝ≥0∞) + 1)⁻¹ < f x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx.ne'
      exact ⟨n, (ENNReal.inv_le_inv' le_self_add).trans_lt hn⟩
    · rintro ⟨n, hn⟩
      exact (ENNReal.inv_pos.2 (by simp)).trans hn
  rw [hlevel]
  exact μ.sigmaFinite_restrict_iUnion _ fun n ↦ (h n).lt_top

/-- Restriction to a countable union of sets, on each of which the measure is sigma-finite, is
sigma-finite. This extends Mathlib's instance for the union of two such sets. -/
instance MeasureTheory.Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite {α ι : Type*}
    [MeasurableSpace α] [Countable ι] {μ : Measure α} {s : ι → Set α}
    [∀ i, SigmaFinite (μ.restrict (s i))] : SigmaFinite (μ.restrict (⋃ i, s i)) := by
  -- Cut each set along the spanning sets of its own restricted measure.
  have hs : ⋃ i, s i = ⋃ p : ι × ℕ, s p.1 ∩ spanningSets (μ.restrict (s p.1)) p.2 := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, Prod.exists]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, _, hi, mem_spanningSetsIndex _ x⟩, fun ⟨i, _, hi, _⟩ ↦ ⟨i, hi⟩⟩
  rw [hs]
  refine μ.sigmaFinite_restrict_iUnion _ fun p ↦ ?_
  rw [inter_comm, ← Measure.restrict_apply (measurableSet_spanningSets _ _)]
  exact measure_spanningSets_lt_top _ _

/-- An a.e. measurable function with finite lower integral is positive only on a
σ-finite part of the measure. -/
theorem TauCeti.sigmaFinite_restrict_pos_of_lintegral_ne_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hfin : ∫⁻ x, f x ∂μ ≠ ∞) :
    SigmaFinite (μ.restrict {x | 0 < f x}) := by
  refine TauCeti.sigmaFinite_restrict_pos_of_measure_lt_ne_top fun n ↦ ?_
  have hε : ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by simp
  have hle := meas_ge_le_lintegral_div hf hε (by simp)
  refine ne_of_lt ((measure_mono ?_).trans_lt (hle.trans_lt (ENNReal.div_lt_top hfin hε)))
  intro x hx
  exact (show ((n : ℝ≥0∞) + 1)⁻¹ < f x from hx).le

/-- **A criterion for σ-finiteness.** If countably many a.e. measurable functions into
`ℝ≥0∞` have finite integrals and a.e. at least one is nonzero, the measure is σ-finite. -/
theorem MeasureTheory.sigmaFinite_of_ae_exists_ne_zero {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [Countable ι] {f : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    (hfin : ∀ i, ∫⁻ x, f i x ∂μ ≠ ∞) (h : ∀ᵐ x ∂μ, ∃ i, f i x ≠ 0) : SigmaFinite μ := by
  have hμ : ∀ᵐ x ∂μ, x ∈ ⋃ i, {x | 0 < f i x} := by
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, pos_iff_ne_zero] using h
  have hi (i : ι) := TauCeti.sigmaFinite_restrict_pos_of_lintegral_ne_top (hf i) (hfin i)
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite

/-- Two measures, possibly for different σ-algebras, that take the same value on every set are
σ-finite together: σ-finiteness only involves these values, since spanning sets need not be
measurable. -/
theorem MeasureTheory.sigmaFinite_iff_of_forall_apply_eq {α : Type*} {m₁ m₂ : MeasurableSpace α}
    {ν₁ : Measure[m₁] α} {ν₂ : Measure[m₂] α} (h : ∀ t, ν₁ t = ν₂ t) :
    SigmaFinite ν₁ ↔ SigmaFinite ν₂ := by
  have transfer {m₁ m₂ : MeasurableSpace α} (ν₁ : Measure[m₁] α) (ν₂ : Measure[m₂] α)
      (h : ∀ t, ν₁ t = ν₂ t) (_ : SigmaFinite ν₁) : SigmaFinite ν₂ :=
    Measure.sigmaFinite_of_countable (countable_range (spanningSets ν₁))
      (by rintro _ ⟨n, rfl⟩; rw [← h]; exact measure_spanningSets_lt_top ν₁ n) (by simp)
  exact ⟨transfer _ _ h, transfer _ _ fun t ↦ (h t).symm⟩

/-- The completion of `μ` has σ-finite restriction to a set exactly when `μ` does. The set need
not be null measurable. -/
@[simp]
theorem MeasureTheory.Measure.sigmaFinite_completion_restrict_iff {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {s : Set α} :
    SigmaFinite (μ.completion.restrict s) ↔ SigmaFinite (μ.restrict s) :=
  sigmaFinite_iff_of_forall_apply_eq (μ.completion_restrict_apply s)

/-- The trim of an s-finite measure to a sub-σ-algebra is s-finite: it is the pushforward along
the identity, and pushforwards of s-finite measures are s-finite. A trim of a σ-finite measure need
not be σ-finite. -/
instance MeasureTheory.sfinite_trim {α : Type*} {m m0 : MeasurableSpace α}
    {μ : Measure[m0] α} [SFinite μ] (hm : m ≤ m0) : SFinite (μ.trim hm) := by
  rw [trim_eq_map]
  infer_instance

/-- A property holds almost everywhere for an s-finite measure if and only if it holds almost
everywhere for each of its finite summands `sfiniteSeq μ n`. -/
theorem MeasureTheory.Measure.ae_iff_forall_ae_sfiniteSeq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {q : α → Prop} :
    (∀ᵐ x ∂μ, q x) ↔ ∀ n, ∀ᵐ x ∂sfiniteSeq μ n, q x := by
  conv_lhs => rw [← sum_sfiniteSeq μ]
  exact Measure.ae_sum_iff

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {μ : Measure α}

/-- A measure that is finite on compact sets has σ-finite restriction to every σ-compact set. -/
theorem IsSigmaCompact.sigmaFinite_restrict [IsFiniteMeasureOnCompacts μ] {s : Set α}
    (hs : IsSigmaCompact s) : SigmaFinite (μ.restrict s) := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact μ.sigmaFinite_restrict_iUnion K fun n ↦ (hK n).measure_lt_top

namespace TauCeti

/-- For a σ-finite measure, two null measurable sets that meet every null measurable set of finite
measure in the same measure are almost everywhere equal. -/
theorem ae_eq_of_forall_measure_inter_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {u v : Set α} (hu : NullMeasurableSet u μ) (hv : NullMeasurableSet v μ)
    (h : ∀ E, NullMeasurableSet E μ → μ E ≠ ∞ → μ (u ∩ E) = μ (v ∩ E)) : u =ᵐ[μ] v := by
  -- Test `u \ v` against its own intersections with the finite-measure spanning sets.
  have diff_null {u v : Set α} (hu : NullMeasurableSet u μ) (hv : NullMeasurableSet v μ)
      (h : ∀ E, NullMeasurableSet E μ → μ E ≠ ∞ → μ (u ∩ E) = μ (v ∩ E)) : μ (u \ v) = 0 := by
    refine (isCountablySpanning_spanningSets μ).null_of_forall_inter_null ?_
    rintro _ ⟨n, rfl⟩
    have hE : NullMeasurableSet ((u \ v) ∩ spanningSets μ n) μ :=
      (hu.diff hv).inter (measurableSet_spanningSets μ n).nullMeasurableSet
    have hμE : μ ((u \ v) ∩ spanningSets μ n) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
    rw [← inter_eq_right.2 (fun x hx ↦ hx.1.1 : (u \ v) ∩ spanningSets μ n ⊆ u), h _ hE hμE]
    exact measure_mono_null (fun x hx ↦ (hx.2.1.2 hx.1).elim) measure_empty
  exact ae_eq_set.2 ⟨diff_null hu hv h, diff_null hv hu fun E hE hμE ↦ (h E hE hμE).symm⟩

/-- If every measurable subset of a measurable set `S₀` has measure zero or infinity, then so does
every subset of `S₀`. -/
theorem measure_eq_zero_or_top_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S₀ s : Set α} (hS₀ : MeasurableSet S₀)
    (h₀ : ∀ t ⊆ S₀, MeasurableSet t → μ t = 0 ∨ μ t = ∞) (hs : s ⊆ S₀) :
    μ s = 0 ∨ μ s = ∞ := by
  have hB : μ (toMeasurable μ s ∩ S₀) = μ s :=
    le_antisymm ((measure_mono inter_subset_left).trans (measure_toMeasurable s).le)
      (measure_mono (subset_inter (subset_toMeasurable μ s) hs))
  rw [← hB]
  exact h₀ _ inter_subset_right ((measurableSet_toMeasurable μ s).inter hS₀)

/-- A measurable set all of whose measurable subsets have measure zero or infinity meets every set
on which the measure restricts to a σ-finite measure in a null set. -/
theorem measure_inter_eq_zero_of_forall_measure_eq_zero_or_top {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {S₀ t : Set α} (hS₀ : MeasurableSet S₀)
    (h₀ : ∀ u ⊆ S₀, MeasurableSet u → μ u = 0 ∨ μ u = ∞) [SigmaFinite (μ.restrict t)] :
    μ (S₀ ∩ t) = 0 := by
  rw [← Measure.restrict_apply hS₀]
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_iUnion_null (μ := μ.restrict t) (s := fun n ↦ S₀ ∩ spanningSets (μ.restrict t) n)
      fun n ↦ ?_)
  · have hx' : x ∈ ⋃ n, spanningSets (μ.restrict t) n := by
      rw [iUnion_spanningSets]
      exact mem_univ x
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  · have hA := hS₀.inter (measurableSet_spanningSets (μ.restrict t) n)
    have hlt : μ.restrict t (S₀ ∩ spanningSets (μ.restrict t) n) < ∞ :=
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ n)
    rw [Measure.restrict_apply hA] at hlt ⊢
    exact (measure_eq_zero_or_top_of_subset hS₀ h₀
      (inter_subset_left.trans inter_subset_left)).resolve_right hlt.ne

end TauCeti

open Set Filter

namespace MeasureTheory

/-- For a σ-finite measure, countably many measurable sets of finite measure cover the space. -/
theorem Measure.isCountablySpanning_measurableSet_measure_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] : IsCountablySpanning {s | MeasurableSet s ∧ μ s < ∞} :=
  (μ.toFiniteSpanningSetsIn.mono' fun _ h ↦ h).isCountablySpanning

/-- The measurable sets of finite measure form a π-system. -/
theorem Measure.isPiSystem_measurableSet_measure_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) : IsPiSystem {s | MeasurableSet s ∧ μ s < ∞} :=
  fun _ hs _ ht _ ↦ ⟨hs.1.inter ht.1, measure_inter_lt_top_of_left_ne_top hs.2.ne⟩

/-- For a σ-finite measure, the measurable sets of finite measure generate the σ-algebra. -/
@[simp]
theorem Measure.generateFrom_measurableSet_measure_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurableSpace.generateFrom {s | MeasurableSet s ∧ μ s < ∞} = ‹_› := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun s hs ↦ hs.1) fun s hs ↦ ?_
  rw [← inter_univ s, ← iUnion_spanningSets μ, inter_iUnion]
  exact .iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
    ⟨hs.inter (measurableSet_spanningSets μ n),
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

variable (μ) in
/-- This extends Mathlib's `Measure.exists_ae_subset_biUnion_countable` to null measurable
sets. For an s-finite measure, a countable subfamily of null measurable sets covers
each member almost everywhere. The null set can depend on the member. -/
theorem Measure.exists_ae_subset_biUnion_countable_of_nullMeasurableSet {ι : Type*}
    (s : ι → Set X)
    (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ∃ t : Set ι, t.Countable ∧ ∀ i, s i ≤ᵐ[μ] ⋃ j ∈ t, s j := by
  let f (i : ι) := toMeasurable μ (s i)
  obtain ⟨D, hD, hc, h⟩ := Measure.exists_ae_subset_biUnion_countable μ
    (C := range f) (by rintro _ ⟨i, rfl⟩; exact measurableSet_toMeasurable _ _)
  obtain ⟨t, rfl, ht⟩ := exists_image_eq_injOn_of_subset_range hD
  have htc := countable_of_injective_of_countable_image ht hc
  have he (i : ι) : f i =ᵐ[μ] s i := (hs i).toMeasurable_ae_eq
  refine ⟨t, htc, fun i ↦ ?_⟩
  have hi := h (f i) (mem_range_self i)
  rw [sUnion_image] at hi
  have hU := ae_eq_set_biUnion htc fun j _ ↦ he j
  filter_upwards [hi, hU.mem_iff] with x hx hxU hxi
  exact hxU.mp (hx (subset_toMeasurable μ _ hxi))

end MeasureTheory
