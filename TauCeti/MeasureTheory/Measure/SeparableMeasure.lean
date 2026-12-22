/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Separable measures and the pseudometric space of finite-measure sets

A measure `μ` is separable (`MeasureTheory.IsSeparable μ`) when a countable family of measurable
sets approximates every measurable set of finite measure, in the measure of the symmetric
difference. This file identifies separability of `μ` with separability of the space of measurable
sets of finite measure with the pseudo-distance `μ(s ∆ t)`, the finite-measure part of Mathlib's
`MeasureTheory.MeasuredSets`. This is a pseudometric space, not a metric space: distinct sets that
agree almost everywhere are at distance zero. The statement here is about the pseudometric space
itself, not about its metric quotient, which identifies sets that are equal almost everywhere.

The file also describes the structure of a separable measure. The space splits into two
measurable parts `S₀` and `S₁ = ⋃ n, A n` for sets `A n` of finite measure: on `S₀` every set has
measure `0` or `∞`, so every set of finite measure meets `S₀` in a null set, and `μ` restricted to
`S₁` is σ-finite and generated modulo null sets by the `A n`. Conversely, such a decomposition
makes `μ` separable. For `1 ≤ p < ∞` the Bochner space `Lᵖ(μ; E)` therefore lives on `S₁`
(`TauCeti.extendByZeroRestrictEquiv`), and its separability is a statement about the σ-finite,
countably generated part of `μ`.

## Main results

* `TauCeti.mem_closure_iff_measure_symmDiff_lt`: closure in the finite-measure sets is
  approximation in the measure of the symmetric difference.
* `TauCeti.isSeparable_iff_separableSpace_measuredSets_measure_ne_top`: `μ` is separable exactly
  when the measurable sets of finite measure, with the pseudo-distance `μ(s ∆ t)`, form a
  separable space.
* `TauCeti.exists_tendsto_measure_symmDiff_of_isSeparable` gives a sequence that converges in
  measure to a member of an uncountable family of sets of finite measure.
* `TauCeti.exists_measurableSet_generateFrom_ae_eq`: a set approximated in measure by members of
  a family agrees almost everywhere with a set of the σ-algebra the family generates.
* `TauCeti.isSeparable_of_isSeparable_restrict`: a measure separable on `s` is separable when
  every measurable subset of `sᶜ` has measure `0` or `∞`.
* `TauCeti.isSeparable_of_forall_ae_eq_measurableSet`: a σ-finite measure that is countably
  generated modulo null sets is separable.
* `TauCeti.exists_seq_ae_generateFrom` and `TauCeti.isSeparable_iff_exists_seq_ae_generateFrom`:
  the decomposition of a separable measure into a purely infinite part and a part generated
  modulo null sets by countably many sets of finite measure, and the converse.
* `TauCeti.exists_measurable_forall_ae_eq_preimage`: a σ-finite separable measure is pulled back
  from the Cantor space `ℕ → Bool` modulo null sets.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Definition 1.2.27 and Proposition 1.2.29.
-/

public section

open Filter MeasureTheory MeasurableSpace Set TopologicalSpace
open scoped ENNReal symmDiff Topology

namespace TauCeti

variable {α : Type*} [mα : MeasurableSpace α] {μ : Measure α}

/-- In the measurable sets of finite measure with the pseudo-distance `μ(s ∆ t)`, a set `s` lies
in the closure of a family `D` exactly when every `ε > 0` admits some `t ∈ D` with
`μ(s ∆ t) < ε`. -/
theorem mem_closure_iff_measure_symmDiff_lt {s : {s : MeasuredSets μ // μ s ≠ ∞}}
    {D : Set {s : MeasuredSets μ // μ s ≠ ∞}} :
    s ∈ closure D ↔ ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ D, μ (((s : MeasuredSets μ) : Set α) ∆ (t : MeasuredSets μ)) < ENNReal.ofReal ε := by
  simp only [EMetric.mem_closure_iff, Subtype.edist_eq, MeasuredSets.edist_def]
  refine ⟨fun h ε hε ↦ h _ (ENNReal.ofReal_pos.2 hε), fun h ε hε ↦ ?_⟩
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨t, htD, hst⟩ := h r (ENNReal.ofReal_pos.1 hr0)
  exact ⟨t, htD, hst.trans hrε⟩

/-- A measure `μ` is separable exactly when the measurable sets of finite measure, with the
pseudo-distance `μ(s ∆ t)` of `MeasureTheory.MeasuredSets`, form a separable space. -/
theorem isSeparable_iff_separableSpace_measuredSets_measure_ne_top :
    IsSeparable μ ↔ SeparableSpace {s : MeasuredSets μ // μ s ≠ ∞} := by
  constructor
  · intro _
    obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense μ
    refine ⟨{s | ((s : MeasuredSets μ) : Set α) ∈ 𝒜}, ?_, ?_⟩
    · exact h𝒜c.preimage (SetLike.coe_injective.comp Subtype.val_injective)
    · refine fun s ↦ mem_closure_iff_measure_symmDiff_lt.2 fun ε hε ↦ ?_
      obtain ⟨t, ht𝒜, hμt, hst⟩ := h𝒜.fin_meas_approx s.val.property s.property ε hε
      exact ⟨⟨⟨t, h𝒜.measurable t ht𝒜⟩, hμt⟩, ht𝒜, hst⟩
  · rintro ⟨D, hDc, hD⟩
    refine ⟨⟨(fun s : {s : MeasuredSets μ // μ s ≠ ∞} ↦ (s.val : Set α)) '' D, hDc.image _, ?_,
      ?_⟩⟩
    · rintro - ⟨s, -, rfl⟩
      exact s.val.property
    · intro s hs hμs ε hε
      obtain ⟨t, htD, hst⟩ := mem_closure_iff_measure_symmDiff_lt.1 (hD ⟨⟨s, hs⟩, hμs⟩) ε hε
      exact ⟨_, ⟨t, htD, rfl⟩, hst⟩

/-- In an uncountable family of null measurable sets of finite measure, some member is a limit
in measure of members with other indices. The sets themselves can coincide. -/
theorem exists_tendsto_measure_symmDiff_of_isSeparable [IsSeparable μ]
    {ι : Type*} [Uncountable ι] {A : ι → Set α}
    (hA : ∀ t, NullMeasurableSet (A t) μ) (hfin : ∀ t, μ (A t) ≠ ∞) :
    ∃ i : ι, ∃ j : ℕ → ι, (∀ n, j n ≠ i) ∧
      Tendsto (fun n ↦ μ (A i ∆ A (j n))) atTop (𝓝 0) := by
  let Y := {s : MeasuredSets μ // μ s ≠ ∞}
  have : SeparableSpace Y := isSeparable_iff_separableSpace_measuredSets_measure_ne_top.mp ‹_›
  let f : ι → Y := fun t ↦
    ⟨⟨toMeasurable μ (A t), measurableSet_toMeasurable _ _⟩, by
      -- The coercion from MeasuredSets to sets returns the chosen measurable representative.
      change μ (toMeasurable μ (A t)) ≠ ∞
      rw [measure_toMeasurable]
      exact hfin t⟩
  obtain ⟨z, hz⟩ := exists_dense_seq (range f)
  choose u hu using fun n ↦ (z n).property
  obtain ⟨i, hi⟩ := (range u).ne_univ_iff_exists_notMem.mp
    (fun h ↦ Set.not_countable_univ (h ▸ countable_range u))
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hz ⟨f i, mem_range_self i⟩)
  choose k hk using hv
  refine ⟨i, u ∘ k, fun n h ↦ hi ⟨k n, h⟩, ?_⟩
  have he := (tendsto_const_nhds (x := f i)).edist (tendsto_subtype_rng.mp ht)
  simp only [edist_self] at he
  have eq (n : ℕ) : (v n).val = f (u (k n)) := by rw [← hk, hu]
  have hd (j : ι) : edist (f i) (f j) =
      μ (toMeasurable μ (A i) ∆ toMeasurable μ (A j)) := by
    rw [Subtype.edist_eq (f i) (f j), MeasuredSets.edist_def]
    -- Both subtype projections in f recover the chosen measurable representative.
    rfl
  simp_rw [eq, hd] at he
  have hm (n : ℕ) : μ (A i ∆ A ((u ∘ k) n)) =
      μ (toMeasurable μ (A i) ∆ toMeasurable μ (A ((u ∘ k) n))) :=
    measure_congr (ae_eq_set_symmDiff (hA i).toMeasurable_ae_eq.symm
      (hA _).toMeasurable_ae_eq.symm)
  simp_rw [hm]
  exact he

/-- **A set approximated by a family agrees almost everywhere with a set of the σ-algebra it
generates.** If a set `s` is approximated arbitrarily well by members of `𝒞`, in the measure of
the symmetric difference, then `s` agrees almost everywhere with a set measurable for
`generateFrom 𝒞`. Neither `s` nor the members of `𝒞` need be measurable. -/
theorem exists_measurableSet_generateFrom_ae_eq {𝒞 : Set (Set α)} {s : Set α}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ t ∈ 𝒞, μ (s ∆ t) < ε) :
    ∃ u, MeasurableSet[generateFrom 𝒞] u ∧ s =ᵐ[μ] u := by
  -- Approximate `s` by `t n` with summable errors and take the upper limit of the `t n`.
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  choose t ht𝒞 hst using fun n ↦ h (δ n) (ENNReal.coe_pos.2 (hδ0 n))
  refine ⟨limsup t atTop, @MeasurableSet.measurableSet_limsup _ (generateFrom 𝒞) _
    fun n ↦ measurableSet_generateFrom (ht𝒞 n), ?_⟩
  -- By Borel–Cantelli, almost every point lies in only finitely many of the sets `s ∆ t n`.
  have hsub : s ∆ limsup t atTop ⊆ limsup (fun n ↦ s ∆ t n) atTop := by
    intro x hx
    simp only [mem_limsup_iff_frequently_mem, mem_symmDiff] at hx ⊢
    rcases hx with ⟨hxs, hxt⟩ | ⟨hxt, hxs⟩
    · exact (not_frequently.1 hxt).frequently.mono fun n hn ↦ Or.inl ⟨hxs, hn⟩
    · exact hxt.mono fun n hn ↦ Or.inr ⟨hn, hxs⟩
  refine measure_symmDiff_eq_zero_iff.1 (measure_mono_null hsub (measure_limsup_atTop_eq_zero ?_))
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    ((tsum_le_tsum fun n ↦ (hst n).le).trans hδ.le)

/-- **Separability on the complement of a purely infinite part.** If every measurable subset of
`sᶜ` has measure `0` or `∞`, then a measure that is separable on the measurable set `s` is
separable: a measurable set of finite measure is null off `s`. This extends Mathlib's instance
for s-finite measures on countably generated spaces, where `s` is `μ.sigmaFiniteSet`. -/
theorem isSeparable_of_isSeparable_restrict {s : Set α} (hs : MeasurableSet s)
    (h : ∀ t ⊆ sᶜ, MeasurableSet t → μ t = 0 ∨ μ t = ∞) [IsSeparable (μ.restrict s)] :
    IsSeparable μ where
  exists_countable_measureDense := by
    obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense (μ.restrict s)
    refine ⟨(· ∩ s) '' 𝒜, h𝒜c.image _, ⟨?_, fun t ht hμt ε hε ↦ ?_⟩⟩
    · rintro - ⟨a, ha, rfl⟩
      exact (h𝒜.measurable a ha).inter hs
    have ht0 : μ (t \ s) = 0 := (h _ (fun x (hx : x ∈ t \ s) ↦ hx.2) (ht.diff hs)).resolve_right
      (ne_top_of_le_ne_top hμt (measure_mono sdiff_subset))
    obtain ⟨a, ha, hta⟩ :=
      h𝒜.approx t ht (ne_top_of_le_ne_top hμt (Measure.restrict_le_self _)) ε hε
    refine ⟨a ∩ s, ⟨a, ha, rfl⟩, ?_⟩
    have h₁ : (t ∆ (a ∩ s)) ∩ s = (t ∆ a) ∩ s := by
      ext x
      simp only [mem_inter_iff, mem_symmDiff]
      tauto
    have h₂ : (t ∆ (a ∩ s)) \ s = t \ s := by
      ext x
      simp only [Set.mem_sdiff, mem_symmDiff, mem_inter_iff]
      tauto
    rwa [← measure_inter_add_sdiff _ hs, h₁, h₂, ht0, add_zero, ← Measure.restrict_apply' hs]

/-- **A σ-finite measure that is countably generated modulo null sets is separable.** If every
measurable set agrees almost everywhere with a set of a countably generated sub-σ-algebra `m₀`,
then a σ-finite measure is separable. This extends `MeasureTheory.isSeparable_of_sigmaFinite`,
the case where `m₀` is the whole σ-algebra. -/
theorem isSeparable_of_forall_ae_eq_measurableSet [SigmaFinite μ] {m₀ : MeasurableSpace α}
    [hm₀ : @CountablyGenerated α m₀] (hm : m₀ ≤ mα)
    (h : ∀ t, MeasurableSet[mα] t → ∃ u, MeasurableSet[m₀] u ∧ t =ᵐ[μ] u) :
    IsSeparable (m := mα) μ := by
  -- `m₀` is a local instance, so the measurable space of `μ` is passed explicitly.
  refine @IsSeparable.mk α mα μ ?_
  -- The trimmed measure is σ-finite: the spanning sets of `μ` agree a.e. with `m₀`-sets.
  choose u hu hSu using fun n ↦ h _ (measurableSet_spanningSets μ n)
  have hU : ((⋃ n, u n)ᶜ : Set α) =ᵐ[μ] (∅ : Set α) := by
    simpa [iUnion_spanningSets] using (EventuallyEqSet.countable_iUnion hSu).symm.compl
  have hσ : SigmaFinite (μ.trim hm) := by
    refine Measure.sigmaFinite_of_countable ((countable_range u).insert (⋃ n, u n)ᶜ) ?_ ?_
    · rintro - (rfl | ⟨n, rfl⟩)
      · rw [trim_measurableSet_eq hm (MeasurableSet.iUnion hu).compl, measure_congr hU,
          measure_empty]
        exact ENNReal.zero_lt_top
      · rw [trim_measurableSet_eq hm (hu n), ← measure_congr (hSu n)]
        exact measure_spanningSets_lt_top μ n
    · rw [sUnion_insert, sUnion_range, compl_union_self]
  -- A measure-dense family for the trimmed measure is measure-dense for `μ`.
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := @exists_countable_measureDense α m₀ (μ.trim hm)
    (@isSeparable_of_sigmaFinite α m₀ (μ.trim hm) hm₀ hσ)
  refine ⟨𝒜, h𝒜c, @Measure.MeasureDense.mk α mα μ 𝒜 (fun a ha ↦ hm _ (h𝒜.measurable a ha))
    fun t ht hμt ε hε ↦ ?_⟩
  obtain ⟨v, hv, htv⟩ := h t ht
  obtain ⟨a, ha, hva⟩ := h𝒜.approx v hv
    (by rwa [trim_measurableSet_eq hm hv, ← measure_congr htv]) ε hε
  refine ⟨a, ha, ?_⟩
  rwa [measure_congr (htv.symmDiff EventuallyEqSet.rfl),
    ← trim_measurableSet_eq hm (hv.symmDiff (h𝒜.measurable a ha))]

/-- **Decomposition of a separable measure.** A separable measure `μ` admits measurable sets
`A n` of finite measure such that, with `S₁ = ⋃ n, A n`:
* every subset of the complement `S₀ = S₁ᶜ` has measure `0` or `∞`;
* every measurable set agrees `μ.restrict S₁`-almost everywhere with a set of the σ-algebra
  generated by the `A n`.

The restriction `μ.restrict S₁` is σ-finite (`MeasureTheory.Measure.sigmaFinite_restrict_iUnion`),
and the converse holds (`TauCeti.isSeparable_iff_exists_seq_ae_generateFrom`). -/
theorem exists_seq_ae_generateFrom [IsSeparable μ] :
    ∃ A : ℕ → Set α, (∀ n, MeasurableSet (A n)) ∧ (∀ n, μ (A n) ≠ ∞) ∧
      (∀ t ⊆ (⋃ n, A n)ᶜ, μ t = 0 ∨ μ t = ∞) ∧
      ∀ t, MeasurableSet t → ∃ u, MeasurableSet[generateFrom (range A)] u ∧
        t =ᵐ[μ.restrict (⋃ n, A n)] u := by
  -- Enumerate a countable measure-dense family of sets of finite measure.
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense μ
  have h𝒜' := h𝒜.fin_meas
  obtain ⟨A, hA⟩ :=
    (h𝒜c.mono fun _ (hs : _ ∈ {s | s ∈ 𝒜 ∧ μ s ≠ ∞}) ↦ hs.1).exists_eq_range h𝒜'.nonempty
  have hAm (n : ℕ) : MeasurableSet (A n) := h𝒜'.measurable _ (hA ▸ mem_range_self n)
  have hAfin (n : ℕ) : μ (A n) ≠ ∞ := (hA ▸ mem_range_self n : A n ∈ {s | s ∈ 𝒜 ∧ μ s ≠ ∞}).2
  have happrox {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
      ∃ n, μ (s ∆ A n) < ε := by
    obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    obtain ⟨-, ⟨n, rfl⟩, hn⟩ := hA ▸ h𝒜'.approx s hs hμs r (ENNReal.ofReal_pos.1 hr0)
    exact ⟨n, hn.trans hrε⟩
  refine ⟨A, hAm, hAfin, fun t htU ↦ ?_, fun t ht ↦ ?_⟩
  · -- A measurable envelope `v ⊆ S₀` of `t` of finite measure is disjoint from every `A n`.
    refine (eq_or_ne (μ t) ∞).symm.imp (fun hfin ↦ ?_) id
    obtain ⟨v, -, hvU, hv, hμv⟩ :=
      exists_measurable_superset_of_subset μ htU (MeasurableSet.iUnion hAm).compl
    rw [← hμv] at hfin ⊢
    by_contra h0
    obtain ⟨n, hn⟩ := happrox hv hfin (pos_iff_ne_zero.2 h0)
    refine (measure_mono fun x hx ↦ Or.inl ⟨hx, fun hxA ↦ ?_⟩).not_gt hn
    exact hvU hx (mem_iUnion_of_mem n hxA)
  · -- Cut `t` along the `A n` and apply the approximation lemma to each piece.
    have hpiece (n : ℕ) : ∃ u, MeasurableSet[generateFrom (range A)] u ∧ t ∩ A n =ᵐ[μ] u := by
      refine exists_measurableSet_generateFrom_ae_eq fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := happrox (ht.inter (hAm n))
        (ne_top_of_le_ne_top (hAfin n) (measure_mono inter_subset_right)) hε
      exact ⟨A k, mem_range_self k, hk⟩
    choose u hu htu using hpiece
    refine ⟨⋃ n, u n, MeasurableSet.iUnion hu, ?_⟩
    have htU : t =ᵐ[μ.restrict (⋃ n, A n)] t ∩ ⋃ n, A n :=
      eventuallyEqSet_iff.2 ((ae_restrict_mem (MeasurableSet.iUnion hAm)).mono
        fun x hx ↦ ⟨fun h ↦ ⟨h, hx⟩, And.left⟩)
    refine htU.trans (ae_restrict_of_ae ?_)
    rw [inter_iUnion]
    exact EventuallyEqSet.countable_iUnion htu

/-- **Characterization of separable measures by decomposition**, as in the proof of Proposition
1.2.29 of Hytönen, van Neerven, Veraar and Weis. A measure `μ` is separable exactly when there are
measurable sets `A n` of finite measure such that every subset of `(⋃ n, A n)ᶜ` has measure `0`
or `∞`, and every measurable set agrees `μ.restrict (⋃ n, A n)`-almost everywhere with a set of
the σ-algebra generated by the `A n`. -/
theorem isSeparable_iff_exists_seq_ae_generateFrom :
    IsSeparable μ ↔ ∃ A : ℕ → Set α, (∀ n, MeasurableSet (A n)) ∧ (∀ n, μ (A n) ≠ ∞) ∧
      (∀ t ⊆ (⋃ n, A n)ᶜ, μ t = 0 ∨ μ t = ∞) ∧
      ∀ t, MeasurableSet t → ∃ u, MeasurableSet[generateFrom (range A)] u ∧
        t =ᵐ[μ.restrict (⋃ n, A n)] u := by
  refine ⟨fun _ ↦ exists_seq_ae_generateFrom, fun ⟨A, hAm, hAfin, hcompl, hgen⟩ ↦ ?_⟩
  have := μ.sigmaFinite_restrict_iUnion A fun n ↦ (hAfin n).lt_top
  -- The instance is stated for `generateFrom (range A)`, not the ambient σ-algebra.
  have := @CountablyGenerated.mk α (generateFrom (range A)) ⟨range A, countable_range A, rfl⟩
  have := isSeparable_of_forall_ae_eq_measurableSet (μ := μ.restrict (⋃ n, A n))
    (generateFrom_le (forall_mem_range.2 hAm)) hgen
  exact isSeparable_of_isSeparable_restrict (MeasurableSet.iUnion hAm) fun t ht _ ↦ hcompl t ht

/-- **A σ-finite separable measure is pulled back from the Cantor space modulo null sets.** There
is a measurable map `q : α → ℕ → Bool` such that every measurable set agrees almost everywhere with
the preimage of a measurable set. Adapted from Tau Ceti PR #55876 by elorist. -/
theorem exists_measurable_forall_ae_eq_preimage [SigmaFinite μ] [IsSeparable μ] :
    ∃ q : α → ℕ → Bool, Measurable q ∧
      ∀ s, MeasurableSet s → ∃ t, MeasurableSet t ∧ q ⁻¹' t =ᵐ[μ] s := by
  obtain ⟨A, hAm, -, hcompl, hgen⟩ := exists_seq_ae_generateFrom (μ := μ)
  obtain ⟨q, hq, hqA⟩ :=
    (countable_range A).exists_measurable_comap_eq_generateFrom (forall_mem_range.2 hAm)
  -- The complement of `⋃ n, A n` is null: its pieces of finite measure are null.
  have hnull : μ (⋃ n, A n)ᶜ = 0 := by
    rw [← inter_univ (⋃ n, A n)ᶜ, ← iUnion_spanningSets μ, inter_iUnion]
    refine measure_iUnion_null fun k ↦ (hcompl _ inter_subset_left).resolve_right ?_
    exact ne_top_of_le_ne_top (measure_spanningSets_lt_top μ k).ne
      (measure_mono inter_subset_right)
  have hrestrict : μ.restrict (⋃ n, A n) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hnull)
  refine ⟨q, hq, fun s hs ↦ ?_⟩
  obtain ⟨u, hu, hsu⟩ := hgen s hs
  rw [← hqA] at hu
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hu
  exact ⟨t, ht, hrestrict ▸ hsu.symm⟩

end TauCeti
