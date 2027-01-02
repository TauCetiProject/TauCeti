/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Regularity under almost everywhere continuous maps, finite sums and absolute continuity

An almost everywhere measurable map that is continuous on a set of full measure sends an inner
regular measure to an inner regular measure. Global continuity is unnecessary: compact approximation
can be performed inside the set where the map is continuous. This applies, for example, to
spectral character assignments whose exceptional set has measure zero.

Outer regularity and weak regularity are preserved by finite sums of measures, complementing
Mathlib's finite-sum instances for inner regularity. An open set approximating a sum from outside
is the intersection of open sets approximating the summands, and a set approximating it from
inside is the union of sets approximating the summands. Weak regularity of a finite sum is what
lets one approximate a function in `L¹` of several finite measures at once by approximating it in
`L¹` of their sum.

Mathlib's `MeasurableSet.exists_isCompact_isClosed_lt_add` approximates a measurable set of finite
measure from inside by compact closed sets. This extends to null measurable sets
(`MeasureTheory.NullMeasurableSet.exists_isCompact_isClosed_lt_add`), so a null measurable set of
finite measure has a compact closed subset of at least half its measure.

For a σ-finite measure that is inner regular for compact sets on sets of finite measure, such as
an additive Haar measure, every null measurable set contains a σ-compact subset of full measure
(`MeasureTheory.NullMeasurableSet.exists_isSigmaCompact_subset_ae_eq`). This reduces statements
about measurable sets to statements about compact sets, up to a null set.

If countably many measurable sets have a union of finite measure, then finitely many compact sets,
each contained in one of them, exhaust the union up to arbitrarily small measure
(`MeasureTheory.exists_finset_isCompact_measure_iUnion_sdiff_lt`). If the given sets are disjoint,
then so are the compact pieces. This is how a measure or a current given by countably many charts is
approximated by finitely many compact charts.

For a weakly regular finite measure, the atoms of a measurable label with finitely many values
contain closed sets whose union has complement of arbitrarily small measure
(`Measurable.exists_isClosed_measure_compl_iUnion_le`). This is the closed approximation of a
finite partition used in the proof of Goodwyn's inequality between measure-theoretic and
topological entropy.

A finite measure `ν` absolutely continuous with respect to a finite measure `μ` inherits the
regularity of `μ`. By the `ε`–`δ` form of absolute continuity
(`MeasureTheory.Measure.AbsolutelyContinuous.exists_pos_measure_lt_of_measure_lt`), a set `K ⊆ U`
or `U ⊇ A` approximating in `μ`-measure leaves a difference of small `ν`-measure. So every
compact or closed inner approximation, and every open outer approximation, for `μ` is one for
`ν`. In particular, on a compact Hausdorff space with its Borel σ-algebra, a finite measure
absolutely continuous with respect to a finite regular measure is regular. Since `ν ≤ c • μ`
implies `ν ≪ μ` (`MeasureTheory.Measure.absolutelyContinuous_of_le_smul`), the same holds for a
measure dominated by a multiple of a finite regular measure. This is how regularity is checked for
measures given only through a domination bound, such as the variation of a sum of scalar measures.

## Main results

* `MeasureTheory.Measure.InnerRegular.map_of_continuousOn`: pushforward of an inner regular
  measure along an almost everywhere measurable map continuous on a set of full measure.
* `MeasureTheory.Measure.InnerRegular.of_map_of_isInducing`: a measure is inner regular if its
  pushforward along a topologically inducing map is inner regular and carried by the range.
* `MeasureTheory.Measure.AbsolutelyContinuous.innerRegularWRT`: transfer of inner regularity with
  respect to measurable approximating sets.
* `MeasureTheory.Measure.AbsolutelyContinuous.outerRegular`,
  `MeasureTheory.Measure.AbsolutelyContinuous.weaklyRegular`,
  `MeasureTheory.Measure.AbsolutelyContinuous.innerRegularCompactLTTop`,
  `MeasureTheory.Measure.AbsolutelyContinuous.innerRegular`,
  `MeasureTheory.Measure.AbsolutelyContinuous.regular`: a finite measure absolutely continuous
  with respect to a finite measure inherits each regularity property.
* `MeasureTheory.Measure.OuterRegular.finsetSum`, `MeasureTheory.Measure.WeaklyRegular.finsetSum`:
  a finite sum of outer (weakly) regular measures is outer (weakly) regular.
* `MeasureTheory.Measure.Regular.add`: the sum of two regular measures is regular.
* `MeasureTheory.Measure.OuterRegular.exists_isOpen_superset_forall_measure_sdiff_inter_le`:
  an open approximation with local bounds on the excess over a measurable hull.
* `MeasureTheory.Measure.OuterRegular.le_of_isOpen`: domination by an outer regular measure
  can be checked on open sets.
* `MeasureTheory.Measure.le_of_forall_isCompact_subset`: domination of an inner regular measure
  carried by `U` can be checked on compact subsets of `U`.
* `MeasureTheory.Measure.OuterRegular.exists_isGδ_superset_measure_eq_zero`: a null set of an outer
  regular measure is contained in a null `Gδ` set.
* `MeasureTheory.Measure.InnerRegularCompactLTTop.comap'`: compact inner regularity on sets of
  finite measure pulls back along an open embedding between Borel spaces.
* `MeasureTheory.Measure.InnerRegularCompactLTTop.map_ofMul`: compact inner regularity on sets of
  finite measure transfers to `Additive α` for Borel spaces.
* `MeasureTheory.NullMeasurableSet.exists_isCompact_isClosed_lt_add`: a null measurable set of
  finite measure is approximated from inside by a compact closed set.
* `MeasureTheory.NullMeasurableSet.exists_isCompact_isClosed_measure_le_two_mul`: a null measurable
  set of finite measure has a compact closed subset of at least half its measure.
* `MeasureTheory.NullMeasurableSet.exists_isSigmaCompact_subset_ae_eq`: a null measurable set
  contains a σ-compact subset of full measure.
* `MeasureTheory.exists_finset_isCompact_measure_iUnion_sdiff_lt`: finitely many compact pieces
  exhaust a countable union of finite measure, up to arbitrarily small measure.
* `IsSigmaCompact.exists_isCompact_subset_measure_ne_zero`: a σ-compact set of nonzero measure
  contains a compact set of nonzero measure, for every measure.
* `MeasureTheory.Measure.MutuallySingular.exists_isCompact_subset_isOpen`: mutually singular
  measures are separated by a compact set and an open set containing it.
* `MeasureTheory.Measure.dirac.innerRegular`: a Dirac measure is inner regular.
* `MeasureTheory.Measure.dirac.regular`: a Dirac measure on a `T1` space is regular.
* `Measurable.exists_isClosed_measure_compl_iUnion_le`: for a weakly regular finite measure, every
  atom `a ⁻¹' {i}` of a measurable label `a` into a finite type contains a closed set `F i`, with
  `μ (⋃ i, F i)ᶜ` arbitrarily small.
* `MeasurableSet.exists_isClosed_isOpen_measureReal_sdiff_lt`: for a weakly regular measure, a
  measurable set of finite measure lies between a closed and an open set of nearly the same measure.

## Provenance

The proof of `MeasureTheory.Measure.InnerRegularWRT.add` is adapted from the anonymous
`InnerRegular (μ + ν)` instance in Mathlib's `Mathlib/MeasureTheory/Measure/Regular.lean`,
generalized from compact sets to any property of sets stable under binary unions.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), §2.18 and Theorem 6.11.
* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley
  (1999), Theorem 3.5 and §7.1.
* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, §4.6.3, pp. 122–123.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- An almost everywhere measurable map that is continuous on a set of full measure preserves
inner regularity. Unlike `Measure.InnerRegular.map_of_continuous`, no Borel, separation,
countability or finiteness assumption is required. -/
protected theorem InnerRegular.map_of_continuousOn [TopologicalSpace α] {β : Type*}
    [MeasurableSpace β] [TopologicalSpace β] [μ.InnerRegular] {f : α → β} {s : Set α}
    (hf : AEMeasurable f μ) (hcont : ContinuousOn f s) (hmem : ∀ᵐ x ∂μ, x ∈ s) :
    (μ.map f).InnerRegular := by
  have hreg : μ.InnerRegularWRT (fun K ↦ IsCompact K ∧ K ⊆ s) (NullMeasurableSet · μ) := by
    intro t ht r hr
    have hs : NullMeasurableSet s μ := (NullMeasurableSet.of_null hmem).of_compl
    obtain ⟨u, hut, hu, hμu⟩ := (ht.inter hs).exists_measurable_subset_ae_eq
    rw [← μ.measure_inter_eq_of_ae hmem, inter_comm, ← measure_congr hμu] at hr
    obtain ⟨K, hKu, hK, hrK⟩ := hu.exists_lt_isCompact hr
    exact ⟨K, (hKu.trans hut).trans inter_subset_left,
      ⟨hK, (hKu.trans hut).trans inter_subset_right⟩, hrK⟩
  exact ⟨hreg.map hf (fun _ ht ↦ hf.nullMeasurableSet_preimage ht)
    (fun _ hK ↦ hK.1.image_of_continuousOn (hcont.mono hK.2)) (fun _ ht ↦ ht)⟩

/-- Inner regularity is reflected by a topologically inducing map `f` between Borel spaces whose
range has full measure for the pushforward. The range of `f` need not be measurable. -/
protected theorem InnerRegular.of_map_of_isInducing [TopologicalSpace α] [BorelSpace α]
    {β : Type*} [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β] {f : α → β}
    (hf : Topology.IsInducing f) [(μ.map f).InnerRegular] (h : ∀ᵐ y ∂μ.map f, y ∈ range f) :
    μ.InnerRegular where
  innerRegular U hU r hr := by
    have hmeas : Measurable f := hf.continuous.measurable
    have hpre {s : Set α} (hs : MeasurableSet s) : ∃ t, MeasurableSet t ∧ f ⁻¹' t = s := by
      rwa [BorelSpace.measurable_eq (X := α), ← hf.comap_borel,
        ← BorelSpace.measurable_eq (X := β), MeasurableSpace.measurableSet_comap] at hs
    obtain ⟨C, hC, rfl⟩ := hpre hU
    -- Remove from `C` a measurable null set containing the complement of the range.
    let N : Set β := toMeasurable (μ.map f) (range f)ᶜ
    have hN : μ.map f N = 0 := (measure_toMeasurable _).trans (mem_ae_iff.1 h)
    rw [← map_apply hmeas hC, ← measure_sdiff_null hN] at hr
    obtain ⟨K, hKC, hK, hrK⟩ :=
      (hC.diff (measurableSet_toMeasurable _ _)).exists_lt_isCompact hr
    have hKrange : K ⊆ range f := fun y hy ↦ not_not.1 fun hy' ↦
      (hKC hy).2 (subset_toMeasurable _ _ hy')
    refine ⟨f ⁻¹' K, preimage_mono (hKC.trans sdiff_subset), hf.isCompact_preimage' hK hKrange,
      hrK.trans_le ?_⟩
    -- `K` need not be measurable, so compare it with a measurable cover of `f ⁻¹' K`.
    obtain ⟨D, hD, hDK⟩ := hpre (measurableSet_toMeasurable μ (f ⁻¹' K))
    calc μ.map f K ≤ μ.map f D := measure_mono fun y hy ↦ by
          obtain ⟨x, rfl⟩ := hKrange hy
          exact hDK.symm.subset (subset_toMeasurable _ _ hy)
      _ = μ (f ⁻¹' K) := by rw [map_apply hmeas hD, hDK, measure_toMeasurable]

/-- If two measures are inner regular for a property `p` of sets stable under binary unions, then
so is their sum. The proof is adapted from Mathlib's `InnerRegular (μ + ν)` instance. -/
theorem InnerRegularWRT.add {p q : Set α → Prop} (hp : ∀ s t, p s → p t → p (s ∪ t))
    (hμ : μ.InnerRegularWRT p q) (hν : ν.InnerRegularWRT p q) : (μ + ν).InnerRegularWRT p q := by
  intro U hU r hr
  rw [add_apply] at hr
  rcases eq_or_ne (μ U) 0 with h | h
  · rw [h, zero_add] at hr
    obtain ⟨K, hKU, hK, hrK⟩ := hν hU r hr
    exact ⟨K, hKU, hK, hrK.trans_le (by simp)⟩
  rcases eq_or_ne (ν U) 0 with h' | h'
  · rw [h', add_zero] at hr
    obtain ⟨K, hKU, hK, hrK⟩ := hμ hU r hr
    exact ⟨K, hKU, hK, hrK.trans_le (by simp)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_lt_add_of_lt_add hr h h'
  obtain ⟨K, hKU, hK, haK⟩ := hμ hU a ha
  obtain ⟨L, hLU, hL, hbL⟩ := hν hU b hb
  refine ⟨K ∪ L, union_subset hKU hLU, hp K L hK hL, hab.trans_le ?_⟩
  rw [add_apply]
  calc a + b ≤ μ K + ν L := add_le_add haK.le hbL.le
    _ ≤ μ (K ∪ L) + ν (K ∪ L) := by gcongr <;> simp

variable [TopologicalSpace α]

/-- Let `μ` be an outer regular measure. Consider a countable family of triples `(C n, W n, e n)`
with `C n` of finite measure, `W n` open and `e n > 0`. The part of a set `A` in the
union of the sets `C n ∩ W n` has an open neighborhood `U` such that, for every set `B`, the
measure of the part of `U` in `B` outside the measurable hull of `A` is at most any common upper
bound `b` of the numbers `e n` for which `W n` meets `B`. -/
theorem OuterRegular.exists_isOpen_superset_forall_measure_sdiff_inter_le [OuterRegular μ]
    {ι : Type*} [Countable ι] {C W : ι → Set α} {e : ι → ℝ≥0∞}
    (hC : ∀ n, μ (C n) ≠ ∞) (hW : ∀ n, IsOpen (W n)) (he : ∀ n, e n ≠ 0)
    (A : Set α) :
    ∃ U, IsOpen U ∧ A ∩ ⋃ n, C n ∩ W n ⊆ U ∧ ∀ (B : Set α) (b : ℝ≥0∞),
      (∀ n, (W n ∩ B).Nonempty → e n ≤ b) → μ ((U \ toMeasurable μ A) ∩ B) ≤ b := by
  set H := toMeasurable μ A
  obtain ⟨c, hc, hc₁⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero ι
  -- open sets `V n` around `H ∩ C n` with small excess
  choose V hHV hV _ hμV using fun n ↦ ((measurableSet_toMeasurable μ A).inter
    (measurableSet_toMeasurable μ (C n))).exists_isOpen_sdiff_lt
    (measure_ne_top_of_subset inter_subset_right (by rw [measure_toMeasurable]; exact hC n))
    (mul_ne_zero (hc n).ne' (he n))
  refine ⟨⋃ n, V n ∩ W n, isOpen_iUnion fun n ↦ (hV n).inter (hW n),
    fun y ⟨hyA, hy⟩ ↦ ?_, fun B b hb ↦ ?_⟩
  · obtain ⟨n, hyC, hyW⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2
      ⟨n, hHV n ⟨subset_toMeasurable μ A hyA, subset_toMeasurable μ (C n) hyC⟩, hyW⟩
  have hn (n : ι) : μ (((V n ∩ W n) \ H) ∩ B) ≤ c n * b := by
    rcases (W n ∩ B).eq_empty_or_nonempty with hWB | hWB
    · have hempty : ((V n ∩ W n) \ H) ∩ B = ∅ :=
        subset_empty_iff.1 fun y hy ↦ hWB.subset ⟨hy.1.1.2, hy.2⟩
      simp [hempty]
    calc μ (((V n ∩ W n) \ H) ∩ B) ≤ μ (V n \ (H ∩ toMeasurable μ (C n))) :=
          measure_mono fun y hy ↦ ⟨hy.1.1.1, fun h ↦ hy.1.2 h.1⟩
      _ ≤ c n * e n := (hμV n).le
      _ ≤ c n * b := by gcongr; exact hb n hWB
  rw [iUnion_sdiff, iUnion_inter]
  calc μ (⋃ n, ((V n ∩ W n) \ H) ∩ B) ≤ ∑' n, c n * b :=
        (measure_iUnion_le _).trans (tsum_le_tsum hn)
    _ ≤ b := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' hc₁.le

/-- If `ν` is outer regular, then domination by `ν` can be checked on open sets. -/
theorem OuterRegular.le_of_isOpen [OuterRegular ν] (h : ∀ U, IsOpen U → μ U ≤ ν U) : μ ≤ ν := by
  refine Measure.le_iff'.2 fun A ↦ ?_
  rw [A.measure_eq_iInf_isOpen ν]
  exact le_iInf₂ fun U hAU ↦ le_iInf fun hU ↦ (measure_mono hAU).trans (h U hU)

/-- A null set for an outer regular measure is contained in a null `Gδ` set. -/
theorem OuterRegular.exists_isGδ_superset_measure_eq_zero [OuterRegular μ] {s : Set α}
    (hs : μ s = 0) : ∃ t, s ⊆ t ∧ IsGδ t ∧ μ t = 0 := by
  choose U hsU hUo hU using fun n : ℕ =>
    s.exists_isOpen_lt_of_lt (μ := μ) ((n : ℝ≥0∞) + 1)⁻¹ (by simp [hs])
  refine ⟨⋂ n, U n, subset_iInter hsU, .iInter_of_isOpen hUo, ?_⟩
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_inv_nat_nhds_zero.comp
    (Filter.tendsto_add_atTop_nat 1)) fun n => ?_) zero_le
  simpa using (measure_mono (iInter_subset U n)).trans (hU n).le

/-- The sum of two outer regular measures is outer regular. -/
instance OuterRegular.add [OuterRegular μ] [OuterRegular ν] : OuterRegular (μ + ν) where
  outerRegular s _ r hr := by
    rw [gt_iff_lt, add_apply] at hr
    obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_add_lt_of_add_lt hr
    obtain ⟨U, hsU, hU, hμU⟩ := s.exists_isOpen_lt_of_lt a ha
    obtain ⟨V, hsV, hV, hνV⟩ := s.exists_isOpen_lt_of_lt b hb
    refine ⟨U ∩ V, subset_inter hsU hsV, hU.inter hV, ?_⟩
    rw [add_apply]
    calc μ (U ∩ V) + ν (U ∩ V) ≤ μ U + ν V := by gcongr <;> simp
      _ < r := (ENNReal.add_lt_add hμU hνV).trans hab

/-- The sum of two weakly regular measures is weakly regular. -/
instance WeaklyRegular.add [WeaklyRegular μ] [WeaklyRegular ν] : WeaklyRegular (μ + ν) where
  innerRegular := WeaklyRegular.innerRegular.add (fun _ _ ↦ IsClosed.union)
    WeaklyRegular.innerRegular

/-- The sum of two regular measures is regular. -/
instance Regular.add [Regular μ] [Regular ν] : Regular (μ + ν) where
  lt_top_of_isCompact _ hK := by
    rw [add_apply]
    exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩
  innerRegular := Regular.innerRegular.add (fun _ _ ↦ IsCompact.union) Regular.innerRegular

/-- A finite sum of outer regular measures is outer regular. -/
instance OuterRegular.finsetSum {ι : Type*} {μ : ι → Measure α} [∀ i, OuterRegular (μ i)]
    (s : Finset ι) : OuterRegular (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance

/-- A finite sum of weakly regular measures is weakly regular. -/
instance WeaklyRegular.finsetSum {ι : Type*} {μ : ι → Measure α} [∀ i, WeaklyRegular (μ i)]
    (s : Finset ι) : WeaklyRegular (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance

/-- Compact inner regularity on measurable sets of finite measure pulls back along an open
embedding between Borel spaces, complementing `Measure.InnerRegular.comap'` and
`Measure.Regular.comap'`. -/
protected theorem InnerRegularCompactLTTop.comap' {β : Type*} [BorelSpace α]
    {mβ : MeasurableSpace β} [TopologicalSpace β] [BorelSpace β] (μ : Measure β)
    [hμ : μ.InnerRegularCompactLTTop] {f : α → β} (hf : Topology.IsOpenEmbedding f) :
    (μ.comap f).InnerRegularCompactLTTop where
  innerRegular :=
    hμ.innerRegular.comap hf.measurableEmbedding
      (fun s ⟨hs, htop⟩ ↦ ⟨hf.measurableEmbedding.measurableSet_image' hs, by
        rwa [← hf.measurableEmbedding.comap_apply]⟩)
      (fun _ hKrange hK ↦ hf.isInducing.isCompact_preimage' hK hKrange)

/-- Pushing forward a compactly inner regular measure on a Borel space to `Additive α` preserves
compact inner regularity on sets of finite measure. -/
instance InnerRegularCompactLTTop.map_ofMul [BorelSpace α] [μ.InnerRegularCompactLTTop] :
    (μ.map Additive.ofMul).InnerRegularCompactLTTop :=
  .map_of_continuous continuous_ofMul

/-- A Dirac measure is inner regular: a measurable set containing the point contains the compact
singleton, which carries the full mass. On an `R₁` space with its Borel σ-algebra, Mathlib's
instances upgrade this to regularity of the finite measure `dirac x`. -/
instance dirac.innerRegular (x : α) : (dirac x).InnerRegular where
  innerRegular U hU r hr := by
    by_cases hx : x ∈ U
    · exact ⟨{x}, singleton_subset_iff.2 hx, isCompact_singleton,
        by rwa [dirac_apply_of_mem (mem_singleton x), ← dirac_apply_of_mem hx]⟩
    · simp [dirac_apply' x hU, hx] at hr

/-- Dirac masses on a `T1` space are regular. -/
instance dirac.regular [OpensMeasurableSpace α] [T1Space α] (x : α) : (dirac x).Regular where
  outerRegular A hA r hr := by
    by_cases hx : x ∈ A
    · exact ⟨univ, subset_univ _, isOpen_univ, by simpa [dirac_apply' x hA, hx] using hr⟩
    · refine ⟨{x}ᶜ, fun y hy hyx ↦ hx (hyx ▸ hy), isOpen_compl_singleton, ?_⟩
      simpa [dirac_apply' x hA, hx, dirac_apply' x (measurableSet_singleton x).compl] using hr
  innerRegular := (dirac.innerRegular x).innerRegular.trans
    (InnerRegularWRT.of_imp fun _ hU ↦ hU.measurableSet)

end MeasureTheory.Measure

namespace MeasureTheory.Measure.AbsolutelyContinuous

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- A finite measure absolutely continuous with respect to `μ` inherits inner regularity of `μ`
with respect to `p` on sets satisfying `q`, provided the approximating `p`-sets are `μ`-null
measurable and `q`-sets have finite `μ`-measure. -/
theorem innerRegularWRT [IsFiniteMeasure ν] (h : ν ≪ μ) {p q : Set α → Prop}
    (H : μ.InnerRegularWRT p q) (hp : ∀ K, p K → NullMeasurableSet K μ)
    (hq : ∀ U, q U → μ U ≠ ∞) : ν.InnerRegularWRT p q := by
  intro U hU r hr
  obtain ⟨δ, hδ, hδν⟩ := h.exists_pos_measure_lt_of_measure_lt (tsub_pos_of_lt hr).ne'
  have hμU : μ U ≠ 0 := fun h0 ↦ (pos_of_gt hr).ne' (h h0)
  obtain ⟨K, hKU, hpK, hK⟩ := H hU _ (ENNReal.sub_lt_self (hq U hU) hμU hδ.ne')
  refine ⟨K, hKU, hpK, lt_of_tsub_lt_tsub_left (le_measure_sdiff.trans_lt (hδν _ ?_))⟩
  exact measure_sdiff_lt_of_lt_add (hp K hpK) hKU
    (ne_top_of_le_ne_top (hq U hU) (measure_mono hKU))
    (ENNReal.lt_add_of_sub_lt_right (Or.inl (hq U hU)) hK)

variable [TopologicalSpace α] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- A finite measure absolutely continuous with respect to a finite outer regular measure is
outer regular. -/
theorem outerRegular [μ.OuterRegular] (h : ν ≪ μ) : ν.OuterRegular := by
  refine ⟨fun A hA r hr ↦ ?_⟩
  obtain ⟨δ, hδ, hδν⟩ := h.exists_pos_measure_lt_of_measure_lt (tsub_pos_of_lt hr).ne'
  obtain ⟨U, hAU, hU, -, hμU⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top μ A) hδ.ne'
  exact ⟨U, hAU, hU, lt_of_tsub_lt_tsub_right (le_measure_sdiff.trans_lt (hδν _ hμU))⟩

/-- A finite measure absolutely continuous with respect to a finite weakly regular measure is
weakly regular. -/
theorem weaklyRegular [OpensMeasurableSpace α] [μ.WeaklyRegular] (h : ν ≪ μ) :
    ν.WeaklyRegular where
  __ := h.outerRegular
  innerRegular := h.innerRegularWRT WeaklyRegular.innerRegular
    (fun _ hK ↦ hK.measurableSet.nullMeasurableSet) fun U _ ↦ measure_ne_top μ U

omit [IsFiniteMeasure ν] in
/-- On an `R₁` space with its Borel σ-algebra, a measure absolutely continuous with
respect to a finite measure that is inner regular for compact sets is inner regular for compact
sets. Compact inner approximation holds on every measurable set of finite measure. -/
theorem innerRegularCompactLTTop [BorelSpace α] [R1Space α] [μ.InnerRegularCompactLTTop]
    (h : ν ≪ μ) : ν.InnerRegularCompactLTTop := by
  -- Closures of compact sets are compact and closed, so measurable, approximating sets.
  have H : μ.InnerRegularWRT (fun K ↦ IsCompact K ∧ IsClosed K) MeasurableSet :=
    fun U hU _ hr ↦
      let ⟨K, hKU, hK, hrK⟩ := hU.exists_lt_isCompact_of_ne_top (measure_ne_top μ U) hr
      ⟨closure K, hK.closure_subset_measurableSet hU hKU, ⟨hK.closure, isClosed_closure⟩,
        hrK.trans_le (measure_mono subset_closure)⟩
  refine ⟨fun U ⟨hU, hUtop⟩ r hr ↦ ?_⟩
  have : IsFiniteMeasure (ν.restrict U) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hUtop.lt_top⟩
  have hac : ν.restrict U ≪ μ :=
    (Measure.restrict_le_self (μ := ν) (s := U)).absolutelyContinuous.trans h
  obtain ⟨K, hKU, ⟨hK, -⟩, hrK⟩ := (hac.innerRegularWRT H
    (fun _ hK ↦ hK.2.measurableSet.nullMeasurableSet) fun V _ ↦ measure_ne_top μ V)
    hU r (by rwa [restrict_apply_self])
  exact ⟨K, hKU, hK, by rwa [restrict_eq_self _ hKU] at hrK⟩

/-- On an `R₁` space with its Borel σ-algebra, a finite measure absolutely continuous with
respect to a finite inner regular measure is inner regular. -/
theorem innerRegular [BorelSpace α] [R1Space α] [μ.InnerRegular] (h : ν ≪ μ) :
    ν.InnerRegular :=
  have := h.innerRegularCompactLTTop
  inferInstance

/-- On an `R₁` space with its Borel σ-algebra, for example a compact Hausdorff space, a finite
measure absolutely continuous with respect to a finite regular measure is regular. -/
theorem regular [BorelSpace α] [R1Space α] [μ.Regular] (h : ν ≪ μ) : ν.Regular :=
  have := h.innerRegularCompactLTTop
  inferInstance

end MeasureTheory.Measure.AbsolutelyContinuous

namespace MeasureTheory.Measure.MutuallySingular

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {μ ν : Measure α}

/-- **Separating mutually singular measures.** If `ν ⟂ₘ μ`, with `ν` finite and inner regular for
compact sets and `μ` outer regular, then for `ε₁ ε₂ ≠ 0` there are a compact `K` carrying all of
the mass of `ν` up to `ε₁` and an open `U ⊇ K` with `μ U < ε₂`. -/
theorem exists_isCompact_subset_isOpen [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    [μ.OuterRegular] (h : ν ⟂ₘ μ) {ε₁ ε₂ : ℝ≥0∞} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) :
    ∃ K U : Set α, IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧ ν univ < ν K + ε₁ ∧ μ U < ε₂ := by
  obtain ⟨s, hs, hνs, hμs⟩ := h
  obtain ⟨K, hKs, hKc, hνK⟩ := hs.compl.exists_isCompact_lt_add (μ := ν) (measure_ne_top _ _) hε₁
  obtain ⟨U, hKU, hUo, hμU⟩ := K.exists_isOpen_lt_of_lt (μ := μ) ε₂
    ((measure_mono_null hKs hμs).trans_lt (pos_iff_ne_zero.2 hε₂))
  refine ⟨K, U, hKc, hUo, hKU, ?_, hμU⟩
  calc ν univ ≤ ν s + ν sᶜ := measure_univ_le_add_compl s
    _ = ν sᶜ := by rw [hνs, zero_add]
    _ < ν K + ε₁ := hνK

end MeasureTheory.Measure.MutuallySingular

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]

/-- If `μ` is inner regular for finite measure sets with respect to compact sets, then every null
measurable set of finite measure is approximated from inside by a compact closed set. -/
theorem NullMeasurableSet.exists_isCompact_isClosed_lt_add [BorelSpace α] [R1Space α]
    {μ : Measure α} [μ.InnerRegularCompactLTTop] {s : Set α} (hs : NullMeasurableSet s μ)
    (hs' : μ s ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ s, IsCompact K ∧ IsClosed K ∧ μ s < μ K + ε := by
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨K, hKt, hK, hKcl, hμ⟩ :=
    ht.exists_isCompact_isClosed_lt_add (measure_ne_top_of_subset hts hs') hε
  exact ⟨K, hKt.trans hts, hK, hKcl, by rwa [← measure_congr hst]⟩

/-- If `μ` is inner regular for finite measure sets with respect to compact sets, then every null
measurable set of finite measure has a compact closed subset of at least half its measure. -/
theorem NullMeasurableSet.exists_isCompact_isClosed_measure_le_two_mul [BorelSpace α] [R1Space α]
    {μ : Measure α} [μ.InnerRegularCompactLTTop] {s : Set α} (hs : NullMeasurableSet s μ)
    (hs' : μ s ≠ ∞) :
    ∃ K ⊆ s, IsCompact K ∧ IsClosed K ∧ μ s ≤ 2 * μ K := by
  rcases eq_or_ne (μ s) 0 with hs₀ | hs₀
  · exact ⟨∅, empty_subset s, isCompact_empty, isClosed_empty, by simp [hs₀]⟩
  obtain ⟨K, hKs, hK, hKcl, hμ⟩ :=
    hs.exists_isCompact_isClosed_lt_add hs' (ENNReal.half_pos hs₀).ne'
  refine ⟨K, hKs, hK, hKcl, ?_⟩
  have h : μ s / 2 ≤ μ K := by
    nth_rw 1 [← ENNReal.add_halves (μ s)] at hμ
    exact (lt_of_add_lt_add_right hμ).le
  calc μ s = 2 * (μ s / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * μ K := by gcongr

/-- **Null measurable sets are σ-compact up to a null set.** For a σ-finite measure that is inner
regular for compact sets on sets of finite measure, every null measurable set `s` contains a
σ-compact set `t` that is almost everywhere equal to `s`. -/
theorem NullMeasurableSet.exists_isSigmaCompact_subset_ae_eq [OpensMeasurableSpace α] [T2Space α]
    {μ : Measure α} [SigmaFinite μ] [μ.InnerRegularCompactLTTop] {s : Set α}
    (hs : NullMeasurableSet s μ) : ∃ t ⊆ s, IsSigmaCompact t ∧ t =ᵐ[μ] s := by
  obtain ⟨u, hus, hu, hsu⟩ := hs.exists_measurable_subset_ae_eq
  -- Approximate `u ∩ spanningSets μ n` from inside by a compact set up to measure `k⁻¹`.
  have h (n k : ℕ) : ∃ K ⊆ u ∩ spanningSets μ n, IsCompact K ∧
      μ ((u ∩ spanningSets μ n) \ K) < (k : ℝ≥0∞)⁻¹ :=
    (hu.inter (measurableSet_spanningSets μ n)).exists_isCompact_sdiff_lt
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  choose K hKu hK hKμ using h
  set t := ⋃ p : ℕ × ℕ, K p.1 p.2
  have htu : t ⊆ u := iUnion_subset fun p ↦ (hKu p.1 p.2).trans inter_subset_left
  have hnull : μ (u \ t) = 0 := by
    refine measure_mono_null (t := ⋃ n, (u ∩ spanningSets μ n) \ t) (fun x hx ↦ ?_)
      (measure_iUnion_null fun n ↦ ?_)
    · obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      exact mem_iUnion.2 ⟨n, ⟨hx.1, hn⟩, hx.2⟩
    · refine nonpos_iff_eq_zero.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun k ↦ ?_)
      exact (measure_mono (sdiff_subset_sdiff_right
        (subset_iUnion (fun p : ℕ × ℕ ↦ K p.1 p.2) (n, k)))).trans (hKμ n k).le
  refine ⟨t, htu.trans hus, isSigmaCompact_iUnion_of_isCompact _ fun p ↦ hK p.1 p.2, ?_⟩
  exact (ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 htu], hnull⟩).trans hsu

/-- **Finitely many compact pieces exhaust a countable union.** If `μ` is inner regular for compact
sets and the union of the countably many measurable sets `A i` has finite measure, then for every
`ε > 0` there are compact sets `C i ⊆ A i` and a finite set `s` of indices such that the part of the
union outside `⋃ i ∈ s, C i` has measure less than `ε`. -/
theorem exists_finset_isCompact_measure_iUnion_sdiff_lt {X ι : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [Countable ι] {μ : Measure X}
    [μ.InnerRegularCompactLTTop] {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hμ : μ (⋃ i, A i) ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C : ι → Set X) (s : Finset ι), (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ A i) ∧
      μ ((⋃ i, A i) \ ⋃ i ∈ s, C i) < ε := by
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε ι
  choose C hCA hC hCδ using fun i ↦ (hA i).exists_isCompact_sdiff_lt
    (ne_top_of_le_ne_top hμ (measure_mono (subset_iUnion A i))) (hδ i).ne'
  have hlt : μ ((⋃ i, A i) \ ⋃ i, C i) < ε :=
    calc μ ((⋃ i, A i) \ ⋃ i, C i) ≤ μ (⋃ i, A i \ C i) := by
          refine measure_mono ?_
          rw [iUnion_sdiff]
          exact iUnion_mono fun i ↦ sdiff_subset_sdiff_right (subset_iUnion C i)
      _ ≤ ∑' i, δ i := (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ (hCδ i).le)
      _ < ε := hδε
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun s : Finset ι ↦ (⋃ i, A i) \ ⋃ i ∈ s, C i)
    (fun s ↦ ((MeasurableSet.iUnion hA).diff
      (s.measurableSet_biUnion fun i _ ↦ (hC i).measurableSet)).nullMeasurableSet)
    (fun _ _ h ↦ sdiff_subset_sdiff_right (biUnion_subset_biUnion_left h))
    ⟨∅, by simpa using hμ⟩
  rw [← sdiff_iUnion, ← iUnion_eq_iUnion_finset] at hlim
  obtain ⟨s, hs⟩ := (hlim.eventually_lt_const hlt).exists
  exact ⟨C, s, hC, hCA, hs⟩

/-- An inner regular measure `ν` carried by a set `U` is at most `ρ` as soon as `ν K ≤ ρ K` for
every compact `K ⊆ U`. -/
theorem Measure.le_of_forall_isCompact_subset {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {ν ρ : Measure X} [ν.InnerRegular] {U : Set X} (hν : ν Uᶜ = 0)
    (h : ∀ K ⊆ U, IsCompact K → ν K ≤ ρ K) : ν ≤ ρ := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hV : (toMeasurable ν Uᶜ)ᶜ ⊆ U := compl_subset_comm.1 (subset_toMeasurable ν Uᶜ)
  have hνV : ν (toMeasurable ν Uᶜ)ᶜᶜ = 0 := by rwa [compl_compl, measure_toMeasurable]
  rw [← measure_inter_conull hνV,
    (hs.inter (measurableSet_toMeasurable ν Uᶜ).compl).measure_eq_iSup_isCompact]
  exact iSup₂_le fun K hK ↦ iSup_le fun hKc ↦
    (h K (hK.trans (inter_subset_right.trans hV)) hKc).trans
      (measure_mono (hK.trans inter_subset_left))

end MeasureTheory

/-- A σ-compact set of nonzero measure contains a compact set of nonzero measure. The measure is
arbitrary: no regularity is needed. -/
theorem IsSigmaCompact.exists_isCompact_subset_measure_ne_zero {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} {s : Set α} (hs : IsSigmaCompact s) (h : μ s ≠ 0) :
    ∃ K ⊆ s, IsCompact K ∧ μ K ≠ 0 := by
  obtain ⟨K, hK, rfl⟩ := hs
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null h
  exact ⟨K n, subset_iUnion K n, hK n, hn.ne'⟩

/-- A measurable set of finite measure lies between a closed set and an open set of nearly the same
measure, for a weakly regular measure. -/
theorem MeasurableSet.exists_isClosed_isOpen_measureReal_sdiff_lt {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.WeaklyRegular] {A : Set X}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) {η : ℝ} (hη : 0 < η) :
    ∃ K U, IsClosed K ∧ IsOpen U ∧ K ⊆ A ∧ A ⊆ U ∧ μ.real (A \ K) < η ∧ μ.real (U \ A) < η := by
  have hη' : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨K, hKA, hK, hAK⟩ := hA.exists_isClosed_sdiff_lt hμA hη'
  obtain ⟨U, hAU, hU, -, hUA⟩ := hA.exists_isOpen_sdiff_lt hμA hη'
  exact ⟨K, U, hK, hU, hKA, hAU, (ENNReal.lt_ofReal_iff_toReal_lt hAK.ne_top).1 hAK,
    (ENNReal.lt_ofReal_iff_toReal_lt hUA.ne_top).1 hUA⟩

namespace Measurable

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

/-- **Closed approximation of a finite partition.** For a weakly regular finite measure on a
topological space with measurable open sets and a measurable label `a` into a finite type, every
`δ > 0` admits closed sets `F i ⊆ a ⁻¹' {i}` whose union misses a set of measure at most `δ`. -/
theorem exists_isClosed_measure_compl_iUnion_le [OpensMeasurableSpace X] [IsFiniteMeasure μ]
    [μ.WeaklyRegular] [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {a : X → ι}
    (ha : Measurable a) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ F : ι → Set X, (∀ i, IsClosed (F i)) ∧ (∀ i, F i ⊆ a ⁻¹' {i}) ∧
      μ (⋃ i, F i)ᶜ ≤ δ := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, fun _ ↦ empty_subset _, ?_⟩
    have : IsEmpty X := ⟨fun x ↦ hι.false (a x)⟩
    simp [Set.univ_eq_empty_iff.2 this]
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
  have hε : δ / Fintype.card ι ≠ 0 := ENNReal.div_ne_zero.2 ⟨hδ, by simp⟩
  choose F hFsub hFc hF using fun i : ι ↦
    (ha (measurableSet_singleton i)).exists_isClosed_sdiff_lt (measure_ne_top μ _) hε
  refine ⟨F, hFc, hFsub, ?_⟩
  have hcover : (⋃ i, F i)ᶜ ⊆ ⋃ i, a ⁻¹' {i} \ F i := fun x hx ↦
    mem_iUnion.2 ⟨a x, rfl, fun h ↦ hx (mem_iUnion.2 ⟨a x, h⟩)⟩
  calc μ (⋃ i, F i)ᶜ ≤ ∑ i, μ (a ⁻¹' {i} \ F i) :=
        (measure_mono hcover).trans (measure_iUnion_fintype_le μ _)
    _ ≤ ∑ _i : ι, δ / Fintype.card ι := Finset.sum_le_sum fun i _ ↦ (hF i).le
    _ = δ := by simp [ENNReal.mul_div_cancel hcard (ENNReal.natCast_ne_top _)]

end Measurable
