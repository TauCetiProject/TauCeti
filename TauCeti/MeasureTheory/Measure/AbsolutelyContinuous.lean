/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.OuterMeasure.AE

/-!
# Absolute continuity: domination by point-charging measures, transfer along maps, and `ε`–`δ`

If a measure gives positive mass to every singleton, every null set is empty. It
therefore dominates any other measure, without a countability or finiteness
assumption. This is useful when a full-support discrete reference is used for
relative entropy. On a countable space it is enough that the reference charge every point
that the other measure charges, since a set is then a countable union of its points.

If `f` pushes `μ` forward to a measure absolutely continuous with respect to `ν`, then every
property holding `ν`-almost everywhere holds at `f x` for `μ`-almost every `x`. Mathlib's
`MeasureTheory.ae_eq_comp'` records the special case of an almost-everywhere equality. In
particular, the law of a variable that almost surely takes values in a countable set is not
absolutely continuous with respect to a measure without atoms, such as Lebesgue measure; this
applies to any function of a finite sum of almost surely integer-valued real variables.

If a finite measure `ν` is absolutely continuous with respect to `μ`, then `ν s` is uniformly
small whenever `μ s` is small. This quantitative form of `ν ≪ μ` holds for an arbitrary
reference measure `μ`: it requires neither σ-finiteness of `μ` nor the existence of a
Radon–Nikodym derivative, and it is equivalent to `ν ≪ μ`. It is what transfers approximation
properties, such as regularity, from `μ` to `ν`. For σ-finite `μ` it suffices that `μ s` be small
inside each set of finite `μ`-measure, since `ν` gives small mass to the complements of an
exhaustion by such sets.

Each summand of a sum of measures is absolutely continuous with respect to the sum, so `μ + ν`
is a common dominating measure for `μ` and `ν`.

If `σ ≪ ν` vanishes on `Z`, a function that agrees `ν`-almost everywhere with one defined piecewise
on `Z` agrees `σ`-almost everywhere with its second branch.

## Main declarations

* `TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero`: a measure positive on every
  singleton dominates every measure.
* `TauCeti.absolutelyContinuous_of_forall_singleton_eq_zero`: on a countable space, `μ ≪ ν` when
  every point null for `ν` is null for `μ`.
* `MeasureTheory.ae_comp_of_map_absolutelyContinuous`: a `ν`-almost-everywhere property holds
  along `f` `μ`-almost everywhere.
* `MeasureTheory.not_absolutelyContinuous_map_of_ae_mem_countable`: a law carried by a countable
  set is not absolutely continuous with respect to a measure without atoms.
* `MeasureTheory.not_absolutelyContinuous_map_comp_sum_of_ae_int`: the same for the law of any
  function of a finite sum of almost surely integer-valued real variables.
* `MeasureTheory.Measure.AbsolutelyContinuous.exists_pos_measure_lt_of_measure_lt`: the `ε`–`δ`
  form of absolute continuity of a finite measure.
* `MeasureTheory.Measure.absolutelyContinuous_iff_forall_exists_pos_measure_lt`: absolute
  continuity of a finite measure is equivalent to its `ε`–`δ` form.
* `MeasureTheory.Measure.absolutelyContinuous_self_add`,
  `MeasureTheory.Measure.absolutelyContinuous_add_self`: `μ ≪ μ + ν` and `ν ≪ μ + ν`.
* `MeasureTheory.Measure.AbsolutelyContinuous.tendsto_measure_zero`: transfer vanishing
  measures of arbitrary families of sets to an absolutely continuous finite measure.
* `MeasureTheory.Measure.AbsolutelyContinuous.tendsto_measure_zero_of_forall_restrict`: the same
  transfer when the measures vanish only inside each set of finite measure of a σ-finite `μ`.
* `MeasureTheory.Measure.AbsolutelyContinuous.ae_eq_of_ae_eq_piecewise`: almost everywhere equality
  with a piecewise function gives equality with its second branch, for an absolutely continuous
  measure vanishing on the piece.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley
  (1999), Theorem 3.5.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- A measure positive on every singleton dominates every measure: a null set cannot contain
any point. No finiteness or countability assumption is needed. -/
theorem absolutelyContinuous_of_forall_singleton_ne_zero
    (hν : ∀ x : α, ν {x} ≠ 0) : μ ≪ ν := fun s hs ↦ by
  obtain rfl : s = ∅ := eq_empty_of_forall_notMem fun y hy ↦
    hν y (measure_mono_null (singleton_subset_iff.2 hy) hs)
  exact measure_empty

/-- On a countable space, `μ ≪ ν` as soon as every point null for `ν` is null for `μ`: a set is
the countable union of its points. Unlike `absolutelyContinuous_of_forall_singleton_ne_zero`,
`ν` may vanish at points where `μ` does. -/
theorem absolutelyContinuous_of_forall_singleton_eq_zero [Countable α]
    (h : ∀ x : α, ν {x} = 0 → μ {x} = 0) : μ ≪ ν := fun s hs ↦ by
  rw [← biUnion_of_singleton s, measure_biUnion_null_iff s.to_countable]
  exact fun x hx ↦ h x (measure_mono_null (singleton_subset_iff.2 hx) hs)

end TauCeti

namespace MeasureTheory

/-- If `μ.map f ≪ ν`, a property holding `ν`-almost everywhere holds at `f x` for `μ`-almost
every `x`. This generalizes `MeasureTheory.ae_eq_comp'` from equalities to arbitrary
properties. -/
theorem ae_comp_of_map_absolutelyContinuous {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : AEMeasurable f μ) (hmap : μ.map f ≪ ν)
    {P : β → Prop} (h : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (f x) :=
  ae_of_ae_map hf (hmap.ae_le h)

/-- If `f` almost surely takes values in a countable set, then `μ.map f` is not absolutely
continuous with respect to a measure `ν` that vanishes on singletons, unless `μ = 0`. -/
theorem not_absolutelyContinuous_map_of_ae_mem_countable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [NeZero μ] {ν : Measure β} [NullSingletonClass ν]
    {f : α → β} (hf : AEMeasurable f μ) {s : Set β} (hs : s.Countable)
    (h : ∀ᵐ x ∂μ, f x ∈ s) : ¬ μ.map f ≪ ν := fun hmap ↦ by
  obtain ⟨x, hx, hx'⟩ := ((ae_comp_of_map_absolutelyContinuous hf hmap
    (measure_eq_zero_iff_ae_notMem.1 (hs.measure_zero ν))).and h).exists
  exact hx hx'

/-- Any function of a finite sum of almost surely integer-valued real variables almost surely takes
values in a countable set, so its law is not absolutely continuous with respect to a measure that
vanishes on singletons, such as Lebesgue measure. No independence is needed, and `f` need not be
measurable: on the integers it agrees with the measurable function `y ↦ f ⌊y⌋`. -/
theorem not_absolutelyContinuous_map_comp_sum_of_ae_int {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [NeZero μ] {ν : Measure β} [NullSingletonClass ν]
    {X : ι → α → ℝ} {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hint : ∀ i ∈ s, ∀ᵐ x ∂μ, ∃ k : ℤ, X i x = k) (f : ℝ → β) :
    ¬ μ.map (fun x ↦ f (∑ i ∈ s, X i x)) ≪ ν := by
  have hS : ∀ᵐ x ∂μ, ∃ k : ℤ, ∑ i ∈ s, X i x = k := by
    filter_upwards [(eventually_all_finset s).2 hint] with x hx
    choose! k hk using hx
    exact ⟨∑ i ∈ s, k i, by push_cast; exact Finset.sum_congr rfl hk⟩
  have hm : AEMeasurable (fun x ↦ f (∑ i ∈ s, X i x)) μ := by
    refine (((Measurable.of_discrete (f := fun k : ℤ ↦ f k)).comp
      Int.measurable_floor).comp_aemeasurable (Finset.aemeasurable_fun_sum s hX)).congr ?_
    filter_upwards [hS] with x ⟨k, hk⟩
    simp [hk]
  refine not_absolutelyContinuous_map_of_ae_mem_countable hm
    ((countable_range (Int.cast : ℤ → ℝ)).image f) ?_
  filter_upwards [hS] with x ⟨k, hk⟩
  exact ⟨k, ⟨k, rfl⟩, by rw [hk]⟩

namespace Measure

variable {α : Type*} [MeasurableSpace α]

/-- A measure is absolutely continuous with respect to its sum with any other measure. -/
theorem absolutelyContinuous_self_add (μ ν : Measure α) : μ ≪ μ + ν :=
  AbsolutelyContinuous.rfl.add_right ν

/-- A measure is absolutely continuous with respect to its sum with any other measure. -/
theorem absolutelyContinuous_add_self (μ ν : Measure α) : ν ≪ μ + ν :=
  AbsolutelyContinuous.rfl.add_right' μ

end Measure

end MeasureTheory

namespace MeasureTheory.Measure.AbsolutelyContinuous

variable {α : Type*} {m : MeasurableSpace α} {μ ν : Measure α}

/-- If `σ ≪ ν` vanishes on `Z` and `η` agrees `ν`-almost everywhere with the function that is `f`
on `Z` and `g` off `Z`, then `g = η` at `σ`-almost every point. -/
theorem ae_eq_of_ae_eq_piecewise {σ : Measure α} {β : α → Type*} {Z : Set α}
    [DecidablePred (· ∈ Z)] {f g η : (x : α) → β x} (hσν : σ ≪ ν) (hσZ : σ Z = 0)
    (hη : ∀ᵐ x ∂ν, η x = Z.piecewise f g x) : ∀ᵐ x ∂σ, g x = η x := by
  filter_upwards [hσν hη, TauCeti.ae_piecewise_eq_of_measure_eq_zero (f := f) (g := g) hσZ]
    with x hη hZ
  rw [hη, hZ]

/-- **`ε`–`δ` absolute continuity.** If a finite measure `ν` is absolutely continuous with respect
to `μ`, then for every `ε ≠ 0` there is `δ > 0` such that `μ s < δ` implies `ν s < ε`, for every
set `s`. No finiteness or σ-finiteness assumption on `μ` is needed. -/
theorem exists_pos_measure_lt_of_measure_lt [IsFiniteMeasure ν] (h : ν ≪ μ) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ δ > 0, ∀ s, μ s < δ → ν s < ε := by
  by_contra! H
  -- Otherwise there are sets of `μ`-measure below `2⁻ⁿ` and `ν`-measure at least `ε`.
  choose s hμs hνs using fun n : ℕ ↦ H (2⁻¹ ^ n) (ENNReal.pow_pos (by simp) n)
  set t := fun n ↦ toMeasurable μ (s n)
  have hsum : ∑' n, μ (t n) ≠ ∞ :=
    ne_top_of_le_ne_top (b := ∑' n : ℕ, 2⁻¹ ^ n) (by simp)
      (tsum_le_tsum fun n ↦ by simpa [t] using (hμs n).le)
  have hanti : Antitone fun n ↦ ⋃ i ≥ n, t i :=
    fun _ _ hmn ↦ iUnion₂_mono' fun i hi ↦ ⟨i, hmn.trans hi, subset_rfl⟩
  -- By Borel–Cantelli their `limsup` is `μ`-null, hence `ν`-null; by continuity from above of
  -- the finite measure `ν`, the `ν`-measures of the tails `⋃ i ≥ n, t i` decrease to `0`.
  have hzero : ⨅ n, ν (⋃ i ≥ n, t i) = 0 := by
    rw [← hanti.measure_iInter (fun _ ↦ (MeasurableSet.iUnion fun i ↦ .iUnion fun _ ↦
      measurableSet_toMeasurable μ (s i)).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    simpa [limsup_eq_iInf_iSup_of_nat] using h (measure_limsup_atTop_eq_zero hsum)
  -- But every tail has `ν`-measure at least `ε`.
  exact hε (nonpos_iff_eq_zero.1 <| hzero ▸ le_iInf fun n ↦ (hνs n).trans <| measure_mono <|
    (subset_toMeasurable μ (s n)).trans <| subset_iUnion₂_of_subset n le_rfl subset_rfl)

/-- If the `μ`-measures of a family of sets tend to zero, so do their `ν`-measures for any
finite `ν ≪ μ`. The sets need not be measurable, and the index filter is arbitrary. -/
theorem tendsto_measure_zero {ι : Type*} {l : Filter ι} {s : ι → Set α}
    [IsFiniteMeasure ν] (h : ν ≪ μ) (hs : Tendsto (fun i ↦ μ (s i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ν (s i)) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hsmall⟩ := h.exists_pos_measure_lt_of_measure_lt hε.ne'
  exact (hs.eventually_lt_const hδ).mono fun i hi ↦ (hsmall (s i) hi).le

/-- **Local form of `tendsto_measure_zero`.** If a family of sets has vanishing `μ`-measure
inside every measurable set of finite `μ`-measure, then its measure tends to zero for every
finite measure `ν ≪ μ`, provided `μ` is σ-finite. The sets need not be measurable, and the
index filter is arbitrary. -/
theorem tendsto_measure_zero_of_forall_restrict {ι : Type*} {l : Filter ι} {s : ι → Set α}
    [IsFiniteMeasure ν] [SigmaFinite μ] (h : ν ≪ μ)
    (hs : ∀ A, MeasurableSet A → μ A < ∞ → Tendsto (fun i ↦ μ.restrict A (s i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ν (s i)) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  -- The complements of the spanning sets of `μ` have vanishing `ν`-measure.
  have hcompl : Tendsto (fun n ↦ ν (spanningSets μ n)ᶜ) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := ν) (s := fun n ↦ (spanningSets μ n)ᶜ)
      (fun n ↦ (measurableSet_spanningSets μ n).compl.nullMeasurableSet)
      (fun _ _ hnm ↦ compl_subset_compl.2 (monotone_spanningSets μ hnm))
      ⟨0, measure_ne_top ν _⟩
    rwa [← compl_iUnion, iUnion_spanningSets, compl_univ, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hcompl.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))).exists
  set B := spanningSets μ n
  have hB : MeasurableSet B := measurableSet_spanningSets μ n
  -- Inside `B`, absolute continuity transfers the vanishing `μ`-mass to `ν`.
  have hrest : Tendsto (fun i ↦ ν.restrict B (s i)) l (𝓝 0) :=
    (h.restrict B).tendsto_measure_zero (hs B hB (measure_spanningSets_lt_top μ n))
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hrest (ε / 2) (ENNReal.half_pos hε.ne')]
    with i hi
  calc ν (s i) ≤ ν (s i ∩ B) + ν (s i \ B) := measure_le_inter_add_sdiff ν (s i) B
    _ ≤ ε / 2 + ε / 2 := by
      gcongr
      · rwa [← Measure.restrict_apply' hB]
      · exact (measure_mono (sdiff_subset_compl _ _)).trans hn.le
    _ = ε := ENNReal.add_halves ε

end MeasureTheory.Measure.AbsolutelyContinuous

namespace MeasureTheory.Measure

variable {α : Type*} {m : MeasurableSpace α} {μ ν : Measure α}

/-- **`ε`–`δ` characterization of absolute continuity.** A finite measure `ν` is absolutely
continuous with respect to `μ` exactly when for every `ε ≠ 0` there is `δ > 0` such that
`μ s < δ` implies `ν s < ε`, for every set `s`. The reference measure `μ` is arbitrary. -/
theorem absolutelyContinuous_iff_forall_exists_pos_measure_lt [IsFiniteMeasure ν] :
    ν ≪ μ ↔ ∀ ε ≠ 0, ∃ δ > 0, ∀ s, μ s < δ → ν s < ε := by
  refine ⟨fun h _ hε ↦ h.exists_pos_measure_lt_of_measure_lt hε, fun h s hs ↦ ?_⟩
  by_contra hνs
  obtain ⟨δ, hδ, hsmall⟩ := h (ν s) hνs
  exact (hsmall s (hs ▸ hδ)).false

end MeasureTheory.Measure
