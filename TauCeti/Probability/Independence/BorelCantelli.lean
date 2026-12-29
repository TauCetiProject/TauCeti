/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Process.PartialSums

/-!
# Borel–Cantelli for independent observations

For independent observations, visits to prescribed measurable sets almost surely stop exactly
when the visit probabilities are summable. The sets can vary with the index, as happens when
truncating a series at a growing threshold. When the visit probabilities are not summable,
almost surely infinitely many visits occur. Almost everywhere measurable observations suffice
even on a probability space that is not complete.

The second Borel–Cantelli lemma holds for independent events indexed by an arbitrary type: if their
probabilities sum to `∞`, then almost surely infinitely many of them occur.

## Main results

* `ProbabilityTheory.iIndepSet.ae_frequently_cofinite_mem`: almost surely infinitely many of
  the independent events `A i`, indexed by any type, occur if their probabilities sum to `∞`;
* `ProbabilityTheory.iIndepFun.ae_frequently_mem_of_not_summable`: the second Borel–Cantelli
  lemma for independent, almost everywhere measurable observations;
* `ProbabilityTheory.iIndepFun.ae_frequently_sum_sub_mem_of_not_summable`: the second
  Borel–Cantelli lemma for the block sums of an independent family between consecutive members
  of an increasing sequence of finite sets;
* `ProbabilityTheory.iIndepFun.ae_frequently_sum_sub_mem_of_inv_le_measureReal`: the same when
  the probabilities are eventually at least `1 / ((j + a) * C)`, the harmonic rate of blocking
  arguments such as Kolmogorov's proof of the law of the iterated logarithm;
* `ProbabilityTheory.iIndepFun.summable_measureReal_preimage_iff`: the visit probabilities are
  summable if and only if almost surely only finitely many visits occur.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

/-- **The second Borel–Cantelli lemma for an arbitrary index type.** If the probabilities of
independent events `A i` sum to `∞`, then almost surely infinitely many of them occur. -/
theorem iIndepSet.ae_frequently_cofinite_mem {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A μ)
    (hsum : ∑' i, μ (A i) = ∞) : ∀ᵐ ω ∂μ, ∃ᶠ i in cofinite, ω ∈ A i := by
  have := hind.isProbabilityMeasure
  -- Countably many of the events already have probabilities with sum `∞`.
  have hs (n : ℕ) : ∃ s : Finset ι, (n : ℝ≥0∞) < ∑ i ∈ s, μ (A i) := by
    rw [← lt_iSup_iff, ← tsum_eq_iSup_sum, hsum]
    exact ENNReal.natCast_lt_top n
  choose s hs using hs
  let T : Set ι := ⋃ n, (s n : Set ι)
  have hT : ∑' i : T, μ (A i) = ∞ := ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge r
    calc (r : ℝ≥0∞) ≤ n := mod_cast hn
      _ ≤ ∑ i ∈ s n, μ (A i) := (hs n).le
      _ = ∑' i : (s n : Set ι), μ (A i) := ((s n).tsum_subtype' _).symm
      _ ≤ ∑' i : T, μ (A i) :=
        tsum_mono_subtype (fun i ↦ μ (A i)) (Set.subset_iUnion (fun n ↦ (s n : Set ι)) n)
  -- There are infinitely many of them since each probability is at most `1`, so enumerate them.
  have : Countable T := (Set.countable_iUnion fun n ↦ (s n).countable_toSet).to_subtype
  have : Infinite T := not_finite_iff_infinite.1 fun _ ↦ by
    have := Fintype.ofFinite T
    rw [tsum_fintype] at hT
    exact ENNReal.sum_ne_top.2 (fun (i : T) _ ↦ measure_ne_top μ (A i)) hT
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := T)
  have hinj : Function.Injective fun n ↦ (e n : ι) := Subtype.val_injective.comp e.injective
  have hlim : ∀ᵐ ω ∂μ, ω ∈ limsup (fun n ↦ A (e n)) atTop :=
    (prob_compl_eq_zero_iff (.measurableSet_limsup fun n ↦ hA (e n))).2
      (measure_limsup_eq_one (fun n ↦ hA (e n)) (hind.precomp hinj)
        ((e.tsum_eq fun i : T ↦ μ (A i)).trans hT))
  filter_upwards [hlim] with ω hω
  rw [mem_limsup_iff_frequently_mem, ← Nat.cofinite_eq_atTop] at hω
  exact hinj.tendsto_cofinite.frequently hω

/-- **The second Borel–Cantelli lemma for independent observations.** If the probabilities of
the events `X i ∈ s i` are not summable, then almost surely infinitely many of them occur. -/
theorem iIndepFun.ae_frequently_mem_of_not_summable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : ℕ → Type*} [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω → β i}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {s : ∀ i, Set (β i)} (hs : ∀ i, MeasurableSet (s i))
    (hsum : ¬Summable fun i ↦ μ.real (X i ⁻¹' s i)) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, X i ω ∈ s i := by
  have := hind.isProbabilityMeasure
  -- Apply the second lemma to genuine measurable events on the original space.
  let Y (i : ℕ) := (hX i).mk (X i)
  have heq (i : ℕ) : X i =ᵐ[μ] Y i := (hX i).ae_eq_mk
  let A (i : ℕ) := Y i ⁻¹' s i
  have hA (i : ℕ) : MeasurableSet (A i) := (hX i).measurable_mk (hs i)
  have htop : ∑' i, μ (A i) = ∞ := by
    by_contra hfin
    exact hsum ((ENNReal.summable_toReal hfin).congr fun i ↦
      measureReal_congr ((heq i).symm.preimage (s i)))
  filter_upwards [(prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hA)).2
      (measure_limsup_eq_one hA ((hind.congr heq).iIndepSet_preimage hs) htop) |> mem_ae_iff.2,
    ae_all_iff.2 heq] with ω hω hxy
  simpa only [A, Set.mem_preimage, hxy] using mem_limsup_iff_frequently_mem.1 hω

/-- **The second Borel–Cantelli lemma for block sums.** Let `X` be an independent family and
`S 0 ⊆ S 1 ⊆ …` finite sets of indices. If the probabilities that the block sums
`∑ i ∈ S (j + 1), X i - ∑ i ∈ S j, X i` lie in `s j` are not summable, then almost surely
infinitely many of these events occur. -/
theorem iIndepFun.ae_frequently_sum_sub_mem_of_not_summable {ι Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] {μ : Measure Ω} {X : ι → Ω → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) {S : ℕ → Finset ι} (hS : Monotone S)
    {s : ℕ → Set E} (hs : ∀ j, MeasurableSet (s j))
    (hsum : ¬Summable fun j ↦ μ.real {ω | ∑ i ∈ S (j + 1), X i ω - ∑ i ∈ S j, X i ω ∈ s j}) :
    ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, ∑ i ∈ S (j + 1), X i ω - ∑ i ∈ S j, X i ω ∈ s j := by
  classical
  refine ((hind.hasIndepIncrements_finsetSum hX hS).nat
    monotone_id).ae_frequently_mem_of_not_summable (fun j ↦ ?_) hs hsum
  simp_rw [id, ← Finset.sum_sdiff_eq_sub (hS j.le_succ)]
  exact Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i

/-- **The second Borel–Cantelli lemma for block sums at a harmonic rate.** Let `X` be an
independent family and `S 0 ⊆ S 1 ⊆ …` finite sets of indices. If, for some `C > 0` and `a : ℕ`,
the probability that the block sum `∑ i ∈ S (j + 1), X i - ∑ i ∈ S j, X i` lies in `s j` is
eventually at least `1 / ((j + a) * C)`, then almost surely infinitely many of these events
occur, since the harmonic series diverges. -/
theorem iIndepFun.ae_frequently_sum_sub_mem_of_inv_le_measureReal {ι Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] {μ : Measure Ω}
    {X : ι → Ω → E} (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {S : ℕ → Finset ι} (hS : Monotone S) {s : ℕ → Set E} (hs : ∀ j, MeasurableSet (s j))
    {C : ℝ} (hC : 0 < C) (a : ℕ)
    (hprob : ∀ᶠ j : ℕ in atTop,
      (((j : ℝ) + a) * C)⁻¹ ≤ μ.real {ω | ∑ i ∈ S (j + 1), X i ω - ∑ i ∈ S j, X i ω ∈ s j}) :
    ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, ∑ i ∈ S (j + 1), X i ω - ∑ i ∈ S j, X i ω ∈ s j := by
  refine hind.ae_frequently_sum_sub_mem_of_not_summable hX hS hs fun h ↦ ?_
  have hg : Summable fun j : ℕ ↦ (((j : ℝ) + a) * C)⁻¹ := by
    refine h.of_norm_bounded_eventually_nat ?_
    filter_upwards [hprob] with j hj
    rwa [Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff a).1 ?_)
  refine (hg.mul_left C).congr fun j ↦ ?_
  push_cast
  field_simp

/-- **Borel–Cantelli for independent observations.** The probabilities of the events
`X i ∈ s i` are summable if and only if almost surely only finitely many of them occur. -/
theorem iIndepFun.summable_measureReal_preimage_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : ℕ → Type*} [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω → β i}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {s : ∀ i, Set (β i)} (hs : ∀ i, MeasurableSet (s i)) :
    (Summable fun i ↦ μ.real (X i ⁻¹' s i)) ↔ ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, X i ω ∉ s i := by
  have := hind.isProbabilityMeasure
  refine ⟨fun h ↦ TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le
    (s := fun i ↦ X i ⁻¹' s i) h (Eventually.of_forall fun _ ↦ le_rfl), fun h ↦ ?_⟩
  by_contra hsum
  obtain ⟨ω, hω, hω'⟩ := (h.and (hind.ae_frequently_mem_of_not_summable hX hs hsum)).exists
  obtain ⟨i, hi, hi'⟩ := (hω.and_frequently hω').exists
  exact hi hi'

end ProbabilityTheory
