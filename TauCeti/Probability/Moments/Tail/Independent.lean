/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Moments.Tail.Recursion

/-!
# Moments from two independent statistics

Let `X k` be finitely many pairwise independent real random variables and let `U` and `V` be
independent of each other, with `|U| ≤ T = ∑ |X k|` almost surely. Suppose that, for some
constant `C` and every `x > 0`, the event `T ≥ C x` almost surely forces either two of the `|X k|`
to be at least `x`, or `|U| ≥ x` together with `|V| ≥ g x`, where `g` tends to infinity. Then the
tail `N` of `T` satisfies `N (C x) ≤ N x (P (|V| ≥ g x) + n² N x)`, and
`TauCeti.memLp_of_tail_le_mul` gives every `X k` finite moments of every finite order.

This is the first step of characterizations of the normal law by the independence of two statistics
`U` and `V` of a sample: two linear forms, or the sample mean and the sum of squared deviations.

## Main results

* `TauCeti.memLp_of_indepFun_of_le_sum_abs_imp`: the moment criterion.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz). Page numbers are those of the revised version. Cor 1.3.3, p. 8,
  as applied in Thm 5.3.1, p. 65, and Thm 7.4.1, p. 85.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

/-- For pairwise independent `X k`, the probability that two of the `|X k|` are at least `x` is
at most `n² N(x)²`, where `n` is the number of variables and `N` is the tail of `∑ |X k|`. -/
private lemma measureReal_iUnion_le_abs_le [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hX : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (x : ℝ) :
    P.real (⋃ i, ⋃ j, {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|}) ≤
      Fintype.card ι ^ 2 * P.real {ω | x ≤ ∑ k, |X k ω|} ^ 2 := by
  have hmeas : MeasurableSet {y : ℝ | x ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hle (k : ι) : P.real (X k ⁻¹' {y | x ≤ |y|}) ≤ P.real {ω | x ≤ ∑ k, |X k ω|} :=
    measureReal_mono fun ω hω ↦ by
      rw [mem_preimage, mem_ofPred_eq] at hω
      exact hω.trans (Finset.single_le_sum (f := fun k ↦ |X k ω|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k))
  have hpair (i j : ι) : P.real {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|} ≤
      P.real {ω | x ≤ ∑ k, |X k ω|} ^ 2 := by
    by_cases hij : i = j
    · simp only [hij, ne_eq, not_true_eq_false, false_and, ofPred_false, measureReal_empty]
      positivity
    · have hset : {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|} =
          X i ⁻¹' {y | x ≤ |y|} ∩ X j ⁻¹' {y | x ≤ |y|} := by
        ext ω
        simp [hij]
      rw [hset, measureReal_def, (hX hij).measure_inter_preimage_eq_mul _ _ hmeas hmeas,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, sq]
      exact mul_le_mul (hle i) (hle j) measureReal_nonneg measureReal_nonneg
  calc _ ≤ ∑ i, ∑ j, P.real {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|} :=
        (measureReal_iUnion_fintype_le _).trans
          (Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, P.real {ω | x ≤ ∑ k, |X k ω|} ^ 2 := by
        gcongr with i _ j _
        exact hpair i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Moments from two independent statistics.** Let `X k`, for `k` in a finite type, be pairwise
independent almost everywhere measurable real random variables, and let `U` and `V` be independent
with `|U| ≤ ∑ |X k|` almost everywhere. Suppose that for every `x > 0`, almost everywhere on
`∑ |X k| ≥ C x`, either two of the `|X k|` are at least `x`, or `|U| ≥ x` and `|V| ≥ g x`, where `g`
tends to infinity. Then every `X i` has finite moments of every finite order. -/
theorem memLp_of_indepFun_of_le_sum_abs_imp [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hXm : ∀ i, AEMeasurable (X i) P) (hX : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) {U V : Ω → ℝ}
    (hVm : AEMeasurable V P) (hUV : U ⟂ᵢ[P] V) (hU : ∀ᵐ ω ∂P, |U ω| ≤ ∑ k, |X k ω|)
    {C : ℝ} {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (h : ∀ x, 0 < x → ∀ᵐ ω ∂P, C * x ≤ ∑ k, |X k ω| →
      (∃ i j, i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|) ∨ (x ≤ |U ω| ∧ g x ≤ |V ω|))
    {p : ℝ≥0∞} (hp : p ≠ ∞) (i : ι) : MemLp (X i) p P := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hTm : AEMeasurable (fun ω ↦ ∑ k, |X k ω|) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ continuous_abs.measurable.comp_aemeasurable (hXm k)
  have hTabs (ω : Ω) : |(∑ k, |X k ω|)| = ∑ k, |X k ω| :=
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  -- The tail recursion.
  have hrec {x : ℝ} (hx : 0 < x) : P.real {ω | C * x ≤ ∑ k, |X k ω|} ≤
      P.real {ω | x ≤ ∑ k, |X k ω|} *
        (P.real {ω | g x ≤ |V ω|} + n ^ 2 * P.real {ω | x ≤ ∑ k, |X k ω|}) := by
    have hsub : {ω | C * x ≤ ∑ k, |X k ω|} ≤ᵐ[P]
        ((⋃ i, ⋃ j, {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|}) ∪
          (U ⁻¹' {y | x ≤ |y|} ∩ V ⁻¹' {y | g x ≤ |y|}) : Set Ω) := by
      filter_upwards [h x hx] with ω h hω
      rcases h hω with ⟨i, j, hij⟩ | hUVω
      · exact Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hij⟩⟩)
      · exact Or.inr hUVω
    have hinter : P.real (U ⁻¹' {y | x ≤ |y|} ∩ V ⁻¹' {y | g x ≤ |y|}) ≤
        P.real {ω | x ≤ ∑ k, |X k ω|} * P.real {ω | g x ≤ |V ω|} := by
      rw [measureReal_def, hUV.measure_inter_preimage_eq_mul _ _
        (measurableSet_le measurable_const continuous_abs.measurable)
        (measurableSet_le measurable_const continuous_abs.measurable),
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      refine mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono_ae ?_)) measureReal_nonneg
      filter_upwards [hU] with ω hU (hω : x ≤ |U ω|) using hω.trans hU
    calc _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := add_le_add (measureReal_iUnion_le_abs_le hX x) hinter
      _ = _ := by ring
  have hB := ((tendsto_measureReal_norm_ge_atTop hVm.aestronglyMeasurable).comp hg).add
    ((tendsto_measureReal_norm_ge_atTop hTm.aestronglyMeasurable).const_mul (n ^ 2))
  simp only [Real.norm_eq_abs, hTabs, Function.comp_def, mul_zero, add_zero] at hB
  refine (memLp_of_tail_le_mul (C := C) hTm (fun q hq _ ↦ ?_) p hp).of_le
    (hXm i).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  · obtain ⟨a, ha⟩ := eventually_atTop.1 (hB.eventually (gt_mem_nhds hq))
    refine ⟨max a 0, fun x hx ↦ ?_⟩
    simp only [hTabs]
    calc _ ≤ _ := hrec ((le_max_right _ _).trans_lt hx)
      _ ≤ P.real {ω | x ≤ ∑ k, |X k ω|} * q :=
          mul_le_mul_of_nonneg_left (ha x ((le_max_left _ _).trans hx.le)).le measureReal_nonneg
      _ = _ := mul_comm _ _
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, hTabs]
    exact Finset.single_le_sum (f := fun k ↦ |X k ω|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

end TauCeti
