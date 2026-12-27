/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.Moments.Variance

/-!
# Sums of independent bounded vectors in a Hilbert space

Let `Y i` be finitely many independent random vectors in a real Hilbert space with `‖Y i‖ ≤ R i`.
The norm of the sum of the `Y i - E (Y i)` exceeds `√(∑ i, R i ^ 2) + t` with probability at most
`exp (-t ^ 2 / (2 * ∑ i, R i ^ 2))`, whatever the dimension of the space
(`TauCeti.Probability.measureReal_sqrt_sum_sq_add_le_norm_sum_sub_integral_le`). Here `Y i` is a
function of the `i`-th coordinate of a product of probability spaces.

By Bienaymé's identity the mean of this norm is at most `√(∑ i, R i ^ 2)`, and by McDiarmid's
inequality it is sub-Gaussian around its mean, since a change of the `i`-th coordinate changes it by
at most `2 * R i`.

## References

* I. Pinelis, *Optimum bounds for the distributions of martingales in Banach spaces*, Ann. Probab.
  22 (1994), 1679–1706, for bounds of this kind for martingales.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {ν : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (ν i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {g : ∀ i, β i → E} {R : ι → ℝ}

/-- The mean of the norm is at most `√(∑ i, R i ^ 2)`. -/
private theorem integral_norm_sum_sub_integral_le (hg : ∀ i, MemLp (g i) 2 (ν i))
    (hR : ∀ i, ∫ y, ‖g i y‖ ^ 2 ∂ν i ≤ R i ^ 2) :
    ∫ x, ‖∑ i, (g i (x i) - ∫ y, g i y ∂ν i)‖ ∂Measure.pi ν ≤ √(∑ i, R i ^ 2) := by
  borelize E
  have hY (i : ι) : MemLp (fun y ↦ g i y - ∫ y, g i y ∂ν i) 2 (ν i) := (hg i).sub (memLp_const _)
  have hX (i : ι) : MemLp (fun x : ∀ i, β i ↦ g i (x i) - ∫ y, g i y ∂ν i) 2 (Measure.pi ν) :=
    (hY i).comp_measurePreserving (measurePreserving_eval ν i)
  refine (le_abs_self _).trans <| ((memLp_finsetSum univ fun i _ ↦
    hX i).norm.integrable_sq.abs_integral_le_sqrt_integral_sq prob_le_one).trans ?_
  refine Real.sqrt_le_sqrt ?_
  rw [integral_norm_sum_sq_of_pairwise_indepFun (fun i _ ↦ hX i) (fun i _ ↦ ?_)
    fun i _ j _ hij ↦ (iIndepFun_pi fun i ↦ (hY i).aestronglyMeasurable.aemeasurable).indepFun hij]
  · refine sum_le_sum fun i _ ↦ ?_
    rw [integral_comp_eval (μ := ν) (i := i) (f := fun y ↦ ‖g i y - ∫ y, g i y ∂ν i‖ ^ 2)
      ((hY i).aestronglyMeasurable.norm.pow 2), (hg i).integral_norm_sub_integral_sq]
    exact (sub_le_self _ (sq_nonneg _)).trans (hR i)
  · rw [integral_comp_eval (μ := ν) (i := i) (hY i).aestronglyMeasurable,
      integral_sub ((hg i).integrable one_le_two) (integrable_const _)]
    simp

/-- The tail bound for strongly measurable functions that are bounded everywhere. -/
private theorem measureReal_le_of_stronglyMeasurable (hg : ∀ i, StronglyMeasurable (g i))
    (hR : ∀ i x, ‖g i x‖ ≤ R i) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi ν).real {x | √(∑ i, R i ^ 2) + t ≤ ‖∑ i, (g i (x i) - ∫ y, g i y ∂ν i)‖} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i, R i ^ 2)) := by
  classical
  have hR0 (i : ι) : 0 ≤ R i := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (ν i)
    exact (norm_nonneg _).trans (hR i x)
  set f : (∀ i, β i) → ℝ := fun x ↦ ‖∑ i, (g i (x i) - ∫ y, g i y ∂ν i)‖
  have hfm : StronglyMeasurable f := (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    ((hg i).comp_measurable (measurable_pi_apply i)).sub stronglyMeasurable_const).norm
  have hbd (i : ι) (x x' : ∀ i, β i) (h : ∀ l, l ≠ i → x l = x' l) : |f x - f x'| ≤ 2 * R i := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← sum_sub_distrib, sum_eq_single i (fun l _ hl ↦ by rw [h l hl, sub_self]) (by simp),
      sub_sub_sub_cancel_right]
    exact (norm_sub_le _ _).trans (by linarith [hR i (x i), hR i (x' i)])
  have hsub := hasSubgaussianMGF_of_bounded_differences ν f hfm.measurable (2 * R ·) hbd
  have hproxy : ((∑ i, (2 * R i).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) = ∑ i, R i ^ 2 := by
    rw [coe_sum_toNNReal_sq_div_four fun i ↦ mul_nonneg zero_le_two (hR0 i)]
    simp
  have hmean : ∫ x, f x ∂Measure.pi ν ≤ √(∑ i, R i ^ 2) := by
    refine integral_norm_sum_sub_integral_le
      (fun i ↦ .of_bound (hg i).aestronglyMeasurable (R i) (.of_forall (hR i))) fun i ↦ ?_
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const (R i ^ 2))
      (.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hR i x) 2)).trans_eq (by simp)
  calc _ ≤ (Measure.pi ν).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi ν} :=
        measureReal_mono (Set.ofPred_subset_ofPred.2 fun x (hx : _ ≤ f x) ↦ by linarith)
    _ ≤ _ := hproxy ▸ hsub.measure_ge_le ht

/-- **The tail of a sum of independent bounded vectors.** Let `ν i` be finitely many probability
measures and let `g i` be functions with values in a real Hilbert space, almost everywhere strongly
measurable and with `‖g i‖ ≤ R i` almost everywhere for `ν i`. For independent `x i` with the laws
`ν i` and `t ≥ 0`, the norm of the sum of the `g i (x i) - ∫ g i dν i` is at least
`√(∑ i, R i ^ 2) + t` with probability at most `exp (-t ^ 2 / (2 * ∑ i, R i ^ 2))`. -/
theorem measureReal_sqrt_sum_sq_add_le_norm_sum_sub_integral_le
    (hg : ∀ i, AEStronglyMeasurable (g i) (ν i)) (hR : ∀ i, ∀ᵐ x ∂ν i, ‖g i x‖ ≤ R i) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi ν).real {x | √(∑ i, R i ^ 2) + t ≤ ‖∑ i, (g i (x i) - ∫ y, g i y ∂ν i)‖} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i, R i ^ 2)) := by
  borelize E
  -- Replace `g i` by a strongly measurable function that is bounded by `R i` everywhere.
  have h (i : ι) : ∃ g' : β i → E, StronglyMeasurable g' ∧
      (∀ x, g' x ∈ {v | ‖v‖ ≤ R i}) ∧ g i =ᵐ[ν i] g' :=
    (hg i).exists_stronglyMeasurable_range_subset
      (measurableSet_le measurable_norm measurable_const)
      (let ⟨x, hx⟩ := (hR i).exists; ⟨g i x, hx⟩) (hR i)
  choose g' hm hbound hgg' using h
  refine le_of_eq_of_le (measureReal_congr <| Filter.eventuallyEqSet_iff.2 ?_)
    (measureReal_le_of_stronglyMeasurable (ν := ν) hm hbound ht)
  filter_upwards [ae_all_iff.2 fun i ↦
    (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hgg' i)] with x hx
  simp only [Function.eval] at hx
  simp only [hx, integral_congr_ae (hgg' _)]

end TauCeti.Probability
