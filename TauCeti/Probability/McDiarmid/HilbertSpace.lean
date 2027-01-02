/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Sums of independent bounded vectors in a Hilbert space

Let `Y i` be finitely many independent random vectors in a real Hilbert space with `‖Y i‖ ≤ R i`.
For `t ≥ 0`, the norm of the sum of the `Y i - E (Y i)` is at least `√(∑ i, R i ^ 2) + t` with
probability at most `exp (-t ^ 2 / (2 * ∑ i, R i ^ 2))`, whatever the dimension of the space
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
    refine integral_norm_sum_sub_integral_pi_le
      (fun i ↦ .of_bound (hg i).aestronglyMeasurable (R i) (.of_forall (hR i))) fun i ↦ ?_
    simpa using integral_norm_sq_le_of_ae_bound (μ := ν i) (f := g i) (.of_forall (hR i))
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
  filter_upwards [Measure.ae_eq_pi hgg'] with x hx
  simp only [fun i ↦ congrFun hx i, integral_congr_ae (hgg' _)]

end TauCeti.Probability
