/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's inequality for counting in finite products

The uniform measure on a finite product is the product of the factor uniform measures. It is
a probability measure when every factor is nonempty. Applying
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` to each coordinate and
`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` to their sum bounds the
cardinality of its upper tail by an exponential fraction of the product cardinality.

For sign vectors `x : ι → ℤˣ` this specialises to the sum `∑ j, a j * x j`:
`TauCeti.Probability.card_filter_le_sum_mul_units_le` bounds its upper tail, and
`TauCeti.Probability.card_filter_lt_abs_sum_mul_units_lt` bounds both tails strictly.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}

/-- For real functions `X i` on finite sets, with `X i` taking values in `[a i, b i]`,
the number of tuples at which the sum of the functions exceeds the sum of their uniform means by
at least `t ≥ 0` is at most the product cardinality times
`exp (-2 t² / ∑ i, (b i - a i)²)`. -/
theorem ncard_setOf_sum_sub_mean_ge_le_card_mul_exp [∀ i, Fintype (Ω i)]
    (X : ∀ i, Ω i → ℝ) {a b : ι → ℝ} (hX : ∀ i x, X i x ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 ≤ t) :
    ({x : ∀ i, Ω i |
        t ≤ ∑ i, (X i (x i) - (∑ y, X i y) / Fintype.card (Ω i))}.ncard : ℝ) ≤
      Nat.card (∀ i, Ω i) * Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  classical
  rcases isEmpty_or_nonempty (∀ i, Ω i) with h | h
  · have hs : {x : ∀ i, Ω i |
        t ≤ ∑ i, (X i (x i) - (∑ y, X i y) / Fintype.card (Ω i))} = ∅ :=
      Set.eq_empty_of_isEmpty _
    rw [hs]
    simp
  have (i : ι) : Nonempty (Ω i) := ⟨Classical.choice h i⟩
  let (i : ι) : MeasurableSpace (Ω i) := ⊤
  let (i : ι) : MeasurableSingletonClass (Ω i) := ⟨fun _ ↦ trivial⟩
  rw [Nat.card_eq_fintype_card]
  let μ (i : ι) : Measure (Ω i) := uniformOn Set.univ
  have hmeas (i : ι) : Measurable (X i) := measurable_of_countable _
  let Y (i : ι) (y : Ω i) := X i y - (∑ z, X i z) / Fintype.card (Ω i)
  have hindep : iIndepFun (fun i (x : ∀ i, Ω i) ↦ Y i (x i)) (Measure.pi μ) :=
    iIndepFun_pi fun i ↦ (measurable_of_countable (Y i)).aemeasurable
  have hsub (i : ι) :
      HasSubgaussianMGF (fun x : ∀ i, Ω i ↦ Y i (x i))
        ((‖b i - a i‖₊ / 2) ^ 2) (Measure.pi μ) := by
    have hx : AEMeasurable (fun x : ∀ i, Ω i ↦ X i (x i)) (Measure.pi μ) :=
      ((hmeas i).comp (measurable_pi_apply i)).aemeasurable
    have hmean : ∫ x : ∀ i, Ω i, X i (x i) ∂Measure.pi μ =
        (∑ y, X i y) / Fintype.card (Ω i) := by
      rw [integral_comp_eval (hmeas i).aestronglyMeasurable]
      simp [μ, integral_uniformOn_univ, div_eq_inv_mul]
    simpa only [Y, hmean] using hasSubgaussianMGF_of_mem_Icc hx (ae_of_all _ fun x ↦ hX i (x i))
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep (s := univ) (fun i _ ↦ hsub i) ht
  rw [← uniformOn_univ_pi] at htail
  let s := {x : ∀ i, Ω i | t ≤ ∑ i, Y i (x i)}
  have hmass : (uniformOn Set.univ : Measure (∀ i, Ω i)).real s =
      (s.ncard : ℝ) / Fintype.card (∀ i, Ω i) := by
    rw [← s.toFinite.coe_toFinset, uniformOn_univ_real_finset, Set.ncard_coe_finset]
  have hcard : (0 : ℝ) < Fintype.card (∀ i, Ω i) := Nat.cast_pos.2 Fintype.card_pos
  rw [hmass, div_le_iff₀ hcard] at htail
  have hvariance : (2 * ∑ i, ((((‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) =
      (∑ i, (b i - a i) ^ 2) / 2 := by
    rw [div_eq_mul_inv, sum_mul, mul_sum]
    congr 1
    ext i
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, div_pow, sq_abs]
    ring
  simp only [NNReal.coe_sum] at htail
  rw [hvariance, div_div_eq_mul_div] at htail
  have hexp : -t ^ 2 * 2 / (∑ i, (b i - a i) ^ 2) =
      -2 * t ^ 2 / (∑ i, (b i - a i) ^ 2) := by ring
  rwa [hexp, mul_comm (Real.exp _)] at htail

section Signs

variable [DecidableEq ι]

/-- Hoeffding's inequality for the sign sum `∑ j, a j * x j` over the sign vectors `x : ι → ℤˣ`,
as a count: at most `2 ^ |ι| * exp (-(t ^ 2 / (2 * ∑ j, a j ^ 2)))` sign vectors make it at least
`t ≥ 0`. -/
theorem card_filter_le_sum_mul_units_le (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (#{x : ι → ℤˣ | t ≤ ∑ j, a j * ((x j : ℤ) : ℝ)} : ℝ) ≤
      2 ^ Fintype.card ι * Real.exp (-(t ^ 2 / (2 * ∑ j, a j ^ 2))) := by
  have h := ncard_setOf_sum_sub_mean_ge_le_card_mul_exp
    (Ω := fun _ : ι ↦ ℤˣ) (fun j u ↦ a j * ((u : ℤ) : ℝ)) (a := fun j ↦ -|a j|)
    (b := fun j ↦ |a j|) (fun j u ↦ abs_le.1 (by rw [abs_mul, abs_unit_intCast, mul_one])) ht
  have hmean (j : ι) : (∑ u : ℤˣ, a j * ((u : ℤ) : ℝ)) / Fintype.card ℤˣ = 0 := by
    simp [UnitsInt.univ]
  have hwidth : ∑ j, (|a j| - -|a j|) ^ 2 = 4 * ∑ j, a j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_neg_eq_add, ← two_mul, mul_pow, sq_abs]; ring
  simp only [hmean, sub_zero, hwidth] at h
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]
  refine h.trans_eq (congr_arg₂ (· * ·) ?_ (congr_arg Real.exp ?_))
  · simp [Fintype.card_units_int]
  · ring

/-- Hoeffding's inequality for both tails of a sign sum, with strict inequality: if
`∑ j, a j ^ 2 ≤ s` and `0 ≤ τ`, then fewer than
`2 ^ (|ι| + 1) * exp (-(τ ^ 2 / (2 * s)))` sign vectors `x : ι → ℤˣ` have
`τ < |∑ j, a j * x j|`. -/
theorem card_filter_lt_abs_sum_mul_units_lt (a : ι → ℝ) {s τ : ℝ} (hτ : 0 ≤ τ)
    (hs : ∑ j, a j ^ 2 ≤ s) :
    (#{x : ι → ℤˣ | τ < |∑ j, a j * ((x j : ℤ) : ℝ)|} : ℝ) <
      2 ^ (Fintype.card ι + 1) * Real.exp (-(τ ^ 2 / (2 * s))) := by
  rcases (univ.filter fun x : ι → ℤˣ ↦ τ < |∑ j, a j * ((x j : ℤ) : ℝ)|).eq_empty_or_nonempty
    with hB | hB
  · rw [hB, Finset.card_empty, Nat.cast_zero]
    positivity
  -- The least value `τ'` of the absolute sign sum above `τ` is attained at some `x₀`.
  obtain ⟨x₀, hx₀B, hx₀⟩ :=
    Finset.exists_min_image _ (fun x : ι → ℤˣ ↦ |∑ j, a j * ((x j : ℤ) : ℝ)|) hB
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = |∑ j, a j * ((x₀ j : ℤ) : ℝ)| := ⟨_, rfl⟩
  have hττ' : τ < τ' := hτ' ▸ (Finset.mem_filter.1 hx₀B).2
  -- The row is nonzero, since its sign sum at `x₀` is.
  have hS : 0 < ∑ j, a j ^ 2 := by
    refine (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)).lt_of_ne' fun h0 ↦ ?_
    have ha (j : ι) : a j = 0 := (Finset.sum_sq_eq_zero_iff _ _).1 h0 j (Finset.mem_univ _)
    simp only [ha, zero_mul, Finset.sum_const_zero, abs_zero] at hτ'
    linarith
  have hs0 : 0 < s := hS.trans_le hs
  -- Every counted sign vector lies in one of the two one-sided tails at level `τ'`.
  have hsub : (univ.filter fun x : ι → ℤˣ ↦ τ < |∑ j, a j * ((x j : ℤ) : ℝ)|) ⊆
      (univ.filter fun x : ι → ℤˣ ↦ τ' ≤ ∑ j, a j * ((x j : ℤ) : ℝ)) ∪
        univ.filter fun x : ι → ℤˣ ↦ τ' ≤ ∑ j, -a j * ((x j : ℤ) : ℝ) := by
    intro x hx
    have h := hτ' ▸ hx₀ x hx
    rcases abs_choice (∑ j, a j * ((x j : ℤ) : ℝ)) with h' | h' <;> rw [h'] at h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      simpa [neg_mul, Finset.sum_neg_distrib] using h
  have h1 := card_filter_le_sum_mul_units_le a (hτ.trans hττ'.le)
  have h2 := card_filter_le_sum_mul_units_le (fun j ↦ -a j) (hτ.trans hττ'.le)
  simp only [neg_sq] at h2
  have hexp : Real.exp (-(τ' ^ 2 / (2 * ∑ j, a j ^ 2))) < Real.exp (-(τ ^ 2 / (2 * s))) := by
    rw [Real.exp_lt_exp, neg_lt_neg_iff]
    calc τ ^ 2 / (2 * s) < τ' ^ 2 / (2 * s) := by gcongr
      _ ≤ τ' ^ 2 / (2 * ∑ j, a j ^ 2) := by gcongr
  have hmul := mul_lt_mul_of_pos_left hexp (by positivity : (0 : ℝ) < 2 ^ (Fintype.card ι + 1))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard' : (#(univ.filter fun x : ι → ℤˣ ↦ τ < |∑ j, a j * ((x j : ℤ) : ℝ)|) : ℝ) ≤
      #(univ.filter fun x : ι → ℤˣ ↦ τ' ≤ ∑ j, a j * ((x j : ℤ) : ℝ)) +
        #(univ.filter fun x : ι → ℤˣ ↦ τ' ≤ ∑ j, -a j * ((x j : ℤ) : ℝ)) := by
    exact_mod_cast hcard
  rw [pow_succ] at hmul ⊢
  linarith

end Signs

end TauCeti.Probability
