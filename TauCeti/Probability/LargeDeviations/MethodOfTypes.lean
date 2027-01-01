/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Process.EmpiricalMeasure
import TauCeti.Analysis.SpecialFunctions.Exp.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# The method of types

Let `α` be a finite type with measurable singletons and `μ` a probability measure on `α`. The
*type* of a sample `y : Fin (n + 1) → α` is its empirical measure, and its *type class* is the set
of samples with the same type, that is, with the same count vector `c a = #{i | y i = a}`.

Under the product law `μ^{n+1}` the type class of `y` has probability
`multinomial c * ∏ a, μ {a} ^ c a` (`TauCeti.Probability.pi_setOf_empiricalMeasureOfFintype_eq`).
Comparing with the empirical law `ν` of `y` itself, for which the type class of `y` is the most
likely one among the at most `(n + 2) ^ |α|` type classes (`Nat.multinomial_mul_prod_pow_le`),
gives the **method of types** (`TauCeti.Probability.log_measure_empiricalMeasure_eq`):

`-(n + 1) D(ν ‖ μ) - |α| log (n + 2) ≤ log μ^{n+1}(type class of y) ≤ -(n + 1) D(ν ‖ μ)`,

with `D = klDiv`. When `μ` gives mass `0` to a letter of `y`, the divergence is `∞` and the
probability is `0`, so both sides are `⊥`.

## Main results

* `TauCeti.Probability.card_image_empiricalMeasureOfFintype_le`: the number of types is at most
  `(n + 1) ^ |α|` for samples of size `n`.
* `TauCeti.Probability.pi_setOf_empiricalMeasureOfFintype_eq`: the probability of a type class.
* `TauCeti.Probability.log_measure_empiricalMeasure_eq`: the method-of-types bounds.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  1998, Lemmas 2.1.8 and 2.1.9, pp. 14–15.
* A. Klenke, *Probability Theory*, 3rd ed., Springer, 2020, Lemma 23.12.
-/

public section

noncomputable section

open Finset MeasureTheory InformationTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- Over the samples of size `n`, the empirical measure takes at most `(n + 1) ^ |α|` values, since
it is determined by the counts of the letters. -/
theorem card_image_empiricalMeasureOfFintype_le
    [DecidableEq (ProbabilityMeasure α)] {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    (Finset.univ.image (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α)).card ≤
      (Fintype.card κ + 1) ^ Fintype.card α := by
  classical
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  -- The empirical measure factors through the count vector.
  let c : (κ → α) → α → Fin (Fintype.card κ + 1) := fun x a ↦
    ⟨(Finset.univ.filter fun i ↦ x i = a).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have hc : Function.FactorsThrough
      (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α) c := by
    intro x y hxy
    refine empiricalMeasureOfFintype_eq_of_map_univ_val_eq (Multiset.ext.2 fun a ↦ ?_)
    simpa [c, Multiset.count_map, Finset.card_def, Finset.filter_val, eq_comm] using
      congrArg Fin.val (congrFun hxy a)
  have himage : Finset.univ.image (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α) ⊆
      Finset.univ.image (Function.extend c empiricalMeasureOfFintype
        fun _ ↦ empiricalMeasureOfFintype fun _ : κ ↦ Classical.arbitrary α) := by
    refine Finset.image_subset_iff.2 fun x _ ↦ Finset.mem_image.2 ⟨c x, Finset.mem_univ _, ?_⟩
    exact hc.extend_apply _ x
  exact (Finset.card_le_card himage).trans (Finset.card_image_le.trans (by simp))

variable [MeasurableSingletonClass α]

/-- **The probability of a type class.** Under the product of `n + 1` copies of a σ-finite
measure `μ` on a finite type, the samples with the same empirical measure as `y` have measure
`multinomial c * ∏ a, μ {a} ^ c a`, where `c a = #{i | y i = a}` is the count vector of `y`. -/
theorem pi_setOf_empiricalMeasureOfFintype_eq [DecidableEq α] (μ : Measure α) [SigmaFinite μ]
    {n : ℕ} (y : Fin (n + 1) → α) :
    Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {x | empiricalMeasureOfFintype x = empiricalMeasureOfFintype y} =
      Nat.multinomial univ (fun a ↦ #{i | y i = a}) * ∏ a, μ {a} ^ #{i | y i = a} := by
  have hset : {x | empiricalMeasureOfFintype x = empiricalMeasureOfFintype y} =
      ((univ.filter fun x : Fin (n + 1) → α ↦ ∀ a, #{i | x i = a} = #{i | y i = a} :
        Finset (Fin (n + 1) → α)) : Set (Fin (n + 1) → α)) := by
    ext x
    simp [empiricalMeasureOfFintype_eq_iff]
  have hsum : ∑ a, #{i | y i = a} = n + 1 := by
    rw [← card_eq_sum_card_fiberwise fun i _ ↦ mem_univ (y i), card_univ, Fintype.card_fin]
  rw [hset, ← sum_measure_singleton]
  simp_rw [Measure.pi_singleton]
  rw [sum_filter_card_filter_prod_eq (fun a ↦ μ {a})]
  simp only [hsum, ↓reduceIte]

/-- The absolutely continuous case of the method of types: if `μ` charges every letter with a
nonzero count, the probability of the type class is `F * exp (-(n + 1) D)` with
`F ∈ [(n + 2) ^ (-|α|), 1]` and `klDiv ν μ = ENNReal.ofReal D`. -/
private theorem exists_eq_mul_exp_of_ac (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n : ℕ} (c : α → ℕ)
    (hc : ∑ a, c a = n + 1) (hν : ∀ a, ν {a} = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * c a)
    (hac : ∀ a, c a ≠ 0 → μ {a} ≠ 0) :
    ∃ F D : ℝ, 0 < F ∧ F ≤ 1 ∧ -((Fintype.card α : ℝ) * Real.log (n + 2)) ≤ Real.log F ∧
      klDiv ν μ = ENNReal.ofReal D ∧
      (Nat.multinomial univ c : ℝ≥0∞) * ∏ a, μ {a} ^ c a =
        ENNReal.ofReal (F * Real.exp (-(((n + 1 : ℕ) : ℝ) * D))) := by
  classical
  set N := n + 1
  have hνμ : ν ≪ μ := by
    refine TauCeti.absolutelyContinuous_of_forall_singleton_eq_zero fun a ha ↦ ?_
    have hca : c a = 0 := by_contra fun h ↦ hac a h ha
    simp [hν, hca]
  have hνr (a : α) : ν.real {a} = c a / N := by
    simp [measureReal_def, hν, div_eq_inv_mul, ENNReal.toReal_inv]
  set G := Nat.multinomial univ c * ∏ a, c a ^ c a
  have hG : 0 < G := Nat.mul_pos (Nat.multinomial_pos _ _)
    (prod_pos fun a _ ↦ Nat.pow_self_pos)
  -- `G` is one term of the multinomial expansion of `N ^ N = (∑ a, c a) ^ N`.
  have hG1 : G ≤ N ^ N := by
    rw [← hc, sum_pow_eq_sum_piAntidiag]
    exact single_le_sum (f := fun l ↦ Nat.multinomial univ l * ∏ a, c a ^ l a)
      (fun _ _ ↦ Nat.zero_le _) (mem_piAntidiag.2 ⟨rfl, fun a _ ↦ mem_univ a⟩)
  have hG2 := Nat.pow_le_mul_multinomial_mul_prod_pow univ c
  rw [hc, card_univ] at hG2
  refine ⟨G / (N : ℝ) ^ N, ∑ a, (c a : ℝ) / N * Real.log ((c a : ℝ) / N / μ.real {a}),
    by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hG1), ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ Fintype.card α * (G / (N : ℝ) ^ N) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hG2
    have h2 := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have h3 : ((n : ℝ) + 2) = (N : ℝ) + 1 := by push_cast [N]; ring
    rw [h3]
    linarith
  · rw [klDiv_eq_ofReal_sum_log_singleton hνμ]
    simp [hνr]
  · rw [← ENNReal.ofReal_toReal (a := (Nat.multinomial univ c : ℝ≥0∞) * ∏ a, μ {a} ^ c a)
      (ENNReal.mul_ne_top (by simp)
        (ENNReal.prod_ne_top fun a _ ↦ ENNReal.pow_ne_top (measure_ne_top _ _)))]
    congr 1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_prod,
      ENNReal.toReal_pow, measureReal_def]
    rw [prod_pow_eq_mul_exp univ _ c (Nat.succ_ne_zero n) fun a _ h ↦
      ENNReal.toReal_pos (hac a h) (measure_ne_top _ _), ← mul_assoc]
    congr 1
    simp only [G, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, hc]
    push_cast [N]
    ring

/-- **The method of types.** Let `μ` be a probability measure on a finite type `α` and `y` a sample
of size `n + 1` with empirical measure `ν`. The probability under `μ^{n+1}` that the empirical
measure equals `ν` lies between `exp (-(n + 1) D - |α| log (n + 2))` and `exp (-(n + 1) D)`, for
`D = klDiv ν μ`. If `μ` gives mass `0` to a letter of `y`, then `D = ∞`, the probability is `0` and
both sides are `⊥`. -/
theorem log_measure_empiricalMeasure_eq (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    (y : Fin (n + 1) → α) :
    ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {x | empiricalMeasureOfFintype x = empiricalMeasureOfFintype y}) ≤
      -(((n + 1 : ℕ) : ℝ) : EReal) *
        (klDiv (empiricalMeasureOfFintype y : Measure α) μ : EReal) ∧
    -(((n + 1 : ℕ) : ℝ) : EReal) *
        (klDiv (empiricalMeasureOfFintype y : Measure α) μ : EReal) -
        (((Fintype.card α : ℝ) * Real.log (n + 2) : ℝ) : EReal) ≤
      ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {x | empiricalMeasureOfFintype x = empiricalMeasureOfFintype y}) := by
  classical
  set P := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
    {x | empiricalMeasureOfFintype x = empiricalMeasureOfFintype y}
  set ν := (empiricalMeasureOfFintype y : Measure α)
  set c : α → ℕ := fun a ↦ #{i | y i = a}
  have hP : P = Nat.multinomial univ c * ∏ a, μ {a} ^ c a :=
    pi_setOf_empiricalMeasureOfFintype_eq μ y
  have hν (a : α) : ν {a} = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * c a := by
    have h := empiricalMeasureOfFintype_singleton y a
    rwa [Fintype.card_fin] at h
  by_cases hac : ∀ a, c a ≠ 0 → μ {a} ≠ 0
  swap
  · push Not at hac
    obtain ⟨a, hca, hμa⟩ := hac
    have hP0 : P = 0 := by
      rw [hP, prod_eq_zero (mem_univ a) (by simp [hμa, hca]), mul_zero]
    have hnac : ¬ ν ≪ μ := fun h ↦ by
      have := h hμa
      rw [hν, mul_eq_zero] at this
      simp_all
    rw [hP0, klDiv_of_not_ac hnac, ENNReal.log_zero, EReal.coe_ennreal_top,
      ← EReal.coe_neg, EReal.coe_mul_top_of_neg (neg_neg_of_pos (by positivity))]
    simp
  have hc : ∑ a, c a = n + 1 := by
    rw [← card_eq_sum_card_fiberwise fun i _ ↦ mem_univ (y i), card_univ, Fintype.card_fin]
  obtain ⟨F, D, hF0, hF1, hFL, hkl, hPF⟩ := exists_eq_mul_exp_of_ac μ ν c hc hν hac
  have hP1 : P ≤ 1 := prob_le_one
  rw [hP, hPF] at hP1 ⊢
  rw [hkl]
  exact TauCeti.ENNReal.log_bounds_of_eq_mul_exp (by positivity) hF0 hF1 hFL
    (ENNReal.ofReal_le_one.1 hP1) rfl

end TauCeti.Probability
