/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Approximation.Poisson.MonotoneCoupling
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The number of empty boxes is close to Poisson

Balls indexed by a finite type `α` fall independently into boxes indexed by a finite type `β`, the
ball `a` with law `P a`. This file bounds the total variation distance between the law of the
number of empty boxes and the Poisson law with the same mean, for arbitrary laws `P a`, and
evaluates the bound when every ball is uniform: for `k` balls and `n ≥ 1` boxes the mean is
`λ = n (1 - 1/n) ^ k` and the distance is at most
`2 (1 - e^(-λ)) / λ · (λ² - n (n - 1) (1 - 2/n) ^ k)`. The same monotone coupling shows that the
variance of the number of empty boxes is at most its mean, which together with Chebyshev's
inequality is how the coupon collector gives lower bounds on mixing times.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`. At `λ = 0` the factor `(1 - exp (-λ)) / λ` is Lean's `0`, and the bounds hold as written
there.

## Main statements

* `TauCeti.Probability.integral_card_emptyBoxes_pi`,
  `TauCeti.Probability.integral_card_emptyBoxes_mul_sub_one_pi`: the mean and the second factorial
  moment of the number of empty boxes.
* `TauCeti.Probability.variance_card_emptyBoxes_pi_le`: the variance of the number of empty boxes
  is at most its mean.
* `TauCeti.Probability.integral_card_emptyBoxes`, `TauCeti.Probability.variance_card_emptyBoxes_le`:
  for uniform balls, the mean is `n (1 - 1/n) ^ k` and the variance is at most the mean.
* `TauCeti.Probability.tvDist_emptyBoxes_pi_le`: Poisson approximation of the number of empty
  boxes for independent balls with arbitrary laws.
* `TauCeti.Probability.tvDist_emptyBoxes_le`: the explicit bound for uniform balls.

## Implementation notes

Given that the box `c` is empty, the balls are independent and `a` has the law `P a` conditioned on
missing `c`. This law is coupled with the unconditioned one by redrawing exactly the balls that
fell into `c`, so no other box loses a ball. The indicators of the empty boxes therefore satisfy the
hypothesis of `TauCeti.Probability.tvDist_le_of_monotoneCoupling`. The factor `λ - Var W` there is
`λ² - E[W (W - 1)]`, and `E[W (W - 1)]` is the sum over the ordered pairs of distinct boxes of the
probability that both are empty.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293;
  arXiv:1109.1880, version 1. Example 4.15, pp. 53-54 of the arXiv version.
* A. D. Barbour, Lars Holst and Svante Janson, *Poisson Approximation*, Oxford University Press,
  1992, Chapter 6.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemma 7.13.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- The indicators of the empty boxes: `emptyIndicators b c` is `true` when no ball is in `c`. -/
private def emptyIndicators (b : α → β) (c : β) : Bool :=
  decide (∀ a, b a ≠ c)

private theorem emptyIndicators_eq_true {b : α → β} {c : β} :
    emptyIndicators b c = true ↔ ∀ a, b a ≠ c := by
  simp [emptyIndicators]

private theorem occurrences_emptyIndicators [Fintype β] (b : α → β) :
    occurrences (emptyIndicators b) = #{c | ∀ a, b a ≠ c} := by
  simp [occurrences_def, emptyIndicators_eq_true]

private theorem preimage_emptyIndicators (c : β) :
    (emptyIndicators : (α → β) → β → Bool) ⁻¹' {x | x c = true} =
      Set.univ.pi fun _ ↦ {c}ᶜ := by
  ext b
  simp [emptyIndicators_eq_true]

variable [MeasurableSpace β] [MeasurableSingletonClass β]

section Finite

variable [Finite β]

/-- The probability that the box `c` is empty. -/
private theorem measureReal_emptyIndicators (P : α → Measure β) [∀ a, IsProbabilityMeasure (P a)]
    (c : β) :
    ((Measure.pi P).map emptyIndicators).real {x | x c = true} = ∏ a, (P a).real {c}ᶜ := by
  rw [map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    preimage_emptyIndicators]
  simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]

/-- The probability that the boxes `c` and `d` are both empty. -/
private theorem measureReal_emptyIndicators_and (P : α → Measure β)
    [∀ a, IsProbabilityMeasure (P a)] (c d : β) :
    ((Measure.pi P).map emptyIndicators).real {x | x c = true ∧ x d = true} =
      ∏ a, (P a).real {c, d}ᶜ := by
  have hpre : (emptyIndicators : (α → β) → β → Bool) ⁻¹' {x | x c = true ∧ x d = true} =
      Set.univ.pi fun _ ↦ {c, d}ᶜ := by
    ext b
    simp [emptyIndicators_eq_true, forall_and]
  rw [map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet, hpre]
  simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]

/-- Redrawing the balls that fell into the box `c` couples the indicators of the empty boxes with
their law given that `c` is empty, and no other box becomes empty. -/
private theorem exists_isCoupling_emptyIndicators (P : α → Measure β)
    [∀ a, IsProbabilityMeasure (P a)] (c : β)
    (hc : (Measure.pi P).map emptyIndicators {x | x c = true} ≠ 0) :
    ∃ γ : Measure ((β → Bool) × (β → Bool)),
      IsCoupling γ ((Measure.pi P).map emptyIndicators)
        (((Measure.pi P).map emptyIndicators)[|{x | x c = true}]) ∧
      ∀ᵐ z ∂γ, ∀ d, d ≠ c → z.2 d ≤ z.1 d := by
  have hE : Measurable (emptyIndicators : (α → β) → β → Bool) := measurable_of_finite _
  have hm : MeasurableSet {x : β → Bool | x c = true} := (Set.toFinite _).measurableSet
  have hne (a : α) : P a {c}ᶜ ≠ 0 := by
    rw [Measure.map_apply hE hm, preimage_emptyIndicators, Measure.pi_pi] at hc
    exact prod_ne_zero_iff.1 hc a (mem_univ a)
  -- Redraw one ball, then all balls independently.
  choose ρ hρ hfix using fun a ↦
    exists_isCoupling_cond (P a) (MeasurableSet.singleton c).compl (hne a)
  have (a : α) : IsProbabilityMeasure (ρ a) := (hρ a).isProbabilityMeasure
  have (a : α) : IsProbabilityMeasure (P a)[|{c}ᶜ] := (hρ a).isProbabilityMeasure_right
  have h := (IsCoupling.pi hρ).map hE hE
  rw [← cond_pi_univ_pi P fun _ ↦ (MeasurableSet.singleton c).compl, ← preimage_emptyIndicators,
    map_cond_preimage hE.aemeasurable hm.nullMeasurableSet] at h
  refine ⟨_, h, ?_⟩
  rw [ae_map_iff (by fun_prop) (Set.toFinite _).measurableSet,
    ae_map_iff (measurable_of_finite _).aemeasurable (Set.toFinite _).measurableSet]
  filter_upwards [Measure.ae_pi_of_ae hfix] with w hw d hd
  simp only [Prod.map, Bool.le_iff_imp, emptyIndicators_eq_true]
  -- A ball in the box `d ≠ c` was not redrawn, so `d` is not empty afterwards.
  intro hempty a had
  exact hempty a ((hw a (by simpa [had] using hd)).trans had)

end Finite

variable [Fintype β]

/-- The mean number of empty boxes is the sum over the boxes of the probability of being empty. -/
theorem integral_card_emptyBoxes_pi (P : α → Measure β) [∀ a, IsProbabilityMeasure (P a)] :
    ∫ b, (#{c | ∀ a, b a ≠ c} : ℝ) ∂Measure.pi P = ∑ c, ∏ a, (P a).real {c}ᶜ := by
  have h := integral_occurrences ((Measure.pi P).map emptyIndicators)
  rw [integral_map (measurable_of_finite _).aemeasurable (.of_discrete)] at h
  simpa only [occurrences_emptyIndicators, coe_intensity, measureReal_emptyIndicators] using h

/-- The second factorial moment `E[W (W - 1)]` of the number `W` of empty boxes is the sum over the
ordered pairs of distinct boxes of the probability that both are empty. -/
theorem integral_card_emptyBoxes_mul_sub_one_pi (P : α → Measure β)
    [∀ a, IsProbabilityMeasure (P a)] :
    ∫ b, (#{c | ∀ a, b a ≠ c} : ℝ) * (#{c | ∀ a, b a ≠ c} - 1) ∂Measure.pi P =
      ∑ q ∈ (univ : Finset β).offDiag, ∏ a, (P a).real {q.1, q.2}ᶜ := by
  have h := integral_occurrences_mul_sub_one ((Measure.pi P).map emptyIndicators)
  rw [integral_map (measurable_of_finite _).aemeasurable (.of_discrete)] at h
  simpa only [occurrences_emptyIndicators, measureReal_emptyIndicators_and] using h

/-- **The variance of the number of empty boxes is at most its mean.** For independent balls with
arbitrary laws, redrawing the balls in a box couples the indicators of the empty boxes
monotonically, so the variance of their number is at most its mean, the sum over the boxes of the
probability of being empty. -/
theorem variance_card_emptyBoxes_pi_le (P : α → Measure β) [∀ a, IsProbabilityMeasure (P a)] :
    Var[fun b ↦ (#{c | ∀ a, b a ≠ c} : ℝ); Measure.pi P] ≤ ∑ c, ∏ a, (P a).real {c}ᶜ := by
  have h := variance_occurrences_le_intensity _ (exists_isCoupling_emptyIndicators P)
  rw [variance_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable]
    at h
  simpa only [Function.comp_def, occurrences_emptyIndicators, coe_intensity,
    measureReal_emptyIndicators] using h

/-- **Poisson approximation of the number of empty boxes, for arbitrary laws.** Let the balls
`a : α` fall independently into the boxes `β`, the ball `a` with law `P a`, and let `r` be the mean
number of empty boxes. The law of the number of empty boxes is within
`2 (1 - e^(-r)) / r · (r² - E[W (W - 1)])` of `Po(r)`, where `E[W (W - 1)]` is the sum over the
ordered pairs of distinct boxes of the probability that both are empty. -/
theorem tvDist_emptyBoxes_pi_le (P : α → Measure β) [∀ a, IsProbabilityMeasure (P a)]
    {r : ℝ≥0} (hr : (r : ℝ) = ∑ c, ∏ a, (P a).real {c}ᶜ) :
    tvDist ((Measure.pi P).map fun b ↦ #{c | ∀ a, b a ≠ c}) (poissonMeasure r) ≤
      2 * ((1 - Real.exp (-(r : ℝ))) / r) *
        ((r : ℝ) ^ 2 - ∑ q ∈ (univ : Finset β).offDiag, ∏ a, (P a).real {q.1, q.2}ᶜ) := by
  have hE : Measurable (emptyIndicators : (α → β) → β → Bool) := measurable_of_finite _
  set ξ := (Measure.pi P).map emptyIndicators with hξ
  have : IsProbabilityMeasure ξ := inferInstance
  have hint : intensity ξ = r := by
    ext
    simp_rw [coe_intensity, hr, hξ, measureReal_emptyIndicators]
  have hmap : ξ.map occurrences = (Measure.pi P).map fun b ↦ #{c | ∀ a, b a ≠ c} := by
    rw [hξ, Measure.map_map (measurable_of_finite _) hE]
    exact congrArg (Measure.map · _) (funext occurrences_emptyIndicators)
  have h := tvDist_le_of_monotoneCoupling ξ (exists_isCoupling_emptyIndicators P)
  simp_rw [intensity_sub_variance_occurrences, hint, hmap, hξ,
    measureReal_emptyIndicators_and] at h
  exact h

omit [DecidableEq β] in
/-- For uniform balls, the sum over the boxes of the probability of being empty is
`n (1 - 1/n) ^ k`. -/
private theorem sum_prod_uniformOn_real_compl_singleton :
    ∑ c : β, ∏ _a : α, (uniformOn (Set.univ : Set β)).real {c}ᶜ =
      Fintype.card β * (1 - 1 / Fintype.card β : ℝ) ^ Fintype.card α := by
  -- Without boxes both sides are `0`.
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set β)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have h1 (c : β) :
      (uniformOn (Set.univ : Set β)).real {c}ᶜ = 1 - 1 / (Fintype.card β : ℝ) := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton c), ← coe_singleton,
      uniformOn_univ_real_finset, card_singleton, Nat.cast_one]
  simp only [h1, prod_const, sum_const, card_univ, nsmul_eq_mul]

/-- **The mean number of empty boxes for uniform balls.** If the `k = Fintype.card α` balls fall
independently and uniformly into the `n = Fintype.card β` boxes, the mean number of empty boxes is
`n (1 - 1/n) ^ k`. -/
theorem integral_card_emptyBoxes :
    ∫ b, (#{c | ∀ a, b a ≠ c} : ℝ) ∂uniformOn (Set.univ : Set (α → β)) =
      Fintype.card β * (1 - 1 / Fintype.card β : ℝ) ^ Fintype.card α := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set β)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [uniformOn_univ_pi, integral_card_emptyBoxes_pi, sum_prod_uniformOn_real_compl_singleton]

/-- **The variance of the number of empty boxes for uniform balls.** If the `k = Fintype.card α`
balls fall independently and uniformly into the `n = Fintype.card β` boxes, the variance of the
number of empty boxes is at most its mean `n (1 - 1/n) ^ k`. -/
theorem variance_card_emptyBoxes_le :
    Var[fun b : α → β ↦ (#{c | ∀ a, b a ≠ c} : ℝ); uniformOn Set.univ] ≤
      Fintype.card β * (1 - 1 / Fintype.card β : ℝ) ^ Fintype.card α := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have h0 : (fun b : α → β ↦ (#{c | ∀ a, b a ≠ c} : ℝ)) = 0 := by
      ext b
      simp
    rw [h0, variance_zero]
    simp
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set β)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [uniformOn_univ_pi, ← sum_prod_uniformOn_real_compl_singleton]
  exact variance_card_emptyBoxes_pi_le _

/-- **Poisson approximation of the number of empty boxes.** Let the `k = Fintype.card α` balls
`a : α` fall independently and uniformly into the `n = Fintype.card β ≥ 1` boxes `c : β`, and let
`W` be the number of empty boxes. With `λ = n (1 - 1/n) ^ k`, the law of `W` is within
`2 (1 - e^(-λ)) / λ · (λ² - n (n - 1) (1 - 2/n) ^ k)` of `Po(λ)`. -/
theorem tvDist_emptyBoxes_le [Nonempty β] :
    tvDist ((uniformOn (Set.univ : Set (α → β))).map fun b ↦ #{c | ∀ a, b a ≠ c})
      (poissonMeasure
        ((Fintype.card β : ℝ≥0) * (1 - 1 / (Fintype.card β : ℝ≥0)) ^ Fintype.card α)) ≤
      2 * ((1 - Real.exp (-(((Fintype.card β : ℝ≥0) *
          (1 - 1 / (Fintype.card β : ℝ≥0)) ^ Fintype.card α : ℝ≥0) : ℝ))) /
        (((Fintype.card β : ℝ≥0) *
          (1 - 1 / (Fintype.card β : ℝ≥0)) ^ Fintype.card α : ℝ≥0) : ℝ)) *
        ((((Fintype.card β : ℝ≥0) *
          (1 - 1 / (Fintype.card β : ℝ≥0)) ^ Fintype.card α : ℝ≥0) : ℝ) ^ 2 -
          (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1) *
            (1 - 2 / (Fintype.card β : ℝ)) ^ Fintype.card α) := by
  have hn : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
  have hn' : 1 / (Fintype.card β : ℝ≥0) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have hU : IsProbabilityMeasure (uniformOn (Set.univ : Set β)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  -- The mass of the complement of `s` under the uniform law.
  have hcompl (s : Finset β) :
      (uniformOn (Set.univ : Set β)).real (s : Set β)ᶜ = 1 - #s / Fintype.card β := by
    rw [probReal_compl_eq_one_sub s.measurableSet, uniformOn_univ_real_finset]
  have hr : (((Fintype.card β : ℝ≥0) *
      (1 - 1 / (Fintype.card β : ℝ≥0)) ^ Fintype.card α : ℝ≥0) : ℝ) =
        ∑ c : β, ∏ _a : α, (uniformOn (Set.univ : Set β)).real {c}ᶜ := by
    rw [sum_prod_uniformOn_real_compl_singleton]
    push_cast [NNReal.coe_sub hn']
    ring
  have hpair : ∑ q ∈ (univ : Finset β).offDiag,
      ∏ _a : α, (uniformOn (Set.univ : Set β)).real {q.1, q.2}ᶜ =
        (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1) *
          (1 - 2 / (Fintype.card β : ℝ)) ^ Fintype.card α := by
    have h2 : ∀ q ∈ (univ : Finset β).offDiag,
        ∏ _a : α, (uniformOn (Set.univ : Set β)).real {q.1, q.2}ᶜ =
          (1 - 2 / (Fintype.card β : ℝ)) ^ Fintype.card α := fun q hq ↦ by
      have h := hcompl {q.1, q.2}
      rw [card_pair (mem_offDiag.1 hq).2.2, coe_pair] at h
      rw [h, prod_const, card_univ, Nat.cast_ofNat]
    rw [sum_congr rfl h2, sum_const, offDiag_card, card_univ, nsmul_eq_mul,
      Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  rw [uniformOn_univ_pi, ← hpair]
  exact tvDist_emptyBoxes_pi_le (fun _ ↦ uniformOn Set.univ) hr

end TauCeti.Probability
