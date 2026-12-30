/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Approximation.Poisson.ChenStein

/-!
# Poisson approximation under monotone couplings

A family of indicators indexed by a finite type `ι` is described by its joint law, a probability
measure `ξ` on `ι → Bool`. Suppose that for every `i` whose event has positive probability, `ξ`
can be coupled with `ξ` conditioned on the `i`-th indicator being `true` so that, almost surely,
no indicator other than the `i`-th is larger under the conditioned law. Such negatively related
families include the indicators of empty boxes when balls are thrown independently into boxes.
This file bounds the total variation distance between the law of the number `W` of indicators
that are `true` and the Poisson law with the same mean `λ` by `2 (1 - e^(-λ)) / λ · (λ - Var W)`.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`. At intensity `0` the factor `(1 - exp (-λ)) / λ` is Lean's `0`, and the bound holds as
written there.

## Main statements

* `TauCeti.Probability.measureReal_and_le_mul_of_monotoneCoupling`: under a coupling
  for the index `i` that does not increase the `j`-th indicator, `P(xᵢ = xⱼ = true) ≤ pᵢ pⱼ`.
* `integral_occurrences_mul_le_of_monotoneCoupling` compares the size-biased count with
  the original count plus one against increasing test functions.
* `integral_stein_le_of_monotoneCoupling` bounds the Stein expectation using only an upper
  bound on the increments of the test function.
* `TauCeti.Probability.variance_occurrences_le_intensity`: under monotone couplings the variance
  of the count is at most its mean.
* `TauCeti.Probability.tvDist_le_of_monotoneCoupling`: Poisson approximation under monotone
  couplings, `2 (1 - e^(-λ)) / λ · (λ - Var W)`.

## Implementation notes

The comparison applies to `k ↦ D k - f(k)` whenever the increments of `f` are bounded above
by `D`. For the Poisson Stein solution this gives the event bound with the sharp increment
factor from `abs_poissonSteinSolution_succ_sub_le`.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorem 4.19, Lemma 4.4 and Example 4.15.
* A. D. Barbour, Lars Holst and Svante Janson, *Poisson Approximation*, Oxford University Press,
  1992, Chapter 2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- If no indicator other than the `i`-th is larger in `y` than in `x`, then `y` has at most one
more occurrence than `x`. -/
private theorem occurrences_le_occurrences_add_one {i : ι} {x y : ι → Bool}
    (h : ∀ j, j ≠ i → y j ≤ x j) : occurrences y ≤ occurrences x + 1 := by
  classical
  rw [occurrences_def, occurrences_def]
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_insert_le i _)
  rw [Finset.mem_filter] at hj
  rw [Finset.mem_insert, Finset.mem_filter]
  by_cases hji : j = i
  · exact .inl hji
  · exact .inr ⟨Finset.mem_univ j, Bool.le_iff_imp.1 (h j hji) hj.2⟩

omit [Fintype ι] in
/-- Monotone couplings force negative correlation: if some coupling of `ξ` with `ξ` conditioned on
`xᵢ = true` does not increase the `j`-th indicator, then
`P(xᵢ = xⱼ = true) ≤ P(xᵢ = true) P(xⱼ = true)`. -/
theorem measureReal_and_le_mul_of_monotoneCoupling {ξ : Measure (ι → Bool)} {i j : ι}
    {γ : Measure ((ι → Bool) × (ι → Bool))} (hγ : IsCoupling γ ξ (ξ[|{x | x i = true}]))
    (hle : ∀ᵐ z ∂γ, z.2 j ≤ z.1 j) :
    ξ.real {x | x i = true ∧ x j = true} ≤
      ξ.real {x | x i = true} * ξ.real {x | x j = true} := by
  have hm (k : ι) : MeasurableSet {x : ι → Bool | x k = true} :=
    measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  have : IsFiniteMeasure ξ := ⟨by rw [hγ.measure_univ_eq]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  -- Under the coupling the conditional probability of `xⱼ = true` is at most its probability.
  have hcond : (ξ[|{x | x i = true}]).real {x | x j = true} ≤ ξ.real {x | x j = true} := by
    rw [← hγ.measurePreserving_snd.measureReal_preimage (hm j).nullMeasurableSet,
      ← hγ.measurePreserving_fst.measureReal_preimage (hm j).nullMeasurableSet]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (hle.mono fun z hz ↦ Bool.le_iff_imp.1 hz))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcond measureReal_nonneg)
  rw [mul_comm, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    cond_mul_eq_inter (hm i), Set.ofPred_and]

section

variable (ξ : Measure (ι → Bool))
  (hc : ∀ i, ξ {x | x i = true} ≠ 0 → ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
    IsCoupling γ ξ (ξ[|{x | x i = true}]) ∧ ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.2 j ≤ z.1 j)

include hc

/-- A coupling with a conditioned law forces normalization unless all indicators vanish. -/
private theorem ae_occurrences_eq_zero_or_isProbabilityMeasure :
    ((∀ᵐ x ∂ξ, occurrences x = 0) ∧ intensity ξ = 0) ∨ IsProbabilityMeasure ξ := by
  by_cases h0 : ∀ i, ξ {x | x i = true} = 0
  · exact .inl ⟨ae_occurrences_eq_zero h0, by simp [intensity_def, measureReal_def, h0]⟩
  right
  obtain ⟨i, hi⟩ := not_forall.1 h0
  obtain ⟨γ, hγ, -⟩ := hc i hi
  have hu := hγ.measure_univ_eq
  refine ⟨hu.trans ((IsZeroOrProbabilityMeasure.measure_univ
    (μ := ξ[|{x | x i = true}])).resolve_left fun h ↦ hi ?_)⟩
  exact measure_mono_null (Set.subset_univ _) (hu.trans h)

/-- For negatively related indicators, the size-biased count is stochastically bounded by
the original count plus one. The comparison is multiplied by the mean so it also holds when
all success probabilities vanish. -/
theorem integral_occurrences_mul_le_of_monotoneCoupling {g : ℕ → ℝ} (hg : Monotone g) :
    ∫ x, (occurrences x : ℝ) * g (occurrences x) ∂ξ ≤
      (intensity ξ : ℝ) * ∫ x, g (occurrences x + 1) ∂ξ := by
  rcases ae_occurrences_eq_zero_or_isProbabilityMeasure ξ hc with ⟨hae, h0⟩ | hξ
  · rw [h0, NNReal.coe_zero, zero_mul, ← integral_zero (μ := ξ) (G := ℝ)]
    exact le_of_eq (integral_congr_ae (hae.mono fun x hx ↦ by simp [hx]))
  have h := integral_occurrences_smul_eq_sum_integral_cond ξ (fun x ↦ g (occurrences x))
  simp only [smul_eq_mul] at h
  rw [h, coe_intensity, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : ξ {x | x i = true} = 0
  · simp [measureReal_def, hi]
  obtain ⟨γ, hγ, hle⟩ := hc i hi
  have := hγ.isProbabilityMeasure
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  rw [← hγ.integral_comp_snd (measurable_of_finite _).aestronglyMeasurable,
    ← hγ.integral_comp_fst (measurable_of_finite _).aestronglyMeasurable]
  refine integral_mono_ae .of_finite .of_finite ?_
  filter_upwards [hle] with z hz
  exact hg (occurrences_le_occurrences_add_one hz)

/-- The Poisson Stein operator on a count of negatively related indicators has mean at most
`D (λ - Var W)` for any test function with increments bounded above by `D`. -/
theorem integral_stein_le_of_monotoneCoupling {f : ℕ → ℝ} {D : ℝ}
    (hf : ∀ n, f (n + 1) - f n ≤ D) :
    ∫ x, ((intensity ξ : ℝ) * f (occurrences x + 1) - occurrences x * f (occurrences x)) ∂ξ ≤
      D * ((intensity ξ : ℝ) - variance (fun x ↦ (occurrences x : ℝ)) ξ) := by
  rcases ae_occurrences_eq_zero_or_isProbabilityMeasure ξ hc with ⟨hae, h0⟩ | hξ
  · have hzero : (fun x ↦ (occurrences x : ℝ)) =ᵐ[ξ] 0 :=
      hae.mono fun x hx ↦ by simp [hx]
    rw [variance_congr hzero, variance_zero, h0, NNReal.coe_zero, sub_zero, mul_zero,
      ← integral_zero (μ := ξ) (G := ℝ)]
    exact le_of_eq (integral_congr_ae (hae.mono fun x hx ↦ by simp [hx]))
  let g (n : ℕ) := D * n - f n
  have hg : Monotone g := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    simp only [g, Nat.cast_add, Nat.cast_one]
    linarith [hf n]
  have h := integral_occurrences_mul_le_of_monotoneCoupling ξ hc hg
  have hmul (n : ℕ) : (n : ℝ) * g n = D * (n : ℝ) ^ 2 - n * f n := by
    dsimp only [g]
    ring
  simp_rw [hmul, g, Nat.cast_add, Nat.cast_one] at h
  simp only [integral_sub .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_const_mul, integral_occurrences, integral_const, probReal_univ, one_smul] at h
  rw [integral_sub .of_finite .of_finite, integral_const_mul,
    variance_eq_sub MemLp.of_discrete, integral_occurrences]
  simp only [Pi.pow_apply]
  linarith only [h]

end

/-- Under monotone couplings, the variance of the number of occurrences is at most its mean, the
intensity. Suppose that for each `i` with `P(xᵢ = true) ≠ 0` there is a coupling `γ` of `ξ` with
`ξ` conditioned on `xᵢ = true` under which, almost surely, every indicator other than the `i`-th
of the second coordinate is at most the same indicator of the first. No normalization of `ξ` is
assumed: such a coupling forces `ξ` to be a probability measure as soon as some `P(xᵢ = true)` is
nonzero, and otherwise the count is `0` almost surely. -/
theorem variance_occurrences_le_intensity (ξ : Measure (ι → Bool))
    (hc : ∀ i, ξ {x | x i = true} ≠ 0 → ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
      IsCoupling γ ξ (ξ[|{x | x i = true}]) ∧ ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.2 j ≤ z.1 j) :
    variance (fun x ↦ (occurrences x : ℝ)) ξ ≤ intensity ξ := by
  have h := integral_stein_le_of_monotoneCoupling ξ hc (f := fun _ ↦ 0) (D := 1)
    (fun _ ↦ by simp)
  simpa using h

/-- **Poisson approximation under monotone couplings.** Suppose that for each `i` with
`P(xᵢ = true) ≠ 0` there is a coupling `γ` of `ξ` with `ξ` conditioned on `xᵢ = true` under which,
almost surely, every indicator other than the `i`-th of the second coordinate is at most the same
indicator of the first. Then the law of the number `W` of occurrences is within
`2 (1 - e^(-λ)) / λ · (λ - Var W)` of `Po(λ)`, where `λ` is the intensity. -/
theorem tvDist_le_of_monotoneCoupling (ξ : Measure (ι → Bool)) [IsProbabilityMeasure ξ]
    (hc : ∀ i, ξ {x | x i = true} ≠ 0 → ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
      IsCoupling γ ξ (ξ[|{x | x i = true}]) ∧ ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.2 j ≤ z.1 j) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ) *
        ((intensity ξ : ℝ) - variance (fun x ↦ (occurrences x : ℝ)) ξ) := by
  rw [mul_assoc]
  refine tvDist_le_of_integral_stein_le ξ fun A ↦ ?_
  exact integral_stein_le_of_monotoneCoupling ξ hc
    (fun n ↦ (le_abs_self _).trans (abs_poissonSteinSolution_succ_sub_le (intensity ξ) A n))

end TauCeti.Probability
