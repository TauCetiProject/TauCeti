/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Approximation.Poisson.LocalDependence
import TauCeti.Probability.ConditionalProbability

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

* `TauCeti.Probability.variance_occurrences_le_intensity`: under monotone couplings the variance
  of the count is at most its mean.
* `TauCeti.Probability.tvDist_le_of_monotoneCoupling`: Poisson approximation under monotone
  couplings, `2 (1 - e^(-λ)) / λ · (λ - Var W)`.

## Implementation notes

Write `pᵢ` for the probability that the `i`-th indicator is `true`. Then `E[xᵢ g(x)]` is `pᵢ`
times the mean of `g` under the conditioned law. Under the coupling `γ` for the index `i`, with
pairs `(x, y)`, this gives `E[pᵢ f(W + 1) - xᵢ f(W)] = pᵢ E_γ[f(W(x) + 1) - f(W(y))]`, and the
monotonicity makes `W(x) + 1 - W(y)` nonnegative. With the Lipschitz constant `D` of `f` each
summand is at most `D (pᵢ (λ + 1) - E[xᵢ W])`, and these sum to `D (λ - Var W)`. The Chen-Stein
reduction `TauCeti.Probability.tvDist_le_of_abs_integral_stein_le` turns this into the bound on
`tvDist`.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorem 4.19 and Example 4.15.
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
  · have hle := h j hji
    rw [hj.2] at hle
    exact .inr ⟨Finset.mem_univ j, top_le_iff.1 hle⟩

omit [Fintype ι] in
/-- The mean of the `i`-th indicator times `g` is the probability of the `i`-th event times the
mean of `g` given that event. -/
private theorem integral_toNat_mul_eq_measureReal_mul_integral_cond (ξ : Measure (ι → Bool))
    [IsFiniteMeasure ξ] (i : ι) (g : (ι → Bool) → ℝ) :
    ∫ x, ((x i).toNat : ℝ) * g x ∂ξ =
      ξ.real {x | x i = true} * ∫ x, g x ∂ξ[|{x | x i = true}] := by
  have hs : MeasurableSet {x : ι → Bool | x i = true} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have h := ξ.toNNReal_smul_integral_cond_eq_setIntegral {x | x i = true} g (measure_ne_top _ _)
  rw [NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal, smul_eq_mul] at h
  rw [measureReal_def, h, ← integral_indicator hs]
  congr 1
  funext x
  cases hx : x i <;> simp [hx]

/-- The Chen-Stein bound for one index `i` under a monotone coupling, for a function `f` with
Lipschitz constant `D`. -/
private theorem abs_integral_stein_summand_le {ξ : Measure (ι → Bool)} [IsProbabilityMeasure ξ]
    {i : ι} (hc : ξ {x | x i = true} ≠ 0 → ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
      IsCoupling γ ξ (ξ[|{x | x i = true}]) ∧ ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.2 j ≤ z.1 j)
    {f : ℕ → ℝ} {D : ℝ} (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    |∫ x, (ξ.real {x | x i = true} * f (occurrences x + 1) - (x i).toNat * f (occurrences x)) ∂ξ| ≤
      D * (ξ.real {x | x i = true} * (intensity ξ + 1) -
        ∫ x, ((x i).toNat : ℝ) * occurrences x ∂ξ) := by
  rw [integral_sub .of_finite .of_finite, integral_const_mul,
    integral_toNat_mul_eq_measureReal_mul_integral_cond,
    integral_toNat_mul_eq_measureReal_mul_integral_cond ξ i fun x ↦ (occurrences x : ℝ),
    ← integral_occurrences, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
  rcases eq_or_ne (ξ {x | x i = true}) 0 with h0 | h0
  · simp [measureReal_def, h0]
  obtain ⟨γ, hγ, hmono⟩ := hc h0
  have := hγ.isProbabilityMeasure
  -- Transfer the four means to the coupling `γ`, where the pairs can be compared pointwise.
  have e₁ : ∫ z, f (occurrences z.1 + 1) ∂γ = ∫ x, f (occurrences x + 1) ∂ξ :=
    hγ.integral_comp_fst (f := fun x ↦ f (occurrences x + 1))
      (measurable_of_finite _).aestronglyMeasurable
  have e₂ : ∫ z, f (occurrences z.2) ∂γ = ∫ x, f (occurrences x) ∂ξ[|{x | x i = true}] :=
    hγ.integral_comp_snd (f := fun x ↦ f (occurrences x))
      (measurable_of_finite _).aestronglyMeasurable
  have e₃ : ∫ z, (occurrences z.1 : ℝ) ∂γ = ∫ x, (occurrences x : ℝ) ∂ξ :=
    hγ.integral_comp_fst (f := fun x ↦ (occurrences x : ℝ))
      (measurable_of_finite _).aestronglyMeasurable
  have e₄ : ∫ z, (occurrences z.2 : ℝ) ∂γ = ∫ x, (occurrences x : ℝ) ∂ξ[|{x | x i = true}] :=
    hγ.integral_comp_snd (f := fun x ↦ (occurrences x : ℝ))
      (measurable_of_finite _).aestronglyMeasurable
  have key : |∫ z, (f (occurrences z.1 + 1) - f (occurrences z.2)) ∂γ| ≤
      ∫ z, D * ((occurrences z.1 : ℝ) + 1 - occurrences z.2) ∂γ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae .of_finite .of_finite ?_)
    filter_upwards [hmono] with z hz
    have hle : ((occurrences z.2 : ℕ) : ℝ) ≤ occurrences z.1 + 1 := by
      exact_mod_cast occurrences_le_occurrences_add_one hz
    have h := hf (occurrences z.1 + 1) (occurrences z.2)
    push_cast at h
    rwa [abs_of_nonneg (a := (occurrences z.1 : ℝ) + 1 - occurrences z.2) (by linarith)] at h
  rw [integral_sub .of_finite .of_finite, e₁, e₂, integral_const_mul,
    integral_sub .of_finite .of_finite, integral_add .of_finite (integrable_const _), e₃, e₄,
    integral_const, probReal_univ, one_smul] at key
  refine (mul_le_mul_of_nonneg_left key measureReal_nonneg).trans_eq ?_
  ring

/-- The terms `pᵢ (λ + 1) - E[xᵢ W]` sum to `λ - Var W`. -/
private theorem sum_measureReal_mul_sub_integral_eq (ξ : Measure (ι → Bool))
    [IsProbabilityMeasure ξ] :
    ∑ i, (ξ.real {x | x i = true} * (intensity ξ + 1) -
        ∫ x, ((x i).toNat : ℝ) * occurrences x ∂ξ) =
      intensity ξ - variance (fun x ↦ (occurrences x : ℝ)) ξ := by
  have hsq : ∀ x : ι → Bool, (occurrences x : ℝ) ^ 2 =
      ∑ i, ((x i).toNat : ℝ) * occurrences x := fun x ↦ by
    rw [sq, ← Finset.sum_mul]
    congr 1
    rw [occurrences_eq_sum_toNat, Nat.cast_sum]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← coe_intensity,
    ← integral_finsetSum _ fun _ _ ↦ .of_finite, ← integral_congr_ae (.of_forall hsq),
    variance_eq_sub .of_discrete]
  simp only [Pi.pow_apply]
  rw [integral_occurrences]
  ring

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
  by_cases h0 : ∀ i, ξ {x | x i = true} = 0
  · have hae : (fun x ↦ (occurrences x : ℝ)) =ᵐ[ξ] 0 := by
      filter_upwards [ae_all_iff.2 fun i ↦ measure_eq_zero_iff_ae_notMem.1 (h0 i)] with x hx
      simpa [occurrences_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] using hx
    rw [variance_congr hae, variance_zero]
    exact NNReal.coe_nonneg _
  obtain ⟨i, hi⟩ := not_forall.1 h0
  obtain ⟨γ, hγ, -⟩ := hc i hi
  -- The coupling gives `ξ` the total mass of the conditioned law, which is `0` or `1`.
  have : IsProbabilityMeasure ξ := by
    have hu := hγ.measure_univ_eq
    refine ⟨hu.trans ((IsZeroOrProbabilityMeasure.measure_univ
      (μ := ξ[|{x | x i = true}])).resolve_left fun h ↦ hi ?_)⟩
    exact measure_mono_null (Set.subset_univ _) (hu.trans h)
  have h : 0 ≤ (intensity ξ : ℝ) - variance (fun x ↦ (occurrences x : ℝ)) ξ := by
    rw [← sum_measureReal_mul_sub_integral_eq]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa using (abs_nonneg _).trans
      (abs_integral_stein_summand_le (hc i) (f := Nat.cast) (D := 1) fun m n ↦ by simp)
  linarith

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
  refine tvDist_le_of_abs_integral_stein_le ξ fun f hf ↦ ?_
  have hpt : ∀ x : ι → Bool, (intensity ξ : ℝ) * f (occurrences x + 1) -
      occurrences x * f (occurrences x) = ∑ i, (ξ.real {x | x i = true} *
        f (occurrences x + 1) - (x i).toNat * f (occurrences x)) := fun x ↦ by
    have hW : (occurrences x : ℝ) = ∑ i, ((x i).toNat : ℝ) := by
      rw [occurrences_eq_sum_toNat, Nat.cast_sum]
    rw [coe_intensity, hW, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [integral_congr_ae (.of_forall hpt), integral_finsetSum _ fun _ _ ↦ .of_finite,
    ← sum_measureReal_mul_sub_integral_eq, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ abs_integral_stein_summand_le (hc i) hf)

end TauCeti.Probability
