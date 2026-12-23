/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Approximation.Poisson.LocalDependence
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Stein

/-!
# Poisson approximation by monotone couplings

Let `W` count the successes in a finite family of indicators of total mean `λ`. Suppose that
for each success of positive probability we can couple the conditioned family to the original
family so that no other indicator increases. Then the conditional count is at most `W + 1`
in this coupling.

* `integral_occurrences_mul_le_of_monotoneCoupling` compares the size-biased count with
  `W + 1` against increasing test functions, without dividing by the mean.
* `variance_occurrences_le_intensity_of_monotoneCoupling` gives `Var W ≤ λ`.
* `tvDist_le_of_monotoneCoupling` bounds the total variation distance from the Poisson law
  of mean `λ` by `2 (1 - exp (-λ)) / λ · (λ - Var W)`.

The comparison applies to `k ↦ D k - f(k)` whenever the increments of `f` are bounded above
by `D`. For the Poisson Stein solution this gives the event bound with the sharp increment
factor from `abs_poissonSteinSolution_succ_sub_le`.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 4.19 and Lemma 4.4 (arXiv:1109.1880v1). We retain the increment factor of the
  lemma and use total variation with maximum distance two.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- Weighting a finite measure by the number of occurrences amounts to summing over the
conditional laws given each success, weighted by the mass of that success. -/
theorem integral_occurrences_mul_eq_sum_integral_cond (ξ : Measure (ι → Bool))
    [IsFiniteMeasure ξ] (g : (ι → Bool) → ℝ) :
    ∫ x, (occurrences x : ℝ) * g x ∂ξ =
      ∑ i, ξ.real {x | x i = true} * ∫ x, g x ∂ξ[|{x | x i = true}] := by
  simp_rw [occurrences_eq_sum_toNat, Nat.cast_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := ξ.toNNReal_smul_integral_cond_eq_setIntegral {x | x i = true} g (measure_ne_top _ _)
  rw [NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def, smul_eq_mul] at h
  rw [h, ← integral_indicator (Set.toFinite _).measurableSet]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  cases hx : x i <;> simp [hx]

variable (ξ : Measure (ι → Bool)) [IsProbabilityMeasure ξ]
  (hc : ∀ i, ξ {x | x i = true} ≠ 0 → ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
    IsCoupling γ ξ (ξ[|{x | x i = true}]) ∧ ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.2 j ≤ z.1 j)

include hc

/-- For negatively related indicators, the size-biased count is stochastically bounded by
the original count plus one. The comparison is multiplied by the mean so it also holds when
all success probabilities vanish. -/
theorem integral_occurrences_mul_le_of_monotoneCoupling {g : ℕ → ℝ} (hg : Monotone g) :
    ∫ x, (occurrences x : ℝ) * g (occurrences x) ∂ξ ≤
      (intensity ξ : ℝ) * ∫ x, g (occurrences x + 1) ∂ξ := by
  classical
  rw [integral_occurrences_mul_eq_sum_integral_cond, coe_intensity, Finset.sum_mul]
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
  apply hg
  rw [occurrences_def, occurrences_def]
  refine (Finset.card_le_card ?_).trans (Finset.card_insert_le i _)
  intro j hj
  by_cases hji : j = i
  · exact Finset.mem_insert.mpr (.inl hji)
  have h := hz j hji
  rw [(Finset.mem_filter.mp hj).2] at h
  exact Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_true_le h⟩)

/-- The Poisson Stein operator on a count of negatively related indicators has mean at most
`D (λ - Var W)` for any test function with increments bounded above by `D`. -/
theorem integral_stein_le_of_monotoneCoupling {f : ℕ → ℝ} {D : ℝ}
    (hf : ∀ n, f (n + 1) - f n ≤ D) :
    ∫ x, ((intensity ξ : ℝ) * f (occurrences x + 1) - occurrences x * f (occurrences x)) ∂ξ ≤
      D * ((intensity ξ : ℝ) - variance (fun x ↦ (occurrences x : ℝ)) ξ) := by
  let g (n : ℕ) := D * n - f n
  have hg : Monotone g := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    simp only [g, Nat.cast_add, Nat.cast_one]
    linarith [hf n]
  have h := integral_occurrences_mul_le_of_monotoneCoupling ξ hc hg
  have h₂ : MemLp (fun x ↦ (occurrences x : ℝ)) 2 ξ :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 .of_finite
  have hmul (n : ℕ) : (n : ℝ) * g n = D * (n : ℝ) ^ 2 - n * f n := by
    dsimp only [g]
    ring
  simp_rw [hmul, g, Nat.cast_add, Nat.cast_one] at h
  simp only [integral_sub .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_const_mul, integral_occurrences, integral_const, probReal_univ, one_smul] at h
  rw [integral_sub .of_finite .of_finite, integral_const_mul, variance_eq_sub h₂,
    integral_occurrences]
  simp only [Pi.pow_apply]
  linarith only [h]

/-- A count of negatively related indicators has variance at most its mean. -/
theorem variance_occurrences_le_intensity_of_monotoneCoupling :
    variance (fun x ↦ (occurrences x : ℝ)) ξ ≤ intensity ξ := by
  have h := integral_stein_le_of_monotoneCoupling ξ hc (f := fun _ ↦ 0) (D := 1)
    (fun _ ↦ by simp)
  simpa using h

/-- **Poisson approximation by monotone couplings.** Suppose the law given each success of
positive probability can be coupled to the original law so that no other indicator increases.
Then the total variation distance from the Poisson law of the same mean is bounded by twice
the Stein factor times the difference between the mean and variance of the count. -/
theorem tvDist_le_of_monotoneCoupling :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ) *
        ((intensity ξ : ℝ) - variance (fun x ↦ (occurrences x : ℝ)) ξ) := by
  rcases eq_zero_or_pos (intensity ξ) with h0 | hr
  · simp [map_occurrences_eq_dirac_zero h0, h0, poissonMeasure_zero]
  rw [mul_assoc]
  refine (tvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ ?_
  have h := integral_stein_le_of_monotoneCoupling ξ hc
    (fun n ↦ (le_abs_self _).trans (abs_poissonSteinSolution_succ_sub_le (intensity ξ) A n))
  simp_rw [poissonSteinSolution_stein hr, ← Set.indicator_comp_right, Pi.one_comp] at h
  rw [integral_sub .of_finite .of_finite, integral_indicator_one (hA.preimage
    (measurable_of_finite _)), integral_const, probReal_univ, one_smul] at h
  rw [map_measureReal_apply (measurable_of_finite _) hA, add_comm]
  exact sub_le_iff_le_add.mp h

end TauCeti.Probability
