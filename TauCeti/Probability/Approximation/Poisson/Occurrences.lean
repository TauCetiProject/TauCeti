/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Poisson.Stein.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Counts of indicators and Poisson approximation

For a finite family of indicators with joint law `ξ`, let `W` count the successes and let
`λ` be its mean. Both local dependence and monotone coupling arguments bound the expectation
of the Poisson Stein operator `λ f(W + 1) - W f(W)` to control the distance to `Po(λ)`.

## Main definitions

* `TauCeti.Probability.occurrences x`: the number of `i` with `x i = true`.
* `TauCeti.Probability.intensity ξ`: the sum over `i` of the probability that `x i = true`.

## Main statements

* `TauCeti.Probability.integral_occurrences`: the mean of `occurrences` under `ξ` is the
  intensity of `ξ`.
* `TauCeti.Probability.map_occurrences_eq_dirac_zero`: at intensity `0`, the count is `0`
  almost surely.
* `TauCeti.Probability.integral_occurrences_smul_eq_sum_integral_cond` expresses weighting by
  the count as a sum of integrals conditional on individual successes.
* `TauCeti.Probability.tvDist_le_of_integral_stein_le` turns one-sided bounds for the Stein
  solutions of all events into a total variation bound, including at zero intensity.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The number of indicators of `x : ι → Bool` that are `true`. -/
def occurrences (x : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

/-- The intensity of a law `ξ` of a family of indicators: the sum over `i` of the probability
that the `i`-th indicator is `true`. It is the mean of `occurrences` under `ξ`
(`TauCeti.Probability.integral_occurrences`). -/
noncomputable def intensity (ξ : Measure (ι → Bool)) : ℝ≥0 :=
  ∑ i, (ξ.real {x | x i = true}).toNNReal

/-- The defining formula of `occurrences`. -/
theorem occurrences_def (x : ι → Bool) :
    occurrences x = (Finset.univ.filter fun i ↦ x i = true).card :=
  (rfl)

/-- The defining formula of `intensity`. -/
theorem intensity_def (ξ : Measure (ι → Bool)) :
    intensity ξ = ∑ i, (ξ.real {x | x i = true}).toNNReal :=
  (rfl)

/-- The number of occurrences is the sum of the indicators. -/
theorem occurrences_eq_sum_toNat (x : ι → Bool) : occurrences x = ∑ i, (x i).toNat := by
  rw [occurrences_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by cases x i <;> rfl

/-- Setting the indicators in `s` to `false` lowers the count by the number of indicators in `s`
that are `true`. -/
theorem occurrences_ite_add_sum_toNat [DecidableEq ι] (s : Finset ι) (x : ι → Bool) :
    occurrences (fun j ↦ if j ∈ s then false else x j) + ∑ j ∈ s, (x j).toNat =
      occurrences x := by
  rw [occurrences_eq_sum_toNat, occurrences_eq_sum_toNat, ← Fintype.sum_ite_mem s,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ s <;> simp [hj]

/-- The intensity as a real number is the sum of the probabilities of the indicators. -/
theorem coe_intensity (ξ : Measure (ι → Bool)) :
    (intensity ξ : ℝ) = ∑ i, ξ.real {x | x i = true} := by
  simp [intensity_def, Real.coe_toNNReal _ measureReal_nonneg]

omit [Fintype ι] in
/-- The mean of an indicator is its probability. -/
theorem integral_toNat_apply (ξ : Measure (ι → Bool)) (i : ι) :
    ∫ x, ((x i).toNat : ℝ) ∂ξ = ξ.real {x | x i = true} := by
  rw [← integral_indicator_one (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)]
  congr 1
  funext x
  cases h : x i <;> simp [h]

omit [Fintype ι] in
/-- The mean of the product of two indicators is the probability that both are `true`. -/
theorem integral_toNat_mul_toNat_apply (ξ : Measure (ι → Bool)) (i j : ι) :
    ∫ x, ((x i).toNat : ℝ) * (x j).toNat ∂ξ = ξ.real {x | x i = true ∧ x j = true} := by
  rw [Set.ofPred_and, ← integral_indicator_one
    ((measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_const))]
  congr 1
  funext x
  cases h : x i <;> cases h' : x j <;> simp [h, h']

/-- The mean of the number of occurrences is the intensity. -/
theorem integral_occurrences (ξ : Measure (ι → Bool)) [IsFiniteMeasure ξ] :
    ∫ x, (occurrences x : ℝ) ∂ξ = intensity ξ := by
  simp_rw [occurrences_eq_sum_toNat, Nat.cast_sum]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite, coe_intensity]
  exact Finset.sum_congr rfl fun i _ ↦ integral_toNat_apply ξ i

/-- Weighting a finite measure by the number of occurrences amounts to summing over the
conditional laws given each success, weighted by the mass of that success. -/
theorem integral_occurrences_smul_eq_sum_integral_cond {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : Measure (ι → Bool)) [IsFiniteMeasure ξ] (g : (ι → Bool) → E) :
    ∫ x, (occurrences x : ℝ) • g x ∂ξ =
      ∑ i, ξ.real {x | x i = true} • ∫ x, g x ∂ξ[|{x | x i = true}] := by
  simp_rw [occurrences_eq_sum_toNat, Nat.cast_sum, Finset.sum_smul]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := ξ.toNNReal_smul_integral_cond_eq_setIntegral {x | x i = true} g (measure_ne_top _ _)
  rw [NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at h
  rw [h, ← integral_indicator (Set.toFinite _).measurableSet]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  cases hx : x i <;> simp [hx]

/-- At intensity `0`, no indicator is `true` almost surely, so the law of the number of
occurrences is the Dirac mass at `0`. -/
theorem map_occurrences_eq_dirac_zero {ξ : Measure (ι → Bool)} [IsProbabilityMeasure ξ]
    (h : intensity ξ = 0) : ξ.map occurrences = Measure.dirac 0 := by
  have hp : ∀ i, ξ {x | x i = true} = 0 := fun i ↦ by
    have hi := Finset.sum_eq_zero_iff.1 ((intensity_def ξ).symm.trans h) i (Finset.mem_univ i)
    rw [Real.toNNReal_eq_zero] at hi
    exact (measureReal_eq_zero_iff).1 (le_antisymm hi measureReal_nonneg)
  have hae : ∀ᵐ x ∂ξ, occurrences x = 0 := by
    filter_upwards [ae_all_iff.2 fun i ↦ measure_eq_zero_iff_ae_notMem.1 (hp i)] with x hx
    rw [occurrences_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ↦ hx i
  rw [Measure.map_congr (g := fun _ ↦ 0) hae, Measure.map_const, measure_univ, one_smul]

/-- A one-sided bound on the mean of the Poisson Stein operator for each event at positive
intensity gives a total variation bound for the count, also valid at zero intensity. -/
theorem tvDist_le_of_integral_stein_le (ξ : Measure (ι → Bool)) [IsProbabilityMeasure ξ]
    {b : ℝ} (hstein : 0 < intensity ξ → ∀ A : Set ℕ,
      ∫ x, ((intensity ξ : ℝ) * poissonSteinSolution (intensity ξ) A (occurrences x + 1) -
        occurrences x * poissonSteinSolution (intensity ξ) A (occurrences x)) ∂ξ ≤
          (1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ * b) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ) * b := by
  rcases eq_zero_or_pos (intensity ξ) with h0 | hr
  · simp [map_occurrences_eq_dirac_zero h0, h0, poissonMeasure_zero]
  rw [mul_assoc]
  refine (tvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ ?_
  have h := hstein hr A
  simp_rw [poissonSteinSolution_stein hr, ← Set.indicator_comp_right, Pi.one_comp] at h
  rw [integral_sub .of_finite .of_finite, integral_indicator_one (hA.preimage
    (measurable_of_finite _)), integral_const, probReal_univ, one_smul] at h
  rw [map_measureReal_apply (measurable_of_finite _) hA, add_comm]
  exact sub_le_iff_le_add.mp h

end TauCeti.Probability
