/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Stein.Basic

/-!
# The Chen-Stein method for counts of indicators

A family of indicators indexed by a finite type `ι` is described by its joint law, a measure `ξ`
on `ι → Bool`. This file defines the number of indicators that are `true` and the intensity of
`ξ`, the sum of the probabilities of the indicators, and reduces the total variation distance
between the law of the count and the Poisson law with the same mean to a bound on the Stein
expectation `E[λ f(W + 1) - W f(W)]` for Lipschitz functions `f`. The theorems on dependency
neighbourhoods, on monotone couplings and on increasing couplings all bound the distance through
this reduction.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`. At intensity `0` the factor `(1 - exp (-λ)) / λ` is Lean's `0`, and the bounds hold as
written there.

## Main definitions

* `TauCeti.Probability.occurrences x`: the number of `i` with `x i = true`.
* `TauCeti.Probability.intensity ξ`: the sum over `i` of the probability that `x i = true`.

## Main statements

* `TauCeti.Probability.integral_toNat_mul_eq_measureReal_mul_integral_cond`: the mean of an
  indicator times `g` is the probability of its event times the mean of `g` given that event.
* `TauCeti.Probability.integral_occurrences`: the mean of `occurrences` under `ξ` is the
  intensity of `ξ`.
* `TauCeti.Probability.ae_occurrences_eq_zero`: if no indicator is `true` with positive
  probability, the count is `0` almost everywhere.
* `TauCeti.Probability.map_occurrences_eq_dirac_zero`: at intensity `0`, the count is `0`
  almost surely.
* `TauCeti.Probability.abs_integral_stein_le_sum`: the Stein expectation splits over the
  indicators, so bounds on the summands `E[pᵢ f(W + 1) - xᵢ f(W)]` add up to a bound on it.
* `TauCeti.Probability.sum_measureReal_mul_sub_integral_eq`: the terms `pᵢ (λ + 1) - E[xᵢ W]`
  add up to `λ - Var W`.
* `TauCeti.Probability.abs_integral_stein_summand_le_of_isCoupling`: under any coupling `γ` of `ξ`
  with `ξ` conditioned on `xᵢ = true`, with pairs `(x, y)`, the summand `E[pᵢ f(W + 1) - xᵢ f(W)]`
  is at most `D pᵢ E_γ|W(x) + 1 - W(y)|` in absolute value, for `f` with Lipschitz constant `D`.
* `TauCeti.Probability.measureReal_mul_integral_sub_eq_of_isCoupling`: under such a coupling,
  `pᵢ E_γ[W(x) + 1 - W(y)] = pᵢ (λ + 1) - E[xᵢ W]`.
* `TauCeti.Probability.tvDist_le_of_abs_integral_stein_le`: the Chen-Stein reduction, which bounds
  the distance from the Poisson law by bounds on `E[λ f(W + 1) - W f(W)]` for the functions `f`
  that are Lipschitz with the Stein factor as constant.

## Implementation notes

For `A ⊆ ℕ` and the Stein solution `f = TauCeti.Probability.poissonSteinSolution λ A`, the
difference `ξ(W ∈ A) - Po(λ)(A)` is `E[λ f(W + 1) - W f(W)]`, and `f` is Lipschitz with constant
`(1 - e^(-λ)) / λ` (`TauCeti.Probability.abs_poissonSteinSolution_sub_le`).

## References

* Louis H. Y. Chen, *Poisson approximation for dependent trials*, Annals of Probability 3 (1975),
  534-545.
* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Section 4.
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

omit [Fintype ι] in
/-- The mean of the `i`-th indicator times `g` is the probability of the `i`-th event times the
mean of `g` given that event. -/
theorem integral_toNat_mul_eq_measureReal_mul_integral_cond (ξ : Measure (ι → Bool))
    [IsFiniteMeasure ξ] (i : ι) (g : (ι → Bool) → ℝ) :
    ∫ x, ((x i).toNat : ℝ) * g x ∂ξ =
      ξ.real {x | x i = true} * ∫ x, g x ∂ξ[|{x | x i = true}] := by
  have hs : MeasurableSet {x : ι → Bool | x i = true} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  rw [measureReal_def, ← ENNReal.coe_toNNReal_eq_toReal, ← smul_eq_mul, ← NNReal.smul_def,
    ξ.toNNReal_smul_integral_cond_eq_setIntegral _ g (measure_ne_top _ _),
    ← integral_indicator hs]
  congr 1
  funext x
  cases hx : x i <;> simp [hx]

/-- The mean of the number of occurrences is the intensity. -/
theorem integral_occurrences (ξ : Measure (ι → Bool)) [IsFiniteMeasure ξ] :
    ∫ x, (occurrences x : ℝ) ∂ξ = intensity ξ := by
  simp_rw [occurrences_eq_sum_toNat, Nat.cast_sum]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite, coe_intensity]
  exact Finset.sum_congr rfl fun i _ ↦ integral_toNat_apply ξ i

/-- If every indicator is `true` with probability `0`, then the count is `0` almost
everywhere. -/
theorem ae_occurrences_eq_zero {ξ : Measure (ι → Bool)} (h : ∀ i, ξ {x | x i = true} = 0) :
    ∀ᵐ x ∂ξ, occurrences x = 0 := by
  filter_upwards [ae_all_iff.2 fun i ↦ measure_eq_zero_iff_ae_notMem.1 (h i)] with x hx
  rw [occurrences_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ ↦ hx i

/-- At intensity `0`, no indicator is `true` almost surely, so the law of the number of
occurrences is the Dirac mass at `0`. -/
theorem map_occurrences_eq_dirac_zero {ξ : Measure (ι → Bool)} [IsProbabilityMeasure ξ]
    (h : intensity ξ = 0) : ξ.map occurrences = Measure.dirac 0 := by
  have hp : ∀ i, ξ {x | x i = true} = 0 := fun i ↦ by
    have hi := Finset.sum_eq_zero_iff.1 ((intensity_def ξ).symm.trans h) i (Finset.mem_univ i)
    rw [Real.toNNReal_eq_zero] at hi
    exact (measureReal_eq_zero_iff).1 (le_antisymm hi measureReal_nonneg)
  rw [Measure.map_congr (g := fun _ ↦ 0) (ae_occurrences_eq_zero hp), Measure.map_const,
    measure_univ, one_smul]

/-- The Stein expectation `E[λ f(W + 1) - W f(W)]` is the sum over `i` of the summands
`E[pᵢ f(W + 1) - xᵢ f(W)]`, where `pᵢ` is the probability that the `i`-th indicator is `true`.
So if the `i`-th summand is at most `b i` in absolute value, the Stein expectation is at most
`∑ i, b i`. -/
theorem abs_integral_stein_le_sum {ξ : Measure (ι → Bool)} [IsFiniteMeasure ξ] {f : ℕ → ℝ}
    {b : ι → ℝ} (h : ∀ i, |∫ x, (ξ.real {x | x i = true} * f (occurrences x + 1) -
      (x i).toNat * f (occurrences x)) ∂ξ| ≤ b i) :
    |∫ x, ((intensity ξ : ℝ) * f (occurrences x + 1) - occurrences x * f (occurrences x)) ∂ξ| ≤
      ∑ i, b i := by
  have hpt : ∀ x : ι → Bool, (intensity ξ : ℝ) * f (occurrences x + 1) -
      occurrences x * f (occurrences x) = ∑ i, (ξ.real {x | x i = true} *
        f (occurrences x + 1) - (x i).toNat * f (occurrences x)) := fun x ↦ by
    have hc : (occurrences x : ℝ) = ∑ i, ((x i).toNat : ℝ) := by
      rw [occurrences_eq_sum_toNat, Nat.cast_sum]
    rw [coe_intensity, hc, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [integral_congr_ae (.of_forall hpt), integral_finsetSum _ fun _ _ ↦ .of_finite]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ h i)

/-- The terms `pᵢ (λ + 1) - E[xᵢ W]` sum to `λ - Var W`, where `pᵢ` is the probability that the
`i`-th indicator is `true` and `W` is the number of occurrences. -/
theorem sum_measureReal_mul_sub_integral_eq (ξ : Measure (ι → Bool))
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

/-- **The Chen-Stein bound for one index under a coupling.** Let `pᵢ` be the probability that the
`i`-th indicator is `true`, and let `γ` be any coupling of `ξ` with `ξ` conditioned on
`xᵢ = true`, with pairs `(x, y)`. For `f : ℕ → ℝ` with Lipschitz constant `D`, the summand
`E[pᵢ f(W + 1) - xᵢ f(W)]` is at most `D pᵢ E_γ|W(x) + 1 - W(y)|` in absolute value, where `W` is
the number of occurrences. -/
theorem abs_integral_stein_summand_le_of_isCoupling {ξ : Measure (ι → Bool)}
    [IsProbabilityMeasure ξ] {i : ι} {γ : Measure ((ι → Bool) × (ι → Bool))}
    (hγ : IsCoupling γ ξ (ξ[|{x | x i = true}])) {f : ℕ → ℝ} {D : ℝ}
    (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    |∫ x, (ξ.real {x | x i = true} * f (occurrences x + 1) - (x i).toNat * f (occurrences x)) ∂ξ| ≤
      D * (ξ.real {x | x i = true} *
        ∫ z, |(occurrences z.1 : ℝ) + 1 - occurrences z.2| ∂γ) := by
  have := hγ.isProbabilityMeasure
  rw [integral_sub .of_finite .of_finite, integral_const_mul,
    integral_toNat_mul_eq_measureReal_mul_integral_cond, ← mul_sub, abs_mul,
    abs_of_nonneg measureReal_nonneg, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [← hγ.integral_comp_fst (f := fun x ↦ f (occurrences x + 1)) .of_discrete,
    ← hγ.integral_comp_snd (f := fun x ↦ f (occurrences x)) .of_discrete,
    ← integral_sub .of_finite .of_finite, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite fun z ↦ ?_)
  simpa using hf (occurrences z.1 + 1) (occurrences z.2)

/-- Under any coupling `γ` of `ξ` with `ξ` conditioned on `xᵢ = true`, with pairs `(x, y)`,
`pᵢ E_γ[W(x) + 1 - W(y)] = pᵢ (λ + 1) - E[xᵢ W]`, where `pᵢ` is the probability that the `i`-th
indicator is `true`, `W` is the number of occurrences and `λ` is the intensity. -/
theorem measureReal_mul_integral_sub_eq_of_isCoupling {ξ : Measure (ι → Bool)}
    [IsProbabilityMeasure ξ] {i : ι} {γ : Measure ((ι → Bool) × (ι → Bool))}
    (hγ : IsCoupling γ ξ (ξ[|{x | x i = true}])) :
    ξ.real {x | x i = true} * ∫ z, ((occurrences z.1 : ℝ) + 1 - occurrences z.2) ∂γ =
      ξ.real {x | x i = true} * (intensity ξ + 1) -
        ∫ x, ((x i).toNat : ℝ) * occurrences x ∂ξ := by
  have := hγ.isProbabilityMeasure
  rw [integral_sub .of_finite .of_finite, integral_add .of_finite .of_finite,
    hγ.integral_comp_fst (f := fun x ↦ (occurrences x : ℝ)) .of_discrete,
    hγ.integral_comp_snd (f := fun x ↦ (occurrences x : ℝ)) .of_discrete, integral_occurrences,
    integral_toNat_mul_eq_measureReal_mul_integral_cond ξ i fun x ↦ (occurrences x : ℝ)]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- **The Chen-Stein reduction** for a count of indicators. Let `λ` be the intensity of `ξ` and
`D = (1 - e^(-λ)) / λ`. If `|E[λ f(W + 1) - W f(W)]| ≤ D c` for every `f : ℕ → ℝ` that is
Lipschitz with constant `D`, where `W` is the number of occurrences, then the law of `W` is within
`2 D c` of `Po(λ)`. -/
theorem tvDist_le_of_abs_integral_stein_le (ξ : Measure (ι → Bool)) [IsProbabilityMeasure ξ]
    {c : ℝ} (h : ∀ f : ℕ → ℝ,
      (∀ m n : ℕ, |f m - f n| ≤ (1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ * |(m : ℝ) - n|) →
        |∫ x, ((intensity ξ : ℝ) * f (occurrences x + 1) - occurrences x * f (occurrences x)) ∂ξ| ≤
          (1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ * c) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ) * c := by
  set r := intensity ξ
  rcases eq_zero_or_pos r with h0 | hr
  · have hmap : ξ.map occurrences = poissonMeasure r := by
      rw [map_occurrences_eq_dirac_zero h0, h0, poissonMeasure_zero]
    simp [hmap, h0]
  have hev : ∀ A : Set ℕ, (ξ.map occurrences).real A ≤
      (poissonMeasure r).real A + (1 - Real.exp (-(r : ℝ))) / r * c := fun A ↦ by
    have h := h _ (abs_poissonSteinSolution_sub_le r A)
    have hstein : ∀ x : ι → Bool, (r : ℝ) * poissonSteinSolution r A (occurrences x + 1) -
        occurrences x * poissonSteinSolution r A (occurrences x) =
          (occurrences ⁻¹' A).indicator 1 x - (poissonMeasure r).real A := fun x ↦ by
      rw [poissonSteinSolution_stein hr]
      by_cases hx : occurrences x ∈ A <;> simp [hx]
    rw [integral_congr_ae (.of_forall hstein), integral_sub .of_finite (integrable_const _),
      integral_indicator_one (Set.toFinite _).measurableSet, integral_const, probReal_univ,
      one_smul, ← map_measureReal_apply (measurable_of_finite _) .of_discrete] at h
    linarith [(abs_sub_le_iff.1 h).1]
  rw [mul_assoc]
  exact (tvDist_le_two_mul_iff (by simp)).2 fun A _ ↦ hev A

end TauCeti.Probability
