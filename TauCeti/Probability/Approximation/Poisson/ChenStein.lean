/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Distributions.Poisson.Stein.TotalVariation
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# The Chen-Stein method for counts of indicators

A family of indicators indexed by a finite type `ι` is described by its joint law, a measure `ξ`
on `ι → Bool`. This file defines the number of indicators that are `true` and the intensity of
`ξ`, the sum of the probabilities of the indicators, and reduces the total variation distance
between the law of the count and the Poisson law with the same mean to a bound on the Stein
expectation `E[λ f(W + 1) - W f(W)]` for Lipschitz functions `f`. The theorem on increasing
couplings uses the absolute bound, and the theorem on monotone couplings uses a one-sided bound.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`. At intensity `0` the factor `(1 - exp (-λ)) / λ` is Lean's `0`, and the bounds hold as
written there.

## Main definitions

* `TauCeti.Probability.occurrences x`: the number of `i` with `x i = true`.
* `TauCeti.Probability.intensity ξ`: the sum over `i` of the probability that `x i = true`.

## Main statements

* `TauCeti.Probability.integral_toNat_smul_eq_measureReal_smul_integral_cond`:
  weighting by one indicator gives its probability times the conditional mean of `g`.
* `TauCeti.Probability.integral_occurrences`: the mean of `occurrences` under `ξ` is the
  intensity of `ξ`.
* `TauCeti.Probability.integral_occurrences_mul_sub_one`: the second factorial moment of
  `occurrences` is the sum of the pair probabilities over ordered pairs of distinct indices.
* `TauCeti.Probability.intensity_sub_variance_occurrences`: the intensity minus the variance of
  `occurrences`, in terms of the pair probabilities.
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
* `TauCeti.Probability.integral_occurrences_smul_eq_sum_integral_cond` expresses weighting by
  the count as a sum of integrals conditional on individual successes.
* `TauCeti.Probability.tvDist_le_of_integral_stein_le` turns one-sided bounds for the Stein
  solutions of all events into a total variation bound, including at zero intensity.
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

/-- The number of ordered pairs of occurrences: `W (W - 1)` is the sum over the ordered pairs of
distinct indices of the products of their indicators. -/
theorem occurrences_mul_occurrences_sub_one (x : ι → Bool) :
    (occurrences x : ℝ) * (occurrences x - 1) =
      ∑ q ∈ Finset.univ.offDiag, ((x q.1).toNat : ℝ) * (x q.2).toNat := by
  classical
  have hsq : ∀ i, ((x i).toNat : ℝ) * (x i).toNat = (x i).toNat := fun i ↦ by
    cases x i <;> simp
  have h := Finset.sum_mul_sum Finset.univ Finset.univ (fun i ↦ ((x i).toNat : ℝ))
    fun j ↦ ((x j).toNat : ℝ)
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag] at h
  simp only [hsq] at h
  rw [occurrences_eq_sum_toNat, Nat.cast_sum]
  linarith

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
theorem integral_toNat_smul_eq_measureReal_smul_integral_cond {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : Measure (ι → Bool)) [IsFiniteMeasure ξ] (i : ι) (g : (ι → Bool) → E) :
    ∫ x, ((x i).toNat : ℝ) • g x ∂ξ =
      ξ.real {x | x i = true} • ∫ x, g x ∂ξ[|{x | x i = true}] := by
  have hs : MeasurableSet {x : ι → Bool | x i = true} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  rw [measureReal_def, ← ENNReal.coe_toNNReal_eq_toReal, ← NNReal.smul_def,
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

/-- Weighting a finite measure by the number of occurrences amounts to summing over the
conditional laws given each success, weighted by the mass of that success. -/
theorem integral_occurrences_smul_eq_sum_integral_cond {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : Measure (ι → Bool)) [IsFiniteMeasure ξ] (g : (ι → Bool) → E) :
    ∫ x, (occurrences x : ℝ) • g x ∂ξ =
      ∑ i, ξ.real {x | x i = true} • ∫ x, g x ∂ξ[|{x | x i = true}] := by
  simp_rw [occurrences_eq_sum_toNat, Nat.cast_sum, Finset.sum_smul]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  exact Finset.sum_congr rfl fun i _ ↦ integral_toNat_smul_eq_measureReal_smul_integral_cond ξ i g

/-- The second factorial moment of the number `W` of occurrences: `E[W (W - 1)]` is the sum over the
ordered pairs of distinct indices of the probability that both indicators are `true`. -/
theorem integral_occurrences_mul_sub_one (ξ : Measure (ι → Bool)) [IsFiniteMeasure ξ] :
    ∫ x, (occurrences x : ℝ) * (occurrences x - 1) ∂ξ =
      ∑ q ∈ Finset.univ.offDiag, ξ.real {x | x q.1 = true ∧ x q.2 = true} := by
  simp_rw [occurrences_mul_occurrences_sub_one]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  exact Finset.sum_congr rfl fun q _ ↦ integral_toNat_mul_toNat_apply ξ q.1 q.2

/-- The mean minus the variance of the number `W` of occurrences is `λ² - E[W (W - 1)]`, with
`E[W (W - 1)]` written as a sum of pair probabilities. -/
theorem intensity_sub_variance_occurrences (ξ : Measure (ι → Bool))
    [IsProbabilityMeasure ξ] :
    (intensity ξ : ℝ) - variance (fun x ↦ (occurrences x : ℝ)) ξ =
      (intensity ξ : ℝ) ^ 2 -
        ∑ q ∈ Finset.univ.offDiag, ξ.real {x | x q.1 = true ∧ x q.2 = true} := by
  rw [← integral_occurrences_mul_sub_one, variance_eq_sub .of_discrete, integral_occurrences]
  simp only [Pi.pow_apply, mul_sub, mul_one, ← sq]
  rw [integral_sub .of_finite .of_finite, integral_occurrences]
  ring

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
  have h := integral_toNat_smul_eq_measureReal_smul_integral_cond ξ i fun x ↦ f (occurrences x)
  simp only [smul_eq_mul] at h
  rw [integral_sub .of_finite .of_finite, integral_const_mul, h, ← mul_sub, abs_mul,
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
  have h := integral_toNat_smul_eq_measureReal_smul_integral_cond ξ i
    fun x ↦ (occurrences x : ℝ)
  simp only [smul_eq_mul] at h
  rw [integral_sub .of_finite .of_finite, integral_add .of_finite .of_finite,
    hγ.integral_comp_fst (f := fun x ↦ (occurrences x : ℝ)) .of_discrete,
    hγ.integral_comp_snd (f := fun x ↦ (occurrences x : ℝ)) .of_discrete, integral_occurrences, h]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- A one-sided bound `c` on the mean of the Poisson Stein operator, for the Stein solutions of all
events, gives the total variation bound `2 c` for the count. At intensity `0` the Stein solutions
vanish, so the hypothesis reads `0 ≤ c`, and the count and the Poisson law are both `0` almost
surely. -/
theorem tvDist_le_of_integral_stein_le (ξ : Measure (ι → Bool)) [IsProbabilityMeasure ξ]
    {c : ℝ} (hstein : ∀ A : Set ℕ,
      ∫ x, ((intensity ξ : ℝ) * poissonSteinSolution (intensity ξ) A (occurrences x + 1) -
        occurrences x * poissonSteinSolution (intensity ξ) A (occurrences x)) ∂ξ ≤ c) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤ 2 * c := by
  rcases eq_zero_or_pos (intensity ξ) with h0 | hr
  · have hc : 0 ≤ c := by simpa [h0] using hstein ∅
    simpa [map_occurrences_eq_dirac_zero h0, h0, poissonMeasure_zero] using hc
  refine tvDist_poissonMeasure_le_of_integral_stein_le _ hr fun A ↦ ?_
  rw [integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  exact hstein A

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
  rw [mul_assoc]
  refine tvDist_le_of_integral_stein_le ξ fun A ↦ ?_
  exact (le_abs_self _).trans (h _ (abs_poissonSteinSolution_sub_le (intensity ξ) A))

end TauCeti.Probability
