/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Moments.Sample.Mean
public import TauCeti.Probability.StrongLaw

/-!
# The sample variance: unbiasedness and strong consistency

The algebraic definition and identities of `TauCeti.sampleVariance` are in
`TauCeti.Analysis.Convex.FiniteMean`.

For `r ≥ 2` real random variables that are square-integrable, pairwise independent, and have a
common mean and a common variance `v`, the sample variance has expectation `v`. For a pairwise
independent, identically distributed, integrable sequence, the sample mean of the first `R` terms
converges almost surely to the mean: this is `TauCeti.tendsto_finiteMean_ae` in
`TauCeti.Probability.StrongLaw` (Etemadi's strong law of large numbers, Mathlib's
`ProbabilityTheory.strong_law_ae`). We use this result here to prove that, if the sequence is
square-integrable, the sample variance of the first `R` terms converges almost surely to the
variance. No assumption on the measure is
needed: pairwise independence of a variable that is not almost everywhere zero forces a
probability measure, and otherwise both sides vanish.

## Main statements

* `TauCeti.tendsto_sampleVariance_of_tendsto`: the sample variances along a sequence converge
  once the sample means of the terms and of their squares converge.
* `TauCeti.integral_sampleVariance`: unbiasedness of the sample variance.
* `TauCeti.tendsto_sampleVariance_ae`: strong consistency of the sample variance.

## References

* S. Asmussen and P. W. Glynn, *Stochastic Simulation: Algorithms and Analysis*, Springer, 2007,
  §III.1, (1.3), p. 69, and Exercise 1.1, p. 71.
* R. E. Caflisch, Monte Carlo and quasi-Monte Carlo methods, *Acta Numerica* 7 (1998), (2.5),
  p. 4.

The consistency proof is adapted from `NASC/MonteCarlo/Sampling.lean` (`sampleVariance`,
`ae_tendsto_sampleVariance`) of the project https://github.com/bjbraams/lean-NASC.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TauCeti

section Limits

/-- The factor `n / (n - 1)` relating the sample variance to the mean squared deviation tends
to `1`. -/
theorem tendsto_natCast_div_sub_one_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  simpa only [← sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)

/-- **Sample variances along a sequence.** If the sample means of `z` and of `z ^ 2` over the
first `n` terms converge to `a` and `b`, the sample variances of the first `n` terms converge
to `b - a ^ 2`. -/
theorem tendsto_sampleVariance_of_tendsto {z : ℕ → ℝ} {a b : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ z j)) atTop (𝓝 a))
    (h2 : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ z j ^ 2)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ sampleVariance (fun j : Fin n ↦ z j)) atTop (𝓝 (b - a ^ 2)) := by
  simpa only [sampleVariance_eq_mul_finiteMean_sub, Fintype.card_fin, one_mul] using
    tendsto_natCast_div_sub_one_atTop.mul (h2.sub (h1.pow 2))

end Limits

section Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Unbiasedness of the sample variance.** For `r ≥ 2` real random variables that are
square-integrable, pairwise independent, and have a common mean `c` and a common variance `v`,
the sample variance has expectation `v`. -/
theorem integral_sampleVariance [Fintype ι] (hι : 2 ≤ Fintype.card ι) {Z : ι → Ω → ℝ}
    (hZ : ∀ i, MemLp (Z i) 2 μ) (hind : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j) {c v : ℝ}
    (hmean : ∀ i, μ[Z i] = c) (hvar : ∀ i, Var[Z i; μ] = v) :
    ∫ ω, sampleVariance (Z · ω) ∂μ = v := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hι
  obtain ⟨a⟩ : Nonempty ι := inferInstance
  by_cases h0 : ∀ i, ∀ᵐ ω ∂μ, Z i ω = 0
  · -- Every sample vanishes almost everywhere, and so do both sides.
    rw [← hvar a, variance_congr (h0 a)]
    refine (integral_eq_zero_of_ae ?_).trans (variance_zero μ).symm
    filter_upwards [ae_all_iff.2 h0] with ω hω
    simp [hω]
  -- Otherwise pairwise independence forces a probability measure.
  obtain ⟨i, hi⟩ := not_forall.1 h0
  obtain ⟨j, hji⟩ := exists_ne i
  have : IsProbabilityMeasure μ := (hZ i).isProbabilityMeasure_of_indepFun (Z i) (Z j)
    two_ne_zero ENNReal.ofNat_ne_top hi (hind hji.symm)
  have hsq (i : ι) : ∫ ω, (Z i ω - c) ^ 2 ∂μ = v := by
    rw [← hvar i, variance_eq_integral (hZ i).aemeasurable, hmean i]
  have hsum := integral_sum_sub_finiteMean_sq hZ hmean hind
  simp only [hsq, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hR : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  have hR' : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [sampleVariance_def]
  rw [integral_const_mul, hsum]
  field_simp

/-- **Strong consistency of the sample variance.** For a pairwise independent, identically
distributed, square-integrable sequence of real random variables, the sample variance of the
first `R` terms converges almost surely to the variance. -/
theorem tendsto_sampleVariance_ae (Z : ℕ → Ω → ℝ) (hZ : MemLp (Z 0) 2 μ)
    (hind : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun R : ℕ ↦ sampleVariance (fun r : Fin R ↦ Z r ω)) atTop
      (𝓝 Var[Z 0; μ]) := by
  by_cases h0 : ∀ᵐ ω ∂μ, Z 0 ω = 0
  · -- Every term vanishes almost everywhere, and so do both sides.
    have hall : ∀ᵐ ω ∂μ, ∀ i, Z i ω = 0 := ae_all_iff.2 fun i ↦
      (hident i).symm.ae_snd (p := fun x ↦ x = 0) (measurableSet_singleton 0) h0
    -- The zero function `0 : Ω → ℝ` of `variance_zero` is `fun _ ↦ 0` by definition.
    have hvar0 : Var[fun _ ↦ (0 : ℝ); μ] = 0 := variance_zero μ
    rw [variance_congr h0, hvar0]
    filter_upwards [hall] with ω hω
    simp [hω]
  -- Otherwise pairwise independence forces a probability measure.
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_of_indepFun (Z 0) (Z 1)
    two_ne_zero ENNReal.ofNat_ne_top h0 (hind zero_ne_one)
  have hmeas : Measurable fun x : ℝ ↦ x ^ 2 := measurable_id.pow_const 2
  have h1 := tendsto_finiteMean_ae Z (hZ.integrable one_le_two) hind hident
  have h2 := tendsto_finiteMean_ae (fun i ω ↦ Z i ω ^ 2) hZ.integrable_sq
    (fun i j hij ↦ (hind hij).comp hmeas hmeas) fun i ↦ (hident i).comp hmeas
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [variance_eq_sub hZ]
  simpa only [Pi.pow_apply] using tendsto_sampleVariance_of_tendsto (z := (Z · ω)) hω1 hω2

end Probability

end TauCeti
