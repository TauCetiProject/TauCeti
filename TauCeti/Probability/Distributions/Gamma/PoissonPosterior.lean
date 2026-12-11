/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# The Gamma–Poisson conjugate update

With the prior `Gamma(α, β)` (shape `α`, rate `β`) on a Poisson rate `r` and `n` independent
Poisson counts `k` of rate `r`, the posterior is `Gamma(α + S, β + n)`, with `S = ∑ i, k i`. On
`[0, ∞)` the gamma density times the mass `e^{-n r} r ^ S / ∏ i, (k i)!` of `k` is the constant
`c = β ^ α Γ(α + S) / (Γ(α) (β + n) ^ (α + S) ∏ i, (k i)!)` times the gamma density with the
updated parameters, so the gamma law reweighted by the mass of `k` is `c • Gamma(α + S, β + n)`.
Its total mass `c > 0` is the marginal mass of `k`, and Bayes' formula at the atom `k` identifies
Mathlib's posterior kernel at every `k`.

## Main results

* `TauCeti.Probability.withDensity_pi_poissonMeasure_gammaMeasure`: reweighting `Gamma(α, β)` by
  the mass of `k` under `n` independent Poisson laws of rate `r` gives `c • Gamma(α + S, β + n)`.
* `TauCeti.Probability.posterior_poisson_gammaMeasure`: the posterior of `n` independent Poisson
  counts under the prior `Gamma(α, β)` at `k` is `Gamma(α + S, β + n)`.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin,
  *Bayesian Data Analysis*, 3rd ed., CRC Press, 2013, §2.6, p. 44.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-- **Gamma law reweighted by Poisson masses.** For positive shape `α` and rate `β`, the gamma law
`Gamma(α, β)` with density the mass of `k : ι → ℕ` under independent Poisson laws of rate `r` is
`c • Gamma(α + S, β + n)`, where `S = ∑ i, k i`, `n` is the number of counts and
`c = β ^ α Γ(α + S) / (Γ(α) (β + n) ^ (α + S) ∏ i, (k i)!)`. -/
theorem withDensity_pi_poissonMeasure_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    (gammaMeasure α β).withDensity
        (fun r ↦ Measure.pi (fun _ : ι ↦ poissonMeasure r.toNNReal) {k}) =
      ENNReal.ofReal (β ^ α * Real.Gamma (α + ∑ i, (k i : ℝ)) /
          (Real.Gamma α * (β + Fintype.card ι) ^ (α + ∑ i, (k i : ℝ)) *
            ∏ i, ((k i).factorial : ℝ))) •
        gammaMeasure (α + ∑ i, (k i : ℝ)) (β + Fintype.card ι) := by
  have hαS : 0 < α + ∑ i, (k i : ℝ) := by positivity
  have hβm : 0 < β + Fintype.card ι := by positivity
  have hg : Measurable fun r : ℝ ↦ Measure.pi (fun _ : ι ↦ poissonMeasure r.toNNReal) {k} :=
    (Measure.measurable_coe (measurableSet_singleton k)).comp
      (measurable_pi_poissonMeasure.comp (Measurable.of_eval fun _ ↦ by fun_prop))
  rw [gammaMeasure_eq_withDensity_ofReal α β, gammaMeasure_eq_withDensity_ofReal,
    ← withDensity_mul _ (by fun_prop) hg, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_or_ge x 0 with hx | hx
  · simp [gammaPDFReal, not_le.2 hx]
  rw [Measure.pi_singleton]
  simp only [poissonMeasure_singleton, Real.coe_toNNReal x hx]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity,
    ← ENNReal.ofReal_mul (gammaPDFReal_nonneg hα hβ x),
    ← ENNReal.ofReal_mul (by have := Real.Gamma_pos_of_pos hαS; positivity)]
  congr 1
  rw [gammaPDFReal_of_nonneg hx, gammaPDFReal_of_nonneg hx]
  -- The pointwise algebra with unit Poisson weights.
  have h := Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial β α (fun _ : ι ↦ 1) k x
  simp only [one_mul, one_pow, Finset.prod_const_one, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  rw [h]
  have := (Real.Gamma_pos_of_pos hα).ne'
  have := (Real.Gamma_pos_of_pos hαS).ne'
  have := (Real.rpow_pos_of_pos hβm (α + ∑ i, (k i : ℝ))).ne'
  have : (∏ i, ((k i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

/-- **Bayes' formula at an atom of the counts.** At counts `x` with nonzero marginal mass, the
posterior is the prior reweighted by the likelihood `κ ω {x}` and normalised by the marginal
mass of `x`. -/
private theorem posterior_eq_inv_smul_withDensity {n : ℕ} {κ : Kernel ℝ (Fin n → ℕ)}
    [IsFiniteKernel κ] {μ : Measure ℝ} [IsFiniteMeasure μ] {x : Fin n → ℕ}
    (hx : (κ ∘ₘ μ) {x} ≠ 0) :
    (κ†μ) x = ((κ ∘ₘ μ) {x})⁻¹ • μ.withDensity fun ω ↦ κ ω {x} := by
  ext s hs
  rw [smul_apply, withDensity_apply _ hs, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  apply (ENNReal.eq_div_iff hx (measure_ne_top _ _)).2
  have h := congrArg (fun ν : Measure ((Fin n → ℕ) × ℝ) ↦ ν ({x} ×ˢ s))
    (compProd_posterior_eq_map_swap (κ := κ) (μ := μ))
  simpa only [Measure.map_apply measurable_swap ((measurableSet_singleton x).prod hs),
    Set.preimage_swap_prod, Measure.compProd_apply_prod (measurableSet_singleton x) hs,
    Measure.compProd_apply_prod hs (measurableSet_singleton x), lintegral_singleton,
    mul_comm] using h

/-- **Gamma–Poisson conjugacy.** With the prior `Gamma(α, β)`, `α, β > 0`, on the Poisson rate and
`n` independent Poisson counts of rate `r` (the rate clamped to `[0, ∞)`), the posterior after the
counts `k` is `Gamma(α + ∑ i, k i, β + n)`, for every `k`. -/
theorem posterior_poisson_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ)
    (π : Measure ℝ) [IsFiniteMeasure π] (hπ : π = gammaMeasure α β)
    (κ : Kernel ℝ (Fin n → ℕ)) [IsFiniteKernel κ]
    (hκ : ∀ r, κ r = Measure.pi fun _ ↦ poissonMeasure r.toNNReal) :
    ∀ k : Fin n → ℕ, (κ†π) k = gammaMeasure (α + ∑ i, (k i : ℝ)) (β + n) := by
  intro k
  subst hπ
  have hαS : 0 < α + ∑ i, (k i : ℝ) := by positivity
  have hβn : 0 < β + n := by positivity
  set c := β ^ α * Real.Gamma (α + ∑ i, (k i : ℝ)) /
    (Real.Gamma α * (β + n) ^ (α + ∑ i, (k i : ℝ)) * ∏ i, ((k i).factorial : ℝ))
  have hc0 : ENNReal.ofReal c ≠ 0 := by
    have := Real.Gamma_pos_of_pos hα
    have := Real.Gamma_pos_of_pos hαS
    have := Real.rpow_pos_of_pos hβn (α + ∑ i, (k i : ℝ))
    have : 0 < ∏ i, ((k i).factorial : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.2 (Nat.factorial_pos _)
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hdens : (gammaMeasure α β).withDensity (fun r ↦ κ r {k}) =
      ENNReal.ofReal c • gammaMeasure (α + ∑ i, (k i : ℝ)) (β + n) := by
    rw [funext fun r ↦ congrArg (· {k}) (hκ r),
      withDensity_pi_poissonMeasure_gammaMeasure hα hβ k, Fintype.card_fin]
  have hmarg : (κ ∘ₘ gammaMeasure α β) {k} = ENNReal.ofReal c := by
    have := isProbabilityMeasure_gammaMeasure hαS hβn
    rw [Measure.bind_apply (measurableSet_singleton k) κ.measurable.aemeasurable,
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hdens, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
  rw [posterior_eq_inv_smul_withDensity (hmarg ▸ hc0), hdens, hmarg, smul_smul,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]

end TauCeti.Probability
