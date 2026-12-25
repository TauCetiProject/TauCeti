/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.ConvolutionPower
public import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Moments.ConvolutionPower
import TauCeti.Probability.StrongLaw

/-!
# The rate of escape of a random walk in a Banach space

Let `μ` be a probability measure with finite first moment on a separable real Banach space `E`,
the step law of the random walk `Sₙ = X₁ + ⋯ + Xₙ` with independent steps of law `μ`, so that `Sₙ`
has law the convolution power `μ^{*n}`. The expected norm grows linearly, and its rate is the norm
of the mean: `E ‖Sₙ‖ / n → ‖∫ x dμ‖`. This is the `L¹` law of large numbers `Sₙ / n → ∫ x dμ`,
read on the convolution powers.

The norm is subadditive, so this limit is the speed of the walk for the length `‖·‖`. More
generally, the walk on an additive monoid `α` with step law `μ` and a measurable additive map
`φ : α →+ E` gives the length `x ↦ ‖φ x‖`; the speed for this length is `‖∫ φ dμ‖`.

The example of the integers: for the nearest-neighbour walk on `ℤ` that steps `+1` with probability
`p` and `-1` with probability `1 - p`, the expected distance from the origin grows at rate
`|2p - 1|`, which is positive exactly when the walk is biased.

## Main results

* `MeasureTheory.Measure.tendsto_integral_norm_convolutionPower_div`: `E ‖Sₙ‖ / n → ‖∫ x dμ‖`.
* `MeasureTheory.Measure.tendsto_integral_norm_addMonoidHom_convolutionPower_div`: the same for the
  length `‖φ ·‖` defined by a measurable additive map `φ : α →+ E`.
* `MeasureTheory.Measure.tendsto_integral_abs_convolutionPower_int_div`: for the walk on `ℤ` with
  steps `±1` of probabilities `p` and `1 - p`, `E |Sₙ| / n → |2p - 1|`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  p. 475 (the speed of a random walk, before Theorem 14.9).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace MeasureTheory.Measure

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **The rate of escape of a random walk in a Banach space.** For a probability measure `μ` with
finite first moment on a separable real Banach space, the expected norm of the `n`-th convolution
power, divided by `n`, tends to the norm of the mean of `μ`. -/
theorem tendsto_integral_norm_convolutionPower_div (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Tendsto (fun n : ℕ ↦ (∫ x, ‖x‖ ∂μ.convolutionPower n) / n) atTop (𝓝 ‖∫ x, x ∂μ‖) := by
  set P := infinitePi fun _ : ℕ ↦ μ
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have h := TauCeti.tendsto_eLpNorm_inv_smul_sum_range (μ := P) (fun i x ↦ x i) one_ne_zero
    ENNReal.one_ne_top (by simpa using (hiid.hasLaw 0).memLp (memLp_one_iff_integrable.2 hμ))
    (fun _ _ hij ↦ hiid.indepFun hij) (fun i ↦ hiid.identDistrib i 0)
  -- The sample mean `n⁻¹ • Sₙ` has `L¹` norm `(∫ ‖x‖ dμ^{*n}) / n`.
  have hnorm (n : ℕ) : eLpNorm (fun x : ℕ → E ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i) 1 P =
      ENNReal.ofReal ((∫ x, ‖x‖ ∂μ.convolutionPower n) / n) := by
    have hlaw := hasLaw_finset_sum_infinitePi_convolutionPower μ (Finset.range n)
    rw [Finset.card_range] at hlaw
    have hint : Integrable (fun x : E ↦ (n : ℝ)⁻¹ • x) (μ.convolutionPower n) :=
      (integrable_id_convolutionPower hμ n).smul ((n : ℝ)⁻¹)
    rw [eLpNorm_one_eq_lintegral_eNorm,
      hlaw.lintegral_comp (f := fun x : E ↦ ‖(n : ℝ)⁻¹ • x‖ₑ) hint.1.eNorm,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    · simp_rw [norm_smul, integral_const_mul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
    · exact ((Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i).const_smul
        _).aestronglyMeasurable
  have hmean : P[fun x ↦ x 0] = ∫ x, x ∂μ :=
    (hiid.hasLaw 0).integral_comp (f := id) aestronglyMeasurable_id
  simp_rw [hnorm, hmean, ← ofReal_norm] at h
  have hnonneg (n : ℕ) : 0 ≤ (∫ x, ‖x‖ ∂μ.convolutionPower n) / n :=
    div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) n.cast_nonneg
  rw [← ENNReal.toReal_ofReal (norm_nonneg _)]
  refine ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h).congr fun n ↦ ?_
  simp [ENNReal.toReal_ofReal (hnonneg n)]

/-- **The rate of escape for the length defined by an additive map.** For a probability measure
`μ` on an additive monoid and a measurable additive map `φ` into a separable real Banach space
with `φ` integrable, the expected value of `‖φ x‖` under the `n`-th convolution power, divided by
`n`, tends to the norm of the mean of `φ`. -/
theorem tendsto_integral_norm_addMonoidHom_convolutionPower_div {α : Type*} [MeasurableSpace α]
    [AddMonoid α] [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ] (φ : α →+ E)
    (hφ : Measurable φ) (hint : Integrable φ μ) :
    Tendsto (fun n : ℕ ↦ (∫ x, ‖φ x‖ ∂μ.convolutionPower n) / n) atTop
      (𝓝 ‖∫ x, φ x ∂μ‖) := by
  have h := tendsto_integral_norm_convolutionPower_div (μ.map φ)
    ((integrable_map_measure aestronglyMeasurable_id hφ.aemeasurable).2 hint)
  have hmean : ∫ x, x ∂μ.map φ = ∫ x, φ x ∂μ :=
    integral_map hφ.aemeasurable aestronglyMeasurable_id
  rw [hmean] at h
  refine h.congr fun n ↦ ?_
  rw [← map_convolutionPower μ φ hφ n,
    integral_map hφ.aemeasurable (measurable_norm.aestronglyMeasurable)]

end NormedSpace

/-- **The rate of escape of the biased walk on `ℤ`.** For the walk on `ℤ` that steps `+1` with
probability `p` and `-1` with probability `1 - p`, the expected distance from the origin after `n`
steps, divided by `n`, tends to `|2p - 1|`. -/
theorem tendsto_integral_abs_convolutionPower_int_div {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    Tendsto (fun n : ℕ ↦ (∫ k : ℤ, |(k : ℝ)| ∂(ENNReal.ofReal p • dirac (1 : ℤ) +
      ENNReal.ofReal (1 - p) • dirac (-1 : ℤ)).convolutionPower n) / n) atTop
      (𝓝 |2 * p - 1|) := by
  set μ : Measure ℤ := ENNReal.ofReal p • dirac 1 + ENNReal.ofReal (1 - p) • dirac (-1)
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply, dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.2 hp₁), add_sub_cancel, ENNReal.ofReal_one]
  have hp : Integrable (fun k : ℤ ↦ (k : ℝ)) (ENNReal.ofReal p • dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hq : Integrable (fun k : ℤ ↦ (k : ℝ)) (ENNReal.ofReal (1 - p) • dirac (-1)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h := tendsto_integral_norm_addMonoidHom_convolutionPower_div μ (Int.castAddHom ℝ)
    (measurable_of_countable _) (hp.add_measure hq)
  have hmean : ∫ k, Int.castAddHom ℝ k ∂μ = 2 * p - 1 := by
    simp only [Int.coe_castAddHom]
    rw [integral_add_measure hp hq,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.2 hp₁)]
    simp only [Int.cast_one, Int.cast_neg, smul_eq_mul]
    ring
  rw [hmean] at h
  simpa only [Int.coe_castAddHom, Real.norm_eq_abs] using h

end MeasureTheory.Measure
