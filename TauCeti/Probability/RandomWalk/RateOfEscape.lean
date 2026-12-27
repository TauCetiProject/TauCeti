/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.ConvolutionPower
public import TauCeti.Probability.RandomWalk.Group.Speed
public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Group.Convolution.Integrable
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
`φ : α →+ E` gives the length `x ↦ ‖φ x‖`; the speed for this length is `‖∫ φ dμ‖`. On a
multiplicative monoid, where the speed is `MeasureTheory.Measure.walkSpeed`, the same holds for a
map with `φ (x * y) = φ x + φ y`, and the speed for any larger length is at least `‖∫ φ dμ‖`.

The example of the integers: for the nearest-neighbour walk on `ℤ` that steps `+1` with probability
`p` and `-1` with probability `1 - p`, the expected distance from the origin grows at rate
`|2p - 1|`, which is positive exactly when the walk is biased.

## Main results

* `MeasureTheory.Measure.tendsto_integral_norm_convolutionPower_div`: `E ‖Sₙ‖ / n → ‖∫ x dμ‖`.
* `MeasureTheory.Measure.tendsto_integral_norm_addMonoidHom_convolutionPower_div`: the same for the
  length `‖φ ·‖` defined by a measurable additive map `φ : α →+ E`.
* `MeasureTheory.Measure.walkSpeed_norm_eq_norm_integral`: on a multiplicative monoid, the speed for
  the length `‖φ ·‖` defined by a measurable additive map `φ` is `‖∫ φ dμ‖`.
* `MeasureTheory.Measure.norm_integral_le_walkSpeed`: the speed for a length `ℓ ≥ ‖φ ·‖` is at least
  `‖∫ φ dμ‖`, so a walk that drifts along an additive map has positive speed.
* `MeasureTheory.Measure.tendsto_integral_abs_convolutionPower_bernoulliMeasure_div`: for the walk
  on `ℤ` with step law `Ber(1, -1, p)`, `E |Sₙ| / n → |2p - 1|`.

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

section Monoid

variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M] {μ : Measure M}
  [IsProbabilityMeasure μ] {φ : M → E}

/-- **The speed for the length defined by an additive map.** Let `μ` be a probability measure on a
monoid and `φ` a measurable map into a separable real Banach space with `φ (x * y) = φ x + φ y`.
The speed of the random walk with step law `μ` for the length `‖φ ·‖` is the norm of the mean of
`φ`. If `φ` is not `μ`-integrable, both sides are `0`. -/
theorem walkSpeed_norm_eq_norm_integral (hφm : Measurable φ)
    (hφ : ∀ x y, φ (x * y) = φ x + φ y) :
    μ.walkSpeed (fun x ↦ ‖φ x‖) = ‖∫ x, φ x ∂μ‖ := by
  by_cases hint : Integrable φ μ
  swap
  · -- The expected length of one step is then `0` by convention, and it bounds the speed.
    have hle := walkSpeed_le_integral (μ := μ) fun x ↦ norm_nonneg (φ x)
    rw [integral_undef fun h ↦ hint ((integrable_norm_iff hφm.aestronglyMeasurable).1 h)] at hle
    rw [integral_undef hint, norm_zero]
    exact hle.antisymm (walkSpeed_nonneg fun _ ↦ norm_nonneg _)
  -- Read in `Additive M`, the walk is a sum of independent steps and `φ` is a homomorphism.
  have : MeasurableAdd₂ (Additive M) := ⟨measurable_mul (M := M)⟩
  have hofMul := measurable_ofMul (α := M)
  have : IsProbabilityMeasure (μ.map Additive.ofMul) :=
    (isProbabilityMeasure_map_iff hofMul.aemeasurable).2 ‹_›
  let f : Additive M →+ E := .mk' (fun a ↦ φ a.toMul) fun a b ↦ by rw [toMul_add, hφ]
  have hfφ (x : M) : f (Additive.ofMul x) = φ x := by simp [f]
  have hf : Measurable f := hφm.comp measurable_toMul
  have h := tendsto_integral_norm_addMonoidHom_convolutionPower_div (μ.map Additive.ofMul) f hf
    ((integrable_map_measure hf.aestronglyMeasurable hofMul.aemeasurable).2 <| by
      simpa only [Function.comp_def, hfφ] using hint)
  simp_rw [← map_ofMul_mconvolutionPower,
    integral_map hofMul.aemeasurable hf.norm.aestronglyMeasurable,
    integral_map hofMul.aemeasurable hf.aestronglyMeasurable, hfφ] at h
  exact tendsto_nhds_unique (tendsto_integral_div_walkSpeed hφm.norm (fun _ ↦ norm_nonneg _)
    (fun x y ↦ hφ x y ▸ norm_add_le _ _) hint.norm) h

/-- **The drift along an additive map bounds the speed from below.** Let `φ` be a measurable map
into a separable real Banach space with `φ (x * y) = φ x + φ y` and `‖φ ·‖ ≤ ℓ`, for a measurable
subadditive length `ℓ` integrable for the probability measure `μ`. Then the speed for `ℓ` is at
least the norm of the mean of `φ`. -/
theorem norm_integral_le_walkSpeed {ℓ : M → ℝ} (hℓm : Measurable ℓ)
    (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hint : Integrable ℓ μ) (hφm : Measurable φ)
    (hφ : ∀ x y, φ (x * y) = φ x + φ y) (hφℓ : ∀ x, ‖φ x‖ ≤ ℓ x) :
    ‖∫ x, φ x ∂μ‖ ≤ μ.walkSpeed ℓ := by
  have hℓ0 (x : M) : 0 ≤ ℓ x := (norm_nonneg _).trans (hφℓ x)
  rw [← walkSpeed_norm_eq_norm_integral hφm hφ]
  refine (le_walkSpeed_iff hℓ0).2 fun n hn ↦
    (walkSpeed_le_div (fun _ ↦ norm_nonneg _) hn).trans
      (div_le_div_of_nonneg_right ?_ n.cast_nonneg)
  exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (integrable_mconvolutionPower_of_le_add hℓm hℓ0 hℓ hint n) (ae_of_all _ hφℓ)

end Monoid

end NormedSpace

/-- **The rate of escape of the biased walk on `ℤ`.** For the walk on `ℤ` with step law
`Ber(1, -1, p)`, which steps `+1` with probability `p` and `-1` with probability `1 - p`, the
expected distance from the origin after `n` steps, divided by `n`, tends to `|2p - 1|`. -/
theorem tendsto_integral_abs_convolutionPower_bernoulliMeasure_div (p : unitInterval) :
    Tendsto (fun n : ℕ ↦
      (∫ k : ℤ, |(k : ℝ)| ∂(bernoulliMeasure (1 : ℤ) (-1) p).convolutionPower n) / n) atTop
      (𝓝 |2 * (p : ℝ) - 1|) := by
  have h := tendsto_integral_norm_addMonoidHom_convolutionPower_div
    (bernoulliMeasure (1 : ℤ) (-1) p) (Int.castAddHom ℝ) (measurable_of_countable _)
    (integrable_bernoulliMeasure _ _ _ _)
  have hmean : (p : ℝ) • ((1 : ℤ) : ℝ) + (1 - (p : ℝ)) • ((-1 : ℤ) : ℝ) = 2 * p - 1 := by
    simp only [Int.cast_one, Int.cast_neg, smul_eq_mul]
    ring
  simpa only [integral_bernoulliMeasure, Int.coe_castAddHom, hmean, Real.norm_eq_abs] using h

end MeasureTheory.Measure
