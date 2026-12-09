/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.Density

/-!
# The Hellinger affinity of two Poisson laws on a window

For intensity functions `ρ₀, ρ₁ : S → ℝ≥0` against a reference measure `μ`, the Poisson laws on
a window `W` with intensities `ρ₀ · μ` and `ρ₁ · μ` have the Hellinger affinity
`exp (-½ ∫_W (√ρ₁ - √ρ₀)² dμ)`, provided `μ(W) < ∞`, `μ` has no atoms in `W`, and `ρ₀` has finite
integral over `W`. The affinity is therefore `1` exactly when `ρ₀ = ρ₁` almost everywhere on `W`,
and it decays with the `L²(μ|W)` distance of the square roots of the intensities. It is the
quantity behind the large-deviation bounds for Poisson likelihoods, and on pieces of finite mass
it drives the equivalence-or-singularity dichotomy for Poisson laws of infinite mass.

The identity behind the computation is pointwise: with `g = √(ρ₀ ρ₁)`, the geometric mean
`√(f₀ f₁)` of the Poisson densities `fᵢ = poissonConfigDensity μ W ρᵢ` is the constant
`exp (-½ ∫_W (√ρ₁ - √ρ₀)² dμ)` times the Poisson density of `g`, because
`(√ρ₁ - √ρ₀)² + 2 g = ρ₀ + ρ₁`. The Poisson density of `g` integrates to the total mass of the
Poisson law with intensity `g · μ`, which is `1`.

## Main statements

* `TauCeti.lintegral_sqrt_poissonConfigDensity_mul`: `∫ √(f₀ f₁) dπ = exp (-½ ∫_W (√ρ₁ - √ρ₀)² dμ)`
  for the Poisson reference law `π = poissonConfigLaw μ W`, in `ℝ≥0∞`. When `ρ₁` has infinite
  integral over `W` both sides vanish.
* `TauCeti.hellingerAffinity_poissonConfigLaw`: the same identity for `TauCeti.hellingerAffinity`
  of the two Poisson laws, as a real number, when both intensities have finite integral over `W`.

## References

* Yu. A. Kutoyants, *Statistical Inference for Spatial Poisson Processes*, Lecture Notes in
  Statistics 134, Springer, 1998, Lemma 1.5, (1.31), p. 29.
* R.-D. Reiss, *A Course on Point Processes*, Springer, 1993, Theorem 3.2.1, p. 86.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

variable {μ : Measure S} {W : Set S} {ρ₀ ρ₁ : S → ℝ≥0}

/-- The geometric mean of two Poisson densities is `exp (-½ ∫_W (√ρ₁ - √ρ₀)² dμ)` times the
Poisson density of the geometric mean `√(ρ₀ ρ₁)` of the intensities. -/
private theorem poissonConfigDensity_mul_eq_sq (hρ₀ : Measurable ρ₀) (hρ₁ : Measurable ρ₁)
    (x : Finset S) :
    poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x =
      ((ENNReal.expNeg ((1 / 2 : ℝ≥0∞) *
          ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ) : ℝ≥0∞) *
        poissonConfigDensity μ W (fun u ↦ NNReal.sqrt (ρ₀ u * ρ₁ u)) x) ^ 2 := by
  set D := ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ
  set c := ∫⁻ u in W, (NNReal.sqrt (ρ₀ u * ρ₁ u) : ℝ≥0∞) ∂μ
  -- Integrating the pointwise identity `(√ρ₁ - √ρ₀)² + 2 √(ρ₀ ρ₁) = ρ₀ + ρ₁` over `W`.
  have hint : D + c * 2 = (∫⁻ u in W, ρ₀ u ∂μ) + ∫⁻ u in W, ρ₁ u ∂μ := by
    rw [← lintegral_add_left (by fun_prop), mul_comm, ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_add_right _ (by fun_prop)]
    refine lintegral_congr fun u ↦ ?_
    have h : (√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2 + 2 * (NNReal.sqrt (ρ₀ u * ρ₁ u) : ℝ) =
        ρ₀ u + ρ₁ u := by
      rw [Real.coe_sqrt, NNReal.coe_mul, Real.sqrt_mul (ρ₀ u).coe_nonneg]
      nlinarith [Real.sq_sqrt (ρ₀ u).coe_nonneg, Real.sq_sqrt (ρ₁ u).coe_nonneg]
    rw [← ENNReal.ofReal_coe_nnreal (p := NNReal.sqrt _), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), h,
      ENNReal.ofReal_add (ρ₀ u).coe_nonneg (ρ₁ u).coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  -- The normalising constants: `e^{-D/2}² e^{-c}² = e^{-∫ρ₀} e^{-∫ρ₁}`.
  have hexp : ENNReal.expNeg ((1 / 2 : ℝ≥0∞) * D) ^ 2 * ENNReal.expNeg c ^ 2 =
      ENNReal.expNeg (∫⁻ u in W, ρ₀ u ∂μ) * ENNReal.expNeg (∫⁻ u in W, ρ₁ u ∂μ) := by
    have hD : (1 / 2 : ℝ≥0∞) * D * (2 : ℕ) = D := by
      rw [Nat.cast_ofNat, mul_comm, ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [← ENNReal.expNeg_mul_natCast, ← ENNReal.expNeg_mul_natCast, hD, Nat.cast_ofNat,
      ← ENNReal.expNeg_add, hint, ENNReal.expNeg_add]
  -- The products over the points: `(∏ √(ρ₀ ρ₁))² = ∏ ρ₀ ∏ ρ₁`.
  have hprod : (∏ u ∈ x, (NNReal.sqrt (ρ₀ u * ρ₁ u) : ℝ≥0∞)) ^ 2 =
      (∏ u ∈ x, (ρ₀ u : ℝ≥0∞)) * ∏ u ∈ x, (ρ₁ u : ℝ≥0∞) := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun u _ ↦ ?_
    rw [← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_mul]
  have hexp' := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hexp
  push_cast at hexp'
  simp only [poissonConfigDensity_def, mul_pow, hprod]
  calc _ = ENNReal.ofReal (Real.exp (μ W).toReal) ^ 2 * (∏ u ∈ x, (ρ₀ u : ℝ≥0∞)) *
          (∏ u ∈ x, (ρ₁ u : ℝ≥0∞)) * (ENNReal.expNeg (∫⁻ u in W, ρ₀ u ∂μ) *
            ENNReal.expNeg (∫⁻ u in W, ρ₁ u ∂μ) : ℝ≥0∞) := by ring
    _ = _ := by rw [← hexp']; ring

/-- **The Hellinger affinity of two Poisson laws.** For a reference measure `μ` with
`μ(W) < ∞` and no atoms in the measurable window `W`, and measurable intensity functions
`ρ₀, ρ₁` with `∫_W ρ₀ dμ < ∞`, the Poisson densities `fᵢ = poissonConfigDensity μ W ρᵢ` against
the Poisson reference law `π = poissonConfigLaw μ W` satisfy
`∫ √(f₀ f₁) dπ = exp (-½ ∫_W (√ρ₁ - √ρ₀)² dμ)`. When `∫_W ρ₁ dμ = ∞` both sides are `0`. -/
theorem lintegral_sqrt_poissonConfigDensity_mul [MeasurableEq S]
    [NullSingletonClass (μ.restrict W)] (hWm : MeasurableSet W) (hW : μ W ≠ ∞)
    (hρ₀ : Measurable ρ₀) (hρ₁ : Measurable ρ₁) (hρ₀W : ∫⁻ u in W, ρ₀ u ∂μ ≠ ∞) :
    ∫⁻ x, (poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x) ^ (1 / 2 : ℝ)
        ∂poissonConfigLaw μ W =
      ENNReal.expNeg ((1 / 2 : ℝ≥0∞) *
        ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ) := by
  set D := ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ
  set g : S → ℝ≥0 := fun u ↦ NNReal.sqrt (ρ₀ u * ρ₁ u)
  have hg : Measurable g := by fun_prop
  -- The square root of `f₀ f₁` is `e^{-D/2}` times the Poisson density of `g`.
  have hsqrt (x : Finset S) :
      (poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x) ^ (1 / 2 : ℝ) =
        ENNReal.expNeg ((1 / 2 : ℝ≥0∞) * D) * poissonConfigDensity μ W g x := by
    rw [poissonConfigDensity_mul_eq_sq hρ₀ hρ₁, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      ENNReal.pow_rpow_inv_natCast two_ne_zero]
  simp_rw [hsqrt]
  rw [lintegral_const_mul _ (measurable_poissonConfigDensity μ W hg)]
  rcases eq_or_ne D ∞ with hD | hD
  · simp [hD, ENNReal.mul_top]
  -- Otherwise `∫_W g dμ ≤ 2 ∫_W ρ₀ dμ + D < ∞`, and the density of `g` integrates to `1`.
  have hgW : (μ.withDensity fun u ↦ (g u : ℝ≥0∞)) W ≠ ∞ := by
    have hle : ∫⁻ u in W, (g u : ℝ≥0∞) ∂μ ≤ 2 * ∫⁻ u in W, ρ₀ u ∂μ + D := by
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
      refine lintegral_mono fun u ↦ ?_
      -- Pointwise, `√(ρ₀ ρ₁) ≤ 2 ρ₀ + (√ρ₁ - √ρ₀)²`.
      have h : (g u : ℝ) ≤ 2 * ρ₀ u + (√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2 := by
        rw [Real.coe_sqrt, NNReal.coe_mul, Real.sqrt_mul (ρ₀ u).coe_nonneg]
        nlinarith [Real.sq_sqrt (ρ₀ u).coe_nonneg, sq_nonneg (2 * √(ρ₀ u : ℝ) - √(ρ₁ u : ℝ))]
      rw [← ENNReal.ofReal_coe_nnreal (p := g u), ← ENNReal.ofReal_coe_nnreal (p := ρ₀ u),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h
    rw [withDensity_apply _ hWm]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hρ₀W, hD⟩) hle
  have := isProbabilityMeasure_poissonConfigLaw _ hgW
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← poissonConfigLaw_withDensity_eq μ hWm hW hg, measure_univ, mul_one]

/-- **The Hellinger affinity of two Poisson laws**, for `TauCeti.hellingerAffinity`. For a
reference measure `μ` with `μ(W) < ∞` and no atoms in the measurable window `W`, and measurable
intensity functions `ρ₀, ρ₁` with finite integrals over `W`, the Poisson laws on `W` with
intensities `ρ₀ · μ` and `ρ₁ · μ` have Hellinger affinity `exp (-½ ∫_W (√ρ₁ - √ρ₀)² dμ)`. -/
theorem hellingerAffinity_poissonConfigLaw [MeasurableEq S]
    [NullSingletonClass (μ.restrict W)] (hWm : MeasurableSet W) (hW : μ W ≠ ∞)
    (hρ₀ : Measurable ρ₀) (hρ₁ : Measurable ρ₁) (hρ₀W : ∫⁻ u in W, ρ₀ u ∂μ ≠ ∞)
    (hρ₁W : ∫⁻ u in W, ρ₁ u ∂μ ≠ ∞) :
    hellingerAffinity (poissonConfigLaw (μ.withDensity fun u ↦ (ρ₀ u : ℝ≥0∞)) W)
        (poissonConfigLaw (μ.withDensity fun u ↦ (ρ₁ u : ℝ≥0∞)) W) =
      Real.exp (-(1 / 2) * ∫ u in W, (√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2 ∂μ) := by
  have := isProbabilityMeasure_poissonConfigLaw μ hW
  have := isProbabilityMeasure_poissonConfigLaw (μ.withDensity fun u ↦ (ρ₀ u : ℝ≥0∞))
    (W := W) (by rwa [withDensity_apply _ hWm])
  have := isProbabilityMeasure_poissonConfigLaw (μ.withDensity fun u ↦ (ρ₁ u : ℝ≥0∞))
    (W := W) (by rwa [withDensity_apply _ hWm])
  rw [hellingerAffinity_eq_integral_of_eq_withDensity (poissonConfigLaw_withDensity_eq μ hWm hW hρ₀)
    (poissonConfigLaw_withDensity_eq μ hWm hW hρ₁) (by fun_prop) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (by fun_prop)]
  -- Both densities are finite, so `√(f₀ f₁)` agrees with its `ℝ≥0∞`-valued counterpart.
  have hfin (ρ : S → ℝ≥0) (x : Finset S) : poissonConfigDensity μ W ρ x ≠ ∞ := by
    rw [poissonConfigDensity_def]
    exact ENNReal.mul_ne_top (by finiteness) (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top)
  have hcongr (x : Finset S) :
      ENNReal.ofReal √((poissonConfigDensity μ W ρ₀ x).toReal *
          (poissonConfigDensity μ W ρ₁ x).toReal) =
        (poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.toReal_mul, Real.sqrt_eq_rpow, ENNReal.toReal_rpow,
      ENNReal.ofReal_toReal (by finiteness [hfin ρ₀ x, hfin ρ₁ x])]
  simp_rw [hcongr]
  -- The real integral of `(√ρ₁ - √ρ₀)²` is the real part of its lower integral, which is finite.
  rw [lintegral_sqrt_poissonConfigDensity_mul hWm hW hρ₀ hρ₁ hρ₀W,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (by fun_prop)]
  set D := ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ
  have hD : D ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ u in W, ((ρ₀ u : ℝ≥0∞) + ρ₁ u) ∂μ) ?_
      (lintegral_mono fun u ↦ ?_)
    · rw [lintegral_add_left (by fun_prop)]
      exact ENNReal.add_ne_top.2 ⟨hρ₀W, hρ₁W⟩
    · rw [← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      nlinarith [Real.sq_sqrt (ρ₀ u).coe_nonneg, Real.sq_sqrt (ρ₁ u).coe_nonneg,
        mul_nonneg (Real.sqrt_nonneg (ρ₀ u)) (Real.sqrt_nonneg (ρ₁ u))]
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, (d : ℝ≥0∞) = D := ⟨D.toNNReal, ENNReal.coe_toNNReal hD⟩
  rw [← hd, ← ENNReal.coe_ofNat, ← ENNReal.coe_one, ← ENNReal.coe_div two_ne_zero,
    ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.coe_toReal, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.exp_nonneg _), NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, neg_mul]

end TauCeti
