/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Poisson.Density

/-!
# The Hellinger affinity of two Poisson laws on a window

For intensity functions `ρ₀, ρ₁ : S → ℝ≥0` against a reference measure `μ` without atoms in a
window `W` of finite measure, let `fᵢ = poissonConfigDensity μ W ρᵢ` be the density of the Poisson
law with intensity `ρᵢ · μ` against the Poisson law `π = poissonConfigLaw μ W`. The Hellinger
affinity of the two laws is
`∫ √(f₀ f₁) dπ = exp(-½ ∫_W (√ρ₁ - √ρ₀)² dμ)`.
The square root of `f₀ f₁` is a constant multiple of the Poisson density of the intensity
`√(ρ₀ ρ₁)`, whose integral against `π` is one, and the constants combine through the identity
`(√ρ₁ - √ρ₀)² + 2 √(ρ₀ ρ₁) = ρ₀ + ρ₁`.

Only `ρ₀` is asked to have a finite integral over `W`. When `∫_W ρ₁ dμ = ∞` both sides vanish:
the density `f₁` is zero, and `√ρ₁ - √ρ₀` is not square-integrable on `W`. Without a finite
integral of `ρ₀` the identity fails: `ρ₀ = ρ₁ = 1/u` on `W = (0, 1]` makes both densities vanish,
while the right side is `1`.

## Main statements

* `TauCeti.lintegral_sqrt_poissonConfigDensity_mul`: the Hellinger affinity
  `∫ √(f₀ f₁) dπ = exp(-½ ∫_W (√ρ₁ - √ρ₀)² dμ)` of two Poisson laws on a window.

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

/-- Pointwise, `(√b - √a)² + 2 √(a b) = a + b`, in `ℝ≥0∞`. -/
private theorem ofReal_sq_sqrt_sub_add_two_mul_sqrt (a b : ℝ≥0) :
    ENNReal.ofReal ((√(b : ℝ) - √(a : ℝ)) ^ 2) + 2 * (NNReal.sqrt (a * b) : ℝ≥0∞) = a + b := by
  have ha := Real.sq_sqrt a.coe_nonneg
  have hb := Real.sq_sqrt b.coe_nonneg
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, NNReal.coe_mul,
    Real.sqrt_mul a.coe_nonneg, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_add a.coe_nonneg b.coe_nonneg]
  congr 1
  linear_combination ha + hb

/-- Pointwise, `√(a b) ≤ (√b - √a)² + 2 a`, in `ℝ≥0∞`. -/
private theorem sqrt_mul_le_ofReal_sq_sqrt_sub_add (a b : ℝ≥0) :
    (NNReal.sqrt (a * b) : ℝ≥0∞) ≤ ENNReal.ofReal ((√(b : ℝ) - √(a : ℝ)) ^ 2) + 2 * a := by
  have ha := Real.sq_sqrt a.coe_nonneg
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, NNReal.coe_mul,
    Real.sqrt_mul a.coe_nonneg, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_coe_nnreal (p := a),
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (√(b : ℝ) - 3 / 2 * √(a : ℝ)), sq_nonneg √(a : ℝ)]

/-- If `c² = e^{-∫_W ρ₀ dμ} e^{-∫_W ρ₁ dμ}`, then the square root of the product of the Poisson
densities of `ρ₀` and `ρ₁` is `c e^{μ(W)} ∏_{u ∈ x} √(ρ₀(u) ρ₁(u))`. -/
private theorem sqrt_poissonConfigDensity_mul_eq (μ : Measure S) (W : Set S) (ρ₀ ρ₁ : S → ℝ≥0)
    {c : ℝ≥0∞} (hc : c ^ 2 =
      ENNReal.expNeg (∫⁻ u in W, ρ₀ u ∂μ) * ENNReal.expNeg (∫⁻ u in W, ρ₁ u ∂μ))
    (x : Finset S) :
    (poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x) ^ (2⁻¹ : ℝ) =
      c * (ENNReal.ofReal (Real.exp (μ W).toReal) *
        ∏ u ∈ x, (NNReal.sqrt (ρ₀ u * ρ₁ u) : ℝ≥0∞)) := by
  have hprod : (∏ u ∈ x, (NNReal.sqrt (ρ₀ u * ρ₁ u) : ℝ≥0∞)) ^ 2 =
      (∏ u ∈ x, (ρ₀ u : ℝ≥0∞)) * ∏ u ∈ x, (ρ₁ u : ℝ≥0∞) := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun u _ ↦ ?_
    rw [← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_mul]
  have h := ENNReal.pow_rpow_inv_natCast (n := 2) two_ne_zero (c *
    (ENNReal.ofReal (Real.exp (μ W).toReal) * ∏ u ∈ x, (NNReal.sqrt (ρ₀ u * ρ₁ u) : ℝ≥0∞)))
  rw [Nat.cast_ofNat] at h
  rw [← h, poissonConfigDensity_def, poissonConfigDensity_def, mul_pow, mul_pow, hc, hprod]
  congr 1
  ring

/-- **Hellinger affinity of Poisson laws.** For a reference measure `μ` without atoms in the
window `W`, `μ(W) < ∞`, and measurable intensity functions `ρ₀, ρ₁` with `∫_W ρ₀ dμ < ∞`, the
densities `fᵢ = poissonConfigDensity μ W ρᵢ` satisfy
`∫ √(f₀ f₁) d(poissonConfigLaw μ W) = exp(-½ ∫_W (√ρ₁ - √ρ₀)² dμ)`. When `∫_W ρ₁ dμ = ∞` both
sides are zero. -/
theorem lintegral_sqrt_poissonConfigDensity_mul [MeasurableEq S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞) {ρ₀ ρ₁ : S → ℝ≥0} (hρ₀ : Measurable ρ₀)
    (hρ₁ : Measurable ρ₁) (hρ₀W : ∫⁻ u in W, ρ₀ u ∂μ ≠ ∞) :
    ∫⁻ x, (poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x) ^ (2⁻¹ : ℝ)
        ∂poissonConfigLaw μ W =
      ENNReal.expNeg (2⁻¹ * ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ) := by
  set σ : S → ℝ≥0 := fun u ↦ NNReal.sqrt (ρ₀ u * ρ₁ u)
  have hσ : Measurable σ := NNReal.continuous_sqrt.measurable.comp (hρ₀.mul hρ₁)
  have hsq : Measurable fun u ↦ ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) := by fun_prop
  set J := ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ
  set Iσ := ∫⁻ u in W, σ u ∂μ
  set E := ENNReal.ofReal (Real.exp (μ W).toReal)
  -- Integrating `(√ρ₁ - √ρ₀)² + 2 √(ρ₀ ρ₁) = ρ₀ + ρ₁` over `W`.
  have hsum : J + 2 * Iσ = (∫⁻ u in W, ρ₀ u ∂μ) + ∫⁻ u in W, ρ₁ u ∂μ := by
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left hsq,
      ← lintegral_add_left (by fun_prop)]
    exact lintegral_congr fun u ↦ ofReal_sq_sqrt_sub_add_two_mul_sqrt (ρ₀ u) (ρ₁ u)
  have hexp : (ENNReal.expNeg (2⁻¹ * J) * ENNReal.expNeg Iσ : ℝ≥0∞) ^ 2 =
      ENNReal.expNeg (∫⁻ u in W, ρ₀ u ∂μ) * ENNReal.expNeg (∫⁻ u in W, ρ₁ u ∂μ) := by
    rw [← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← ENNReal.coe_pow, ← Nat.cast_ofNat (n := 2),
      ← ENNReal.expNeg_mul_natCast, Nat.cast_ofNat, add_mul, mul_right_comm,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, mul_comm Iσ, hsum,
      ENNReal.expNeg_add, ENNReal.coe_mul]
  -- The square root of `f₀ f₁` is a constant multiple of the density of `√(ρ₀ ρ₁)`.
  simp_rw [sqrt_poissonConfigDensity_mul_eq μ W ρ₀ ρ₁ hexp, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  by_cases hIσ : Iσ = ∞
  · -- An infinite integral of `√(ρ₀ ρ₁)` forces an infinite integral of `(√ρ₁ - √ρ₀)²`.
    have hle : Iσ ≤ J + 2 * ∫⁻ u in W, ρ₀ u ∂μ := by
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left hsq]
      exact lintegral_mono fun u ↦ sqrt_mul_le_ofReal_sq_sqrt_sub_add (ρ₀ u) (ρ₁ u)
    have hJ : J = ∞ := by
      by_contra hJ
      exact (ENNReal.add_ne_top.2 ⟨hJ, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hρ₀W⟩)
        (top_le_iff.1 (hIσ ▸ hle))
    simp [hIσ, hJ, ENNReal.mul_top]
  · -- Otherwise the density of `√(ρ₀ ρ₁)` has integral one.
    have h1 : ∫⁻ x, (ENNReal.expNeg Iσ : ℝ≥0∞) * (E * ∏ u ∈ x, (σ u : ℝ≥0∞))
        ∂poissonConfigLaw μ W = 1 := by
      rw [← lintegral_poissonConfigDensity μ hW hσ hIσ]
      exact lintegral_congr fun x ↦ by rw [poissonConfigDensity_def]; ring
    rw [h1, mul_one]

end TauCeti
