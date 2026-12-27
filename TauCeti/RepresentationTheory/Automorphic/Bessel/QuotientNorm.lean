/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.InnerProduct

/-!
# The quotient norm of a Bessel average

For an equivariant orbital average `W` of a Hermitian kernel `c`, suppose the right convolution
integrand at `x` is integrable and the integral, scaled by `d`, reproduces `W x`. Then `W` is
square-integrable against the orbit-cutoff measure and `d` times its quotient squared norm equals
`⟪v, W x⟫`, where `v` is the vector used to form the average.

If moreover `V` is complete and the orbital integrand at `x` itself is integrable, then
`⟪v, W x⟫` is the *period* `∫ c(x⁻¹ (h • x)) ⟪v, ρ(h)⁻¹ v⟫ dh`. So the period equals `d` times
the quotient squared norm, and its modulus is `|d|` times it. A quantity bounded by `P` times the
modulus of the period, such as the volume of a ball in `H`, is then bounded by `P · |d| · ‖W‖₂²`.

## Main results

* `TauCeti.integrable_norm_sq_and_mul_integral_cutoffMeasure_eq_inner_of_reproduce`: `W` is
  square-integrable on the orbit space and `d ‖W‖₂² = ⟪v, W x⟫`.
* `TauCeti.integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce`: the period equals
  `d ‖W‖₂²`.
* `TauCeti.norm_integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce`: the modulus of
  the period equals `|d| ‖W‖₂²`.
* `TauCeti.enorm_integral_mul_inner_eq_mul_lintegral_cutoffMeasure_of_reproduce`: the same
  identity in `ℝ≥0∞`, with the lower Lebesgue integral of `‖W‖ₑ ^ 2`.

## Provenance

The Bessel norm identity is the unfolding step of
`New.DiscreteSeries.formalDegree_mul_integral_norm_sq_besselAverage` in
`New/Spanning/Bessel/LargeFunction.lean` of [lsernau/grh-lean][short-proof]. The period
identities generalize the core of `New.DiscreteSeries.besselBallVolume_le_of_period` in the
same file: there the period of a discrete series coefficient bounds the volume of a ball, and here
the period of an arbitrary reproducing kernel `c` is computed.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/LargeFunction.lean
-/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

variable {H G V : Type*} [Group H] [MeasurableSpace H] [MeasurableInv H]
  [Group G] [MeasurableSpace G]
  [MulAction H G] [MeasurableSMul₂ H G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ν : Measure H} [SFinite ν] [ν.IsInvInvariant]
  {μ : Measure G} [SFinite μ] [SMulInvariantMeasure H G μ] [HasOrbitCutoff ν G]

/-- Let `W` be the equivariant orbital average of the Hermitian kernel `c` based at `x`.
If the right convolution integrand at `x` is integrable and the integral reproduces `W x` after
scaling by `d`, then `W` has integrable squared norm on the orbit space and `d` times its quotient
squared norm equals `⟪v, W x⟫`. In the discrete-series application, `d` is the formal degree. -/
theorem integrable_norm_sq_and_mul_integral_cutoffMeasure_eq_inner_of_reproduce
    (ρ : H → V ≃ₗᵢ[ℂ] V) (v : V) (x : G) {c : G → ℂ} {W : G → V} (d : ℝ)
    (hc : ∀ a, c a⁻¹ = conj (c a))
    (hW : ∀ y, W y = ∫ h, c (x⁻¹ * (h • y)) • (ρ h).symm v ∂ν)
    (hcov : ∀ h y, W (h • y) = ρ h (W y))
    (hint : Integrable (fun y ↦ c (y⁻¹ * x) • W y) μ)
    (hrep : (d : ℂ) • (∫ y, c (y⁻¹ * x) • W y ∂μ) = W x) :
    Integrable (fun y ↦ ‖W y‖ ^ 2) (ν.cutoffMeasure μ) ∧
      (d : ℂ) * ↑(∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) = ⟪v, W x⟫_ℂ := by
  have hc' (y : G) : conj (c (x⁻¹ * y)) = c (y⁻¹ * x) := by
    simpa only [mul_inv_rev, inv_inv] using (hc (x⁻¹ * y)).symm
  obtain ⟨hi, he⟩ := integrable_norm_sq_and_integral_cutoffMeasure_eq_inner_of_orbital_average
    (ν := ν) (k := fun y ↦ c (x⁻¹ * y)) ρ v hW hcov (by simpa only [hc'] using hint)
  refine ⟨hi, ?_⟩
  rw [← hrep, inner_smul_right, he]
  simp only [hc']

/-- **The period of a reproducing orbital average.** In the situation of
`TauCeti.integrable_norm_sq_and_mul_integral_cutoffMeasure_eq_inner_of_reproduce`, if `V` is
complete and the orbital integrand at `x` is integrable, then the period
`∫ c(x⁻¹ (h • x)) ⟪v, ρ(h)⁻¹ v⟫ dh` equals `d` times the quotient squared norm of `W`. -/
theorem integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce [CompleteSpace V]
    (ρ : H → V ≃ₗᵢ[ℂ] V) (v : V) (x : G) {c : G → ℂ} {W : G → V} (d : ℝ)
    (hc : ∀ a, c a⁻¹ = conj (c a))
    (hW : ∀ y, W y = ∫ h, c (x⁻¹ * (h • y)) • (ρ h).symm v ∂ν)
    (hcov : ∀ h y, W (h • y) = ρ h (W y))
    (hint : Integrable (fun y ↦ c (y⁻¹ * x) • W y) μ)
    (hrep : (d : ℂ) • (∫ y, c (y⁻¹ * x) • W y ∂μ) = W x)
    (hf : Integrable (fun h ↦ c (x⁻¹ * (h • x)) • (ρ h).symm v) ν) :
    ∫ h, c (x⁻¹ * (h • x)) * ⟪v, (ρ h).symm v⟫_ℂ ∂ν =
      (d : ℂ) * ↑(∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) := by
  rw [(integrable_norm_sq_and_mul_integral_cutoffMeasure_eq_inner_of_reproduce
    ρ v x d hc hW hcov hint hrep).2, hW x, ← integral_inner hf]
  simp only [inner_smul_right]

/-- **The modulus of the period.** In the situation of
`TauCeti.integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce`, the modulus of the period
`∫ c(x⁻¹ (h • x)) ⟪v, ρ(h)⁻¹ v⟫ dh` is `|d|` times the quotient squared norm of `W`. In the
discrete-series application `d` is the formal degree, and a bound for the volume of a ball in the
Bessel subgroup by a multiple of the modulus of the period becomes a bound by `‖W‖₂²`. -/
theorem norm_integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce [CompleteSpace V]
    (ρ : H → V ≃ₗᵢ[ℂ] V) (v : V) (x : G) {c : G → ℂ} {W : G → V} (d : ℝ)
    (hc : ∀ a, c a⁻¹ = conj (c a))
    (hW : ∀ y, W y = ∫ h, c (x⁻¹ * (h • y)) • (ρ h).symm v ∂ν)
    (hcov : ∀ h y, W (h • y) = ρ h (W y))
    (hint : Integrable (fun y ↦ c (y⁻¹ * x) • W y) μ)
    (hrep : (d : ℂ) • (∫ y, c (y⁻¹ * x) • W y ∂μ) = W x)
    (hf : Integrable (fun h ↦ c (x⁻¹ * (h • x)) • (ρ h).symm v) ν) :
    ‖∫ h, c (x⁻¹ * (h • x)) * ⟪v, (ρ h).symm v⟫_ℂ ∂ν‖ =
      |d| * ∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ := by
  rw [integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce ρ v x d hc hW hcov hint
      hrep hf, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_of_nonneg (integral_nonneg fun y ↦ sq_nonneg _)]

/-- **The modulus of the period, in `ℝ≥0∞`.** In the situation of
`TauCeti.norm_integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce`, the modulus of the
period is `‖d‖ₑ` times the lower Lebesgue integral of `‖W‖ₑ ^ 2` on the orbit space. -/
theorem enorm_integral_mul_inner_eq_mul_lintegral_cutoffMeasure_of_reproduce
    [CompleteSpace V] (ρ : H → V ≃ₗᵢ[ℂ] V) (v : V) (x : G) {c : G → ℂ} {W : G → V} (d : ℝ)
    (hc : ∀ a, c a⁻¹ = conj (c a))
    (hW : ∀ y, W y = ∫ h, c (x⁻¹ * (h • y)) • (ρ h).symm v ∂ν)
    (hcov : ∀ h y, W (h • y) = ρ h (W y))
    (hint : Integrable (fun y ↦ c (y⁻¹ * x) • W y) μ)
    (hrep : (d : ℂ) • (∫ y, c (y⁻¹ * x) • W y ∂μ) = W x)
    (hf : Integrable (fun h ↦ c (x⁻¹ * (h • x)) • (ρ h).symm v) ν) :
    ‖∫ h, c (x⁻¹ * (h • x)) * ⟪v, (ρ h).symm v⟫_ℂ ∂ν‖ₑ =
      ‖d‖ₑ * ∫⁻ y, ‖W y‖ₑ ^ 2 ∂ν.cutoffMeasure μ := by
  have hi := (integrable_norm_sq_and_mul_integral_cutoffMeasure_eq_inner_of_reproduce
    ρ v x d hc hW hcov hint hrep).1
  rw [← ofReal_norm, Real.eNorm_eq_ofReal_abs,
    norm_integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce ρ v x d hc hW hcov hint
      hrep hf, ENNReal.ofReal_mul (abs_nonneg d),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y ↦ sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end TauCeti
