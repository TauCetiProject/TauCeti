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

If moreover the orbital integrand at `x` itself is integrable, then `⟪v, W x⟫` is the *period*
`∫ c(x⁻¹ (h • x)) ⟪v, ρ(h)⁻¹ v⟫ dh`. So the period equals `d` times the quotient squared norm,
and any quantity bounded by `P` times the modulus of the period, such as the volume of a ball in
`H`, is bounded by `P · d · ‖W‖₂²`.

## Main results

* `TauCeti.integrable_norm_sq_and_mul_integral_cutoffMeasure_eq_inner_of_reproduce`: `W` is
  square-integrable on the orbit space and `d ‖W‖₂² = ⟪v, W x⟫`.
* `TauCeti.integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce`: the period equals
  `d ‖W‖₂²`.
* `TauCeti.le_mul_mul_integral_cutoffMeasure_of_le_mul_norm_period`: a bound by `P` times the
  modulus of the period is a bound by `P · d · ‖W‖₂²`.

## Provenance

The Bessel norm identity is the unfolding step of
`New.DiscreteSeries.formalDegree_mul_integral_norm_sq_besselAverage` in
`New/Spanning/Bessel/LargeFunction.lean` of [lsernau/grh-lean][short-proof]. The period identity
and the bound by the period generalize `New.DiscreteSeries.besselBallVolume_le_of_period` in the
same file, with the ball volume and the period of a discrete series coefficient replaced by an
arbitrary real `B` and the period of the kernel `c`.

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
`TauCeti.integrable_norm_sq_and_mul_integral_cutoffMeasure_eq_inner_of_reproduce`, if the
orbital integrand at `x` is integrable, then the period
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

/-- **A bound by the period.** In the situation of
`TauCeti.integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce`, with `0 ≤ d`: if `B` is
at most `P` times the modulus of the period `∫ c(x⁻¹ (h • x)) ⟪v, ρ(h)⁻¹ v⟫ dh`, then `B` is at
most `P · d · ‖W‖₂²`. In the discrete-series application `B` is the volume of a ball in the
Bessel subgroup and `d` the formal degree. -/
theorem le_mul_mul_integral_cutoffMeasure_of_le_mul_norm_period [CompleteSpace V]
    (ρ : H → V ≃ₗᵢ[ℂ] V) (v : V) (x : G) {c : G → ℂ} {W : G → V} {d B P : ℝ} (hd : 0 ≤ d)
    (hc : ∀ a, c a⁻¹ = conj (c a))
    (hW : ∀ y, W y = ∫ h, c (x⁻¹ * (h • y)) • (ρ h).symm v ∂ν)
    (hcov : ∀ h y, W (h • y) = ρ h (W y))
    (hint : Integrable (fun y ↦ c (y⁻¹ * x) • W y) μ)
    (hrep : (d : ℂ) • (∫ y, c (y⁻¹ * x) • W y ∂μ) = W x)
    (hf : Integrable (fun h ↦ c (x⁻¹ * (h • x)) • (ρ h).symm v) ν)
    (hB : B ≤ P * ‖∫ h, c (x⁻¹ * (h • x)) * ⟪v, (ρ h).symm v⟫_ℂ ∂ν‖) :
    B ≤ P * (d * ∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) := by
  rwa [integral_mul_inner_eq_mul_integral_cutoffMeasure_of_reproduce ρ v x d hc hW hcov hint
    hrep hf, ← Complex.ofReal_mul,
    Complex.norm_of_nonneg (mul_nonneg hd (integral_nonneg fun y ↦ sq_nonneg _))] at hB

end TauCeti
