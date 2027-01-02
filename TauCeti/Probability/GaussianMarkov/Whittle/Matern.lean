/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaussianMarkov.Whittle.Basic
public import TauCeti.Probability.RandomField.Matern.Spectral
public import TauCeti.Probability.RandomField.Spectral.Measure
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Stationary solutions of Whittle's equation are Matérn fields

For `ν, κ > 0`, the finite measure on `ℝ^d` that solves Whittle's equation
`(κ² + ‖k‖²)^{ν + d/2} F = (2π)^{-d} dk` is a multiple of the Matérn spectral measure of smoothness
`ν` and scale `1/κ`. Its characteristic function is therefore the Matérn covariance
`σ² φ_{ν,1/κ}(‖h‖)`, with marginal variance `σ² = Γ(ν) / (Γ(ν + d/2) (4π)^{d/2} κ^{2ν})`. A
mean-square continuous second-order stationary field on `ℝ^d`, over a finite measure, solves
Whittle's equation, in the sense that its spectral measure does, exactly when it has this
covariance. The dimension `d` may be `0`.

## Main definitions

* `TauCeti.Probability.whittleVariance d ν κ`: the marginal variance `σ²`.

## Main results

* `TauCeti.Probability.whittleVariance_pos`, `TauCeti.Probability.whittleVariance_zero_left`: the
  marginal variance is positive for `ν, κ > 0`, and `(κ^{2ν})⁻¹` in dimension `0` when `ν` is not a
  nonpositive integer.
* `TauCeti.Probability.whittleDensity_eq_whittleVariance_mul`: the Whittle density is `σ²` times
  the Matérn spectral density of scale `1/κ`, and
  `TauCeti.Probability.withDensity_whittleDensity_eq_smul`: the same for the measures.
* `TauCeti.Probability.isFiniteMeasure_whittleMeasure`: the measure with the Whittle density is
  finite, for `ν > 0` and `κ ≠ 0`.
* `TauCeti.Probability.charFun_whittleMeasure`: its characteristic function is the Matérn
  covariance, for `ν, κ > 0`.
* `TauCeti.Probability.integral_exp_mul_I_mul_rpow_eq_maternCorrelation`: the case `d = 1` as a
  Fourier integral over `ℝ`, for `ν, κ > 0`.
* `TauCeti.Probability.IsWhittleSpectral.charFun_eq`: if `τ² F` solves Whittle's equation, the
  characteristic function of `F` is the Matérn covariance with variance `σ² / τ²`.
* `TauCeti.IsSecondOrderStationary.whittle_iff`: stationary solutions of Whittle's equation are
  the stationary fields with the Matérn covariance.

## References

* F. Lindgren, H. Rue and J. Lindström, *An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach*, J. R. Stat. Soc.
  Ser. B 73 (2011), 423–498, pp. 426–427 and (12), p. 436.
* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, p. 213.

The comparison of the two densities is adapted from `MSSS/Lattice/SPDE.lean` of B. Braams,
`lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {d : ℕ} {ν κ : ℝ}

/-! ### The marginal variance -/

/-- The **marginal variance** `σ² = Γ(ν) / (Γ(ν + d/2) (4π)^{d/2} κ^{2ν})` of the stationary
solution of Whittle's equation on `ℝ^d`. It is used for `ν, κ > 0`. -/
def whittleVariance (d : ℕ) (ν κ : ℝ) : ℝ :=
  Real.Gamma ν / (Real.Gamma (ν + d / 2) * (4 * Real.pi) ^ ((d : ℝ) / 2) * κ ^ (2 * ν))

/-- The defining formula of the marginal variance. -/
theorem whittleVariance_def (d : ℕ) (ν κ : ℝ) :
    whittleVariance d ν κ =
      Real.Gamma ν / (Real.Gamma (ν + d / 2) * (4 * Real.pi) ^ ((d : ℝ) / 2) * κ ^ (2 * ν)) :=
  (rfl)

/-- The marginal variance is positive for `ν, κ > 0`. -/
theorem whittleVariance_pos (d : ℕ) (hν : 0 < ν) (hκ : 0 < κ) : 0 < whittleVariance d ν κ := by
  rw [whittleVariance_def]
  positivity

/-- In dimension `0` the marginal variance is `(κ^{2ν})⁻¹`, for `ν` not a nonpositive integer. -/
@[simp]
theorem whittleVariance_zero_left (hν : ∀ m : ℕ, ν ≠ -m) (κ : ℝ) :
    whittleVariance 0 ν κ = (κ ^ (2 * ν))⁻¹ := by
  simp [whittleVariance_def, div_mul_cancel_left₀ (Real.Gamma_ne_zero hν)]

/-! ### The Whittle measure -/

/-- **The Whittle density is a multiple of the Matérn spectral density**: for `ν, κ > 0` it is
`σ²` times the Matérn spectral density of smoothness `ν` and scale `1/κ`. -/
theorem whittleDensity_eq_whittleVariance_mul (hν : 0 < ν) (hκ : 0 < κ)
    (k : EuclideanSpace ℝ (Fin d)) :
    whittleDensity d ν κ k = whittleVariance d ν κ * maternSpectralDensity ν (1 / κ) d k := by
  have hπ : (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) = (2 * Real.pi) ^ (d : ℝ) := by
    have hsq : 4 * Real.pi * Real.pi = (2 * Real.pi) ^ 2 := by ring
    rw [← Real.mul_rpow (by positivity) Real.pi_pos.le, hsq,
      Real.sq_rpow_div_two (by positivity)]
  -- Pull `κ²` out of the power.
  have hpow : (κ ^ 2 + ‖k‖ ^ 2) ^ (-ν - (d : ℝ) / 2) =
      (κ ^ (2 * ν))⁻¹ * (1 / κ) ^ d * (1 + (1 / κ) ^ 2 * ‖k‖ ^ 2) ^ (-ν - (d : ℝ) / 2) := by
    have hbase : κ ^ 2 + ‖k‖ ^ 2 = κ ^ 2 * (1 + (1 / κ) ^ 2 * ‖k‖ ^ 2) := by field_simp
    have hκd : (κ ^ 2) ^ (-ν - (d : ℝ) / 2) = (κ ^ (2 * ν))⁻¹ * (1 / κ) ^ d := by
      rw [← Real.rpow_natCast_mul hκ.le, one_div, inv_pow, ← Real.rpow_natCast κ d,
        ← Real.rpow_neg hκ.le, ← Real.rpow_neg hκ.le, ← Real.rpow_add hκ]
      congr 1
      push_cast
      ring
    rw [hbase, Real.mul_rpow (by positivity) (by positivity), hκd]
  have : 0 < Real.Gamma (ν + d / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [whittleDensity_def, whittleVariance_def, maternSpectralDensity_def, neg_add', hpow,
    Real.rpow_neg (by positivity), ← hπ]
  field_simp

/-- **The Whittle measure is a multiple of the Matérn spectral measure**: for `ν, κ > 0` it is
`σ²` times the Matérn spectral measure of smoothness `ν` and scale `1/κ`. -/
theorem withDensity_whittleDensity_eq_smul (hν : 0 < ν) (hκ : 0 < κ) :
    (volume.withDensity fun k ↦ ENNReal.ofReal (whittleDensity d ν κ k)) =
      ENNReal.ofReal (whittleVariance d ν κ) • maternSpectralMeasure ν (1 / κ) d := by
  rw [maternSpectralMeasure_def, ← withDensity_smul _ (by fun_prop)]
  congr 1
  funext k
  rw [whittleDensity_eq_whittleVariance_mul hν hκ,
    ENNReal.ofReal_mul (whittleVariance_pos d hν hκ).le, Pi.smul_apply, smul_eq_mul]

/-- The Whittle measure is finite for `ν > 0` and `κ ≠ 0`. -/
theorem isFiniteMeasure_whittleMeasure (hν : 0 < ν) (hκ : κ ≠ 0) :
    IsFiniteMeasure (volume.withDensity fun k ↦ ENNReal.ofReal (whittleDensity d ν κ k)) := by
  wlog hpos : 0 < κ generalizing κ
  · simpa using this (neg_ne_zero.2 hκ) (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hκ))
  have := isProbabilityMeasure_maternSpectralMeasure hν (one_div_pos.2 hpos) d
  rw [withDensity_whittleDensity_eq_smul hν hpos]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- **The Whittle measure is Matérn**: for `ν, κ > 0`, the characteristic function of the measure
with density `whittleDensity d ν κ` is `h ↦ σ² φ_{ν,1/κ}(‖h‖)` with `σ² = whittleVariance d ν κ`. -/
theorem charFun_whittleMeasure (hν : 0 < ν) (hκ : 0 < κ) (h : EuclideanSpace ℝ (Fin d)) :
    charFun (volume.withDensity fun k ↦ ENNReal.ofReal (whittleDensity d ν κ k)) h =
      ((whittleVariance d ν κ * maternCorrelation ν (1 / κ) ‖h‖ : ℝ) : ℂ) := by
  rw [withDensity_whittleDensity_eq_smul hν hκ, charFun_smul_measure,
    ENNReal.toReal_ofReal (whittleVariance_pos d hν hκ).le,
    charFun_maternSpectralMeasure hν (one_div_pos.2 hκ), Complex.ofReal_mul]

/-- **The Whittle density on the line**: for `ν, κ > 0`, the Fourier integral of
`(κ² + k²)^{-(ν + 1/2)}` over `ℝ` is `2π σ² φ_{ν,1/κ}(t)` with `σ² = whittleVariance 1 ν κ`. -/
theorem integral_exp_mul_I_mul_rpow_eq_maternCorrelation (hν : 0 < ν) (hκ : 0 < κ) (t : ℝ) :
    ∫ k : ℝ, Complex.exp ((k * t : ℝ) * Complex.I) * ((κ ^ 2 + k ^ 2) ^ (-(ν + 1 / 2)) : ℝ) =
      ((2 * Real.pi * (whittleVariance 1 ν κ * maternCorrelation ν (1 / κ) t) : ℝ) : ℂ) := by
  -- the coordinate of `ℝ^1` preserves the volume
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hee (x : EuclideanSpace ℝ (Fin 1)) : e x = x 0 := by simp [e]
  have h := charFun_whittleMeasure (d := 1) hν hκ (EuclideanSpace.single 0 t)
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (measurable_whittleDensity 1 ν κ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    PiLp.norm_single, Real.norm_eq_abs, maternCorrelation_abs] at h
  rw [Complex.ofReal_mul, ← h, ← integral_const_mul, ← he.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hx : ‖x‖ ^ 2 = x 0 ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  have hd : whittleDensity 1 ν κ x =
      (2 * Real.pi)⁻¹ * (κ ^ 2 + x 0 ^ 2) ^ (-(ν + 1 / 2)) := by
    rw [whittleDensity_def, hx, Nat.cast_one, Real.rpow_neg_one]
  have hi : inner ℝ x (EuclideanSpace.single 0 t) = x 0 * t := by
    rw [EuclideanSpace.inner_single_right, conj_trivial, mul_comm]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  beta_reduce
  rw [hee, ENNReal.toReal_ofReal (whittleDensity_nonneg 1 ν κ x), hd, hi, Complex.real_smul,
    Complex.ofReal_mul (2 * Real.pi)⁻¹, Complex.ofReal_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (by simp [hπ]), one_mul, mul_comm]

/-- **Scaling the solution divides the variance**: for `ν, κ > 0`, if `τ² F`, the spectral measure
of `τ x` for a stationary field `x` with spectral measure `F`, solves Whittle's equation in spectral
form, then the characteristic function of `F` is `h ↦ (σ² / τ²) φ_{ν,1/κ}(‖h‖)`. -/
theorem IsWhittleSpectral.charFun_eq (hν : 0 < ν) (hκ : 0 < κ) {τ : ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : IsWhittleSpectral d ν κ (ENNReal.ofReal (τ ^ 2) • F)) (h : EuclideanSpace ℝ (Fin d)) :
    charFun F h = ((whittleVariance d ν κ / τ ^ 2 * maternCorrelation ν (1 / κ) ‖h‖ : ℝ) : ℂ) := by
  have hc (x : EuclideanSpace ℝ (Fin d)) : ((τ ^ 2 : ℝ) : ℂ) * charFun F x =
      ((whittleVariance d ν κ * maternCorrelation ν (1 / κ) ‖x‖ : ℝ) : ℂ) := by
    rw [← charFun_whittleMeasure hν hκ, ← (isWhittleSpectral_iff hκ.ne' _).1 hF,
      charFun_smul_measure, ENNReal.toReal_ofReal (sq_nonneg τ)]
  -- The measure `0` does not solve the equation, so `τ ≠ 0`.
  have hτ : τ ≠ 0 := by
    rintro rfl
    have h0 : (0 : ℂ) = (whittleVariance d ν κ : ℂ) := by simpa using hc 0
    exact (whittleVariance_pos d hν hκ).ne (by exact_mod_cast h0)
  rw [div_mul_eq_mul_div, Complex.ofReal_div, ← hc, mul_div_cancel_left₀]
  exact_mod_cast pow_ne_zero 2 hτ

end TauCeti.Probability

namespace TauCeti

open Probability

/-- **Stationary solutions of Whittle's equation are Matérn fields**: for `ν, κ > 0` and a
mean-square continuous second-order stationary field on `ℝ^d`, over a finite measure, every finite
measure whose characteristic function is the covariance solves Whittle's equation in spectral form
if and only if the covariance is `σ² φ_{ν,1/κ}(‖h‖)` with `σ² = whittleVariance d ν κ`. There is
exactly one such measure, the spectral measure of the field. -/
theorem IsSecondOrderStationary.whittle_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {ν κ : ℝ} (hν : 0 < ν) (hκ : 0 < κ)
    {Z : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hZ : IsSecondOrderStationary Z P)
    (hms : IsMeanSquareContinuous Z P) :
    (∀ F : Measure (EuclideanSpace ℝ (Fin d)), IsFiniteMeasure F →
        (∀ h, charFun F h = (stationaryCov Z P h : ℂ)) → IsWhittleSpectral d ν κ F) ↔
      ∀ h, stationaryCov Z P h = whittleVariance d ν κ * maternCorrelation ν (1 / κ) ‖h‖ := by
  refine ⟨fun H h ↦ ?_, fun H F hF hchar ↦ ?_⟩
  · -- The spectral measure of the field solves the equation, so it is the Whittle measure.
    obtain ⟨F, ⟨hF, hchar⟩, -⟩ := (hZ.existsUnique_spectralMeasure hms).1
    have hh := hchar h
    rw [(isWhittleSpectral_iff hκ.ne' F).1 (H F hF hchar), charFun_whittleMeasure hν hκ] at hh
    exact (Complex.ofReal_injective hh).symm
  · have := isFiniteMeasure_whittleMeasure (d := d) hν hκ.ne'
    refine (isWhittleSpectral_iff hκ.ne' F).2 (Measure.ext_of_charFun (funext fun h ↦ ?_))
    rw [hchar, H, charFun_whittleMeasure hν hκ]

end TauCeti
