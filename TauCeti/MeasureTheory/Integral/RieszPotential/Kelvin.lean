/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
public import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# The Kelvin transform of measures for Riesz potentials

For a centre `x₀`, the inversion `x* = x₀ + (x - x₀) / ‖x - x₀‖²` satisfies
`‖x* - y*‖ = ‖x - y‖ / (‖x - x₀‖ ‖y - x₀‖)`. The Kelvin transform of a measure `ν` is the image
under the inversion of `‖x - x₀‖ ^ (α - n) ν(dx)`, where `n` is the dimension. Its Riesz potential
at `x*` is `‖x - x₀‖ ^ (n - α)` times the potential of `ν` at `x`.

## Main declarations

* `TauCeti.rieszKelvin`: the Kelvin transform of a measure.
* `TauCeti.eNorm_sub_rpow_mul_eNorm_inversion_sub_inversion_rpow`: the Riesz kernel under
  inversion.
* `TauCeti.rieszPotential_rieszKelvin`: potentials under the Kelvin transform.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter IV, §5, (4.5.1)–(4.5.4),
  pp. 260–261.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Kelvin transform** of a measure `ν` with centre `x₀` for the Riesz kernel of order `α`
(Landkof, (4.5.2), p. 261): the image under the inversion `EuclideanGeometry.inversion x₀ 1` of the
measure `‖x - x₀‖ₑ ^ (α - n) ν(dx)`, where `n = finrank ℝ E`. It is meant for measures with
`ν {x₀} = 0`. -/
noncomputable def rieszKelvin (α : ℝ) (x₀ : E) (ν : Measure E) : Measure E :=
  (ν.withDensity fun x ↦ ‖x - x₀‖ₑ ^ (α - Module.finrank ℝ E)).map
    (EuclideanGeometry.inversion x₀ 1)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Characteristic formula for the Kelvin transform of a measure. -/
theorem rieszKelvin_def (α : ℝ) (x₀ : E) (ν : Measure E) :
    rieszKelvin α x₀ ν =
      (ν.withDensity fun x ↦ ‖x - x₀‖ₑ ^ (α - Module.finrank ℝ E)).map
        (EuclideanGeometry.inversion x₀ 1) := by
  rw [rieszKelvin]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The Riesz kernel under inversion.** For the inversion of radius `1` centred at `x₀` and
points `x, y ≠ x₀`, with `n = finrank ℝ E`,
`‖y - x₀‖ ^ (α - n) * ‖x* - y*‖ ^ (α - n) = ‖x - x₀‖ ^ (n - α) * ‖x - y‖ ^ (α - n)` in `ℝ≥0∞`,
where `x*` and `y*` are the images of `x` and `y` (Landkof, (4.5.2), p. 261). -/
theorem eNorm_sub_rpow_mul_eNorm_inversion_sub_inversion_rpow (α : ℝ) {x₀ x y : E}
    (hx : x ≠ x₀) (hy : y ≠ x₀) :
    ‖y - x₀‖ₑ ^ (α - Module.finrank ℝ E) *
        ‖EuclideanGeometry.inversion x₀ 1 x - EuclideanGeometry.inversion x₀ 1 y‖ₑ ^
          (α - Module.finrank ℝ E) =
      ‖x - x₀‖ₑ ^ ((Module.finrank ℝ E : ℝ) - α) *
        ‖x - y‖ₑ ^ (α - Module.finrank ℝ E) := by
  set p := α - Module.finrank ℝ E with hp
  have hn : (Module.finrank ℝ E : ℝ) - α = -p := by rw [hp]; ring
  rw [hn]
  by_cases hxy : x = y
  · subst y
    have ha0 : ‖x - x₀‖ₑ ≠ 0 := by simp [eNorm_eq_zero, sub_eq_zero, hx]
    have haT : ‖x - x₀‖ₑ ≠ ∞ := eNorm_ne_top
    have hap0 : ‖x - x₀‖ₑ ^ p ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, ha0, haT]
    have han0 : ‖x - x₀‖ₑ ^ (-p) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, ha0, haT]
    rcases lt_trichotomy p 0 with hp | hp | hp
    · simp [ENNReal.zero_rpow_of_neg hp, ENNReal.mul_top hap0, ENNReal.mul_top han0]
    · simp [hp]
    · simp [ENNReal.zero_rpow_of_pos hp]
  · have ha : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hb : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have hc : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    simp only [← ofReal_norm]
    rw [← dist_eq_norm (EuclideanGeometry.inversion x₀ 1 x)
      (EuclideanGeometry.inversion x₀ 1 y), EuclideanGeometry.dist_inversion_inversion hx hy,
      one_pow]
    simp only [dist_eq_norm]
    rw [mul_comm (ENNReal.ofReal ‖y - x₀‖ ^ p)]
    have hpos : 0 < 1 / (‖x - x₀‖ * ‖y - x₀‖) * ‖x - y‖ := by positivity
    have hpow : (1 / (‖x - x₀‖ * ‖y - x₀‖) * ‖x - y‖) ^ p * ‖y - x₀‖ ^ p =
        ‖x - x₀‖ ^ (-p) * ‖x - y‖ ^ p := by
      rw [one_div, ← div_eq_inv_mul,
        Real.div_rpow_eq_rpow_neg_mul_rpow hc.le (mul_pos ha hb), Real.mul_rpow ha.le hb.le]
      have hbpow : ‖y - x₀‖ ^ (-p) * ‖y - x₀‖ ^ p = 1 := by
        rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
      calc
        ‖x - x₀‖ ^ (-p) * ‖y - x₀‖ ^ (-p) * ‖x - y‖ ^ p * ‖y - x₀‖ ^ p =
            ‖x - x₀‖ ^ (-p) * ‖x - y‖ ^ p *
              (‖y - x₀‖ ^ (-p) * ‖y - x₀‖ ^ p) := by ring
        _ = _ := by rw [hbpow, mul_one]
    simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
      ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ENNReal.ofReal_rpow_of_pos ha,
      ENNReal.ofReal_rpow_of_pos hb, ENNReal.ofReal_rpow_of_pos hc,
      ENNReal.ofReal_rpow_of_pos hpos] using congrArg ENNReal.ofReal hpow

/-- **Potentials under the Kelvin transform** (Landkof, (4.5.4), p. 261): if `ν` does not charge
the centre `x₀`, then for `x ≠ x₀` the Riesz potential of the Kelvin transform at the inverse point
`x*` is `‖x - x₀‖ ^ (n - α)` times the potential of `ν` at `x`. -/
theorem rieszPotential_rieszKelvin (α : ℝ) {x₀ : E} {ν : Measure E} (hν : ν {x₀} = 0) {x : E}
    (hx : x ≠ x₀) :
    rieszPotential (rieszKelvin α x₀ ν) α (fun _ : E ↦ (1 : ℝ))
        (EuclideanGeometry.inversion x₀ 1 x) =
      ‖x - x₀‖ₑ ^ ((Module.finrank ℝ E : ℝ) - α) *
        rieszPotential ν α (fun _ : E ↦ (1 : ℝ)) x := by
  have hi : Measurable (EuclideanGeometry.inversion x₀ (1 : ℝ)) := by
    refine measurable_of_continuousOn_compl_singleton x₀ ?_
    exact continuousOn_const.inversion continuousOn_const continuousOn_id fun _ hy ↦ hy
  have hy : ∀ᵐ y ∂ν, y ≠ x₀ := by simpa [ae_iff] using hν
  simp only [rieszPotential_def, eNorm_one, mul_one, rieszKelvin_def]
  rw [lintegral_map (by fun_prop) hi,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero
      (by simp [eNorm_eq_zero, sub_eq_zero, hx]) eNorm_ne_top)]
  refine lintegral_congr_ae (hy.mono fun y hy ↦ ?_)
  exact eNorm_sub_rpow_mul_eNorm_inversion_sub_inversion_rpow α hx hy

end TauCeti
