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

For a centre `x₀` and points `x, y ≠ x₀`, the inversion
`x* = x₀ + (x - x₀) / ‖x - x₀‖²` satisfies
`‖x* - y*‖ = ‖x - y‖ / (‖x - x₀‖ ‖y - x₀‖)`. The Kelvin transform of a measure `ν` is the image
under the inversion of `‖x - x₀‖ ^ (α - n) ν(dx)`, where `n` is the dimension. If `ν {x₀} = 0`
and `x ≠ x₀`, its Riesz potential at `x*` is `‖x - x₀‖ ^ (n - α)` times the potential of `ν` at
`x`.

## Main declarations

* `Real.rieszKelvin`: the Kelvin transform of a measure.
* `Real.lintegral_rieszKelvin`: integration against the Kelvin transform.
* `Real.eNorm_sub_rpow_mul_eNorm_inversion_sub_inversion_rpow`: the Riesz kernel under inversion.
* `Real.rieszPotential_rieszKelvin`: potentials under the Kelvin transform.
* `Real.rieszKelvin_apply_univ`, `Real.rieszKelvin_apply_singleton`, and
  `Real.rieszKelvin_rieszKelvin`: total mass, centre mass, and involutivity.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter IV, §5, (4.5.1)–(4.5.4),
  pp. 260–261.
-/

public section

namespace Real

open TauCeti MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Kelvin transform** of a measure `ν` with centre `x₀` for the Riesz kernel of order `α`
(Landkof, (4.5.2), p. 261): the image under the inversion `EuclideanGeometry.inversion x₀ 1` of the
measure `‖x - x₀‖ₑ ^ (α - n) ν(dx)`, where `n = finrank ℝ E`. It is meant for measures with
`ν {x₀} = 0`. -/
noncomputable def rieszKelvin (α : ℝ) (x₀ : E) (ν : Measure E) : Measure E :=
  (ν.withDensity fun x ↦ ‖x - x₀‖ₑ ^ (α - Module.finrank ℝ E)).map
    (EuclideanGeometry.inversion x₀ 1)

omit [BorelSpace E] in
/-- Characteristic formula for the Kelvin transform of a measure. -/
theorem rieszKelvin_def (α : ℝ) (x₀ : E) (ν : Measure E) :
    rieszKelvin α x₀ ν =
      (ν.withDensity fun x ↦ ‖x - x₀‖ₑ ^ (α - Module.finrank ℝ E)).map
        (EuclideanGeometry.inversion x₀ 1) := by
  rw [rieszKelvin]

/-- **Change of variables for the Kelvin transform.** For a measurable nonnegative function `f`,
integration against the Kelvin transform is integration of the weighted pullback by inversion. -/
theorem lintegral_rieszKelvin (α : ℝ) (x₀ : E) (ν : Measure E) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, f y ∂rieszKelvin α x₀ ν =
      ∫⁻ x, ‖x - x₀‖ₑ ^ (α - Module.finrank ℝ E) *
        f (EuclideanGeometry.inversion x₀ 1 x) ∂ν := by
  have hi : Measurable (EuclideanGeometry.inversion x₀ (1 : ℝ)) := by
    refine measurable_of_continuousOn_compl_singleton x₀ ?_
    exact continuousOn_const.inversion continuousOn_const continuousOn_id fun _ hy ↦ hy
  rw [rieszKelvin_def, lintegral_map hf hi,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun x ↦ f (EuclideanGeometry.inversion x₀ 1 x)) from hf.comp hi)]
  rfl

/-- **The total mass of the Kelvin transform** is the Riesz potential of the original measure at
the centre (Landkof, (4.5.3), p. 261). -/
@[simp]
theorem rieszKelvin_apply_univ (α : ℝ) (x₀ : E) (ν : Measure E) :
    rieszKelvin α x₀ ν Set.univ =
      rieszPotential ν α (fun _ : E ↦ (1 : ℝ)) x₀ := by
  rw [← lintegral_one, lintegral_rieszKelvin α x₀ ν measurable_const]
  simp only [mul_one, rieszPotential_def, eNorm_one, eNorm_sub_rev]

/-- The Kelvin transform does not charge the centre if the original measure does not. -/
@[simp]
theorem rieszKelvin_apply_singleton (α : ℝ) (x₀ : E) (ν : Measure E) (hν : ν {x₀} = 0) :
    rieszKelvin α x₀ ν {x₀} = 0 := by
  have hi : Measurable (EuclideanGeometry.inversion x₀ (1 : ℝ)) := by
    refine measurable_of_continuousOn_compl_singleton x₀ ?_
    exact continuousOn_const.inversion continuousOn_const continuousOn_id fun _ hy ↦ hy
  have hpre : EuclideanGeometry.inversion x₀ 1 ⁻¹' {x₀} = {x₀} := by
    ext y
    simp [EuclideanGeometry.inversion_eq_center one_ne_zero]
  rw [rieszKelvin_def, Measure.map_apply hi (measurableSet_singleton x₀), hpre,
    withDensity_apply _ (measurableSet_singleton x₀), lintegral_singleton, hν, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] in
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
  have hx' : EuclideanGeometry.inversion x₀ 1 x ≠ x₀ :=
    (EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 hx
  have hdist := EuclideanGeometry.dist_inversion_mul_dist_center_eq
    (R := (1 : ℝ)) hy hx'
  rw [EuclideanGeometry.inversion_inversion _ one_ne_zero,
    EuclideanGeometry.dist_inversion_center, one_pow] at hdist
  have hreal : ‖y - x₀‖ * ‖EuclideanGeometry.inversion x₀ 1 x -
      EuclideanGeometry.inversion x₀ 1 y‖ = ‖x - y‖ * ‖x - x₀‖⁻¹ := by
    simpa only [dist_eq_norm, one_div, norm_sub_rev, mul_comm] using hdist
  have ha : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have ha0 : ‖x - x₀‖ₑ ≠ 0 := by simp [eNorm_eq_zero, sub_eq_zero, hx]
  have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ p) (congrArg ENNReal.ofReal hreal)
  simpa only [ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)), ofReal_norm,
    ENNReal.ofReal_inv_of_pos ha, ENNReal.mul_rpow_of_ne_top eNorm_ne_top eNorm_ne_top,
    ENNReal.mul_rpow_of_ne_top eNorm_ne_top (ENNReal.inv_ne_top.2 ha0),
    ENNReal.inv_rpow, ENNReal.rpow_neg, mul_comm, mul_left_comm, mul_assoc] using hpow

/-- **Potentials under the Kelvin transform** (Landkof, (4.5.4), p. 261): if `ν` does not charge
the centre `x₀`, then for `x ≠ x₀` the Riesz potential of the Kelvin transform at the inverse point
`x*` is `‖x - x₀‖ ^ (n - α)` times the potential of `ν` at `x`. -/
theorem rieszPotential_rieszKelvin (α : ℝ) {x₀ : E} {ν : Measure E} (hν : ν {x₀} = 0) {x : E}
    (hx : x ≠ x₀) :
    rieszPotential (rieszKelvin α x₀ ν) α (fun _ : E ↦ (1 : ℝ))
        (EuclideanGeometry.inversion x₀ 1 x) =
      ‖x - x₀‖ₑ ^ ((Module.finrank ℝ E : ℝ) - α) *
        rieszPotential ν α (fun _ : E ↦ (1 : ℝ)) x := by
  have _hi : Measurable (EuclideanGeometry.inversion x₀ (1 : ℝ)) := by
    refine measurable_of_continuousOn_compl_singleton x₀ ?_
    exact continuousOn_const.inversion continuousOn_const continuousOn_id fun _ hy ↦ hy
  have hy : ∀ᵐ y ∂ν, y ≠ x₀ := by simpa [ae_iff] using hν
  simp only [rieszPotential_def, eNorm_one, mul_one]
  rw [lintegral_rieszKelvin α x₀ ν (by fun_prop),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero
      (by simp [eNorm_eq_zero, sub_eq_zero, hx]) eNorm_ne_top)]
  refine lintegral_congr_ae (hy.mono fun y hy ↦ ?_)
  exact eNorm_sub_rpow_mul_eNorm_inversion_sub_inversion_rpow α hx hy

/-- **The Kelvin transform is involutive** on measures that do not charge its centre. -/
@[simp]
theorem rieszKelvin_rieszKelvin (α : ℝ) (x₀ : E) (ν : Measure E) (hν : ν {x₀} = 0) :
    rieszKelvin α x₀ (rieszKelvin α x₀ ν) = ν := by
  have _hi : Measurable (EuclideanGeometry.inversion x₀ (1 : ℝ)) := by
    refine measurable_of_continuousOn_compl_singleton x₀ ?_
    exact continuousOn_const.inversion continuousOn_const continuousOn_id fun _ hy ↦ hy
  have hy : ∀ᵐ y ∂ν, y ≠ x₀ := by simpa [ae_iff] using hν
  apply Measure.ext_of_lintegral ν
  intro f hf
  rw [lintegral_rieszKelvin α x₀ _ (by fun_prop), lintegral_rieszKelvin α x₀ _ (by fun_prop)]
  refine lintegral_congr_ae (hy.mono fun x hx ↦ ?_)
  simp only [EuclideanGeometry.inversion_inversion _ one_ne_zero]
  have ha : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have ha0 : ‖x - x₀‖ₑ ≠ 0 := by simp [eNorm_eq_zero, sub_eq_zero, hx]
  have hnorm : ‖EuclideanGeometry.inversion x₀ 1 x - x₀‖ₑ = (‖x - x₀‖ₑ)⁻¹ := by
    simp only [← ofReal_norm]
    rw [← dist_eq_norm (EuclideanGeometry.inversion x₀ 1 x) x₀,
      EuclideanGeometry.dist_inversion_center, one_pow, dist_eq_norm, one_div,
      ENNReal.ofReal_inv_of_pos ha]
  rw [hnorm, ENNReal.inv_rpow, ← mul_assoc, ENNReal.mul_inv_cancel]
  · rw [one_mul]
  · simp [ENNReal.rpow_eq_zero_iff, ha0, eNorm_ne_top]
  · exact ENNReal.rpow_ne_top_of_ne_zero ha0 eNorm_ne_top

end Real
