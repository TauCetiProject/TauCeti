/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Tempered
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Inversion
public import TauCeti.Geometry.Euclidean.Inversion

/-!
# The Kelvin transform of measures for Riesz potentials

For a centre `x₀` and points `x, y ≠ x₀`, the inversion
`x* = x₀ + (x - x₀) / ‖x - x₀‖²` satisfies
`‖x* - y*‖ = ‖x - y‖ / (‖x - x₀‖ ‖y - x₀‖)`. The Kelvin transform of a measure `ν` is the image
under the inversion of `‖x - x₀‖ ^ (α - n) ν(dx)`, where `n` is the dimension. If `ν {x₀} = 0`
and `x ≠ x₀`, its Riesz potential at `x*` is `‖x - x₀‖ ^ (n - α)` times the potential of `ν` at
`x`.

The transform exchanges the behaviour of `ν` at infinity with that of its transform at `x₀`. So for
a locally finite `ν` with `ν {x₀} = 0`, the transform is locally finite if and only if `ν` is
`α`-tempered, and it is then `α`-tempered as well: the locally finite `α`-tempered measures which do
not charge `x₀` are stable under the transform.

## Main declarations

* `Real.rieszKelvin`: the Kelvin transform of a measure.
* `Real.lintegral_rieszKelvin`: integration against the Kelvin transform.
* `Real.eNorm_sub_rpow_mul_eNorm_inversion_sub_inversion_rpow`: the Riesz kernel under inversion.
* `Real.rieszPotential_rieszKelvin`: potentials under the Kelvin transform.
* `Real.rieszKelvin_apply`: evaluation on a measurable set.
* `Real.rieszKelvin_apply_univ`, `Real.rieszKelvin_apply_singleton`, and
  `Real.rieszKelvin_rieszKelvin`: total mass, centre mass, and involutivity.
* `Real.rieszKelvin_apply_ball`: the mass of a ball about the centre.
* `Real.isLocallyFiniteMeasure_rieszKelvin_iff`: the transform is locally finite if and only if
  the measure is `α`-tempered.
* `TauCeti.IsRieszTempered.rieszKelvin`: the transform of an `α`-tempered measure is `α`-tempered.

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
  have hi := EuclideanGeometry.measurable_inversion x₀ (1 : ℝ)
  rw [rieszKelvin_def, lintegral_map hf hi,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun x ↦ f (EuclideanGeometry.inversion x₀ 1 x)) from hf.comp hi)]
  simp only [Pi.mul_apply]

/-- The mass assigned by the Kelvin transform to a measurable set. -/
theorem rieszKelvin_apply (α : ℝ) (x₀ : E) (ν : Measure E) {s : Set E}
    (hs : MeasurableSet s) :
    rieszKelvin α x₀ ν s =
      ∫⁻ x in EuclideanGeometry.inversion x₀ 1 ⁻¹' s,
        ‖x - x₀‖ₑ ^ (α - Module.finrank ℝ E) ∂ν := by
  have hi := EuclideanGeometry.measurable_inversion x₀ (1 : ℝ)
  rw [rieszKelvin_def, Measure.map_apply hi hs, withDensity_apply _ (hi hs)]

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
  have hpre : EuclideanGeometry.inversion x₀ 1 ⁻¹' {x₀} = {x₀} := by
    ext y
    simp [EuclideanGeometry.inversion_eq_center one_ne_zero]
  rw [rieszKelvin_apply α x₀ ν (measurableSet_singleton x₀), hpre,
    lintegral_singleton, hν, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The Riesz kernel under inversion.** For the inversion of radius `1` centred at `x₀`,
points `x, y ≠ x₀`, and any real exponent `p`,
`‖y - x₀‖ ^ p * ‖x* - y*‖ ^ p = ‖x - x₀‖ ^ (-p) * ‖x - y‖ ^ p` in `ℝ≥0∞`,
where `x*` and `y*` are the images of `x` and `y` (Landkof, (4.5.2), p. 261). -/
theorem eNorm_sub_rpow_mul_eNorm_inversion_sub_inversion_rpow (p : ℝ) {x₀ x y : E}
    (hx : x ≠ x₀) (hy : y ≠ x₀) :
    ‖y - x₀‖ₑ ^ p *
        ‖EuclideanGeometry.inversion x₀ 1 x - EuclideanGeometry.inversion x₀ 1 y‖ₑ ^ p =
      ‖x - x₀‖ₑ ^ (-p) * ‖x - y‖ₑ ^ p := by
  have ha0 : ‖x - x₀‖ₑ ≠ 0 := by simp [eNorm_eq_zero, sub_eq_zero, hx]
  have hb0 : ‖y - x₀‖ₑ ≠ 0 := by simp [eNorm_eq_zero, sub_eq_zero, hy]
  have hmul : ‖y - x₀‖ₑ *
      ‖EuclideanGeometry.inversion x₀ 1 x - EuclideanGeometry.inversion x₀ 1 y‖ₑ =
        ‖x - y‖ₑ * (‖x - x₀‖ₑ)⁻¹ := by
    rw [EuclideanGeometry.eNorm_inversion_sub_inversion hx hy, one_pow, ENNReal.ofReal_one,
      one_mul, div_eq_mul_inv, ENNReal.mul_inv (.inr eNorm_ne_top) (.inl eNorm_ne_top)]
    calc
      ‖y - x₀‖ₑ * (‖x - y‖ₑ * ((‖x - x₀‖ₑ)⁻¹ * (‖y - x₀‖ₑ)⁻¹)) =
          ‖x - y‖ₑ * (‖x - x₀‖ₑ)⁻¹ * (‖y - x₀‖ₑ * (‖y - x₀‖ₑ)⁻¹) := by ac_rfl
      _ = ‖x - y‖ₑ * (‖x - x₀‖ₑ)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hb0 eNorm_ne_top, mul_one]
  have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ p) hmul
  rw [ENNReal.mul_rpow_of_ne_top eNorm_ne_top eNorm_ne_top,
    ENNReal.mul_rpow_of_ne_top eNorm_ne_top (ENNReal.inv_ne_top.2 ha0)] at hpow
  rw [hpow, ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_comm]

/-- **Potentials under the Kelvin transform** (Landkof, (4.5.4), p. 261): if `ν` does not charge
the centre `x₀`, then for `x ≠ x₀` the Riesz potential of the Kelvin transform at the inverse point
`x*` is `‖x - x₀‖ ^ (n - α)` times the potential of `ν` at `x`. -/
theorem rieszPotential_rieszKelvin (α : ℝ) {x₀ : E} {ν : Measure E} (hν : ν {x₀} = 0) {x : E}
    (hx : x ≠ x₀) :
    rieszPotential (rieszKelvin α x₀ ν) α (fun _ : E ↦ (1 : ℝ))
        (EuclideanGeometry.inversion x₀ 1 x) =
      ‖x - x₀‖ₑ ^ ((Module.finrank ℝ E : ℝ) - α) *
        rieszPotential ν α (fun _ : E ↦ (1 : ℝ)) x := by
  have hy : ∀ᵐ y ∂ν, y ≠ x₀ := by simpa [ae_iff] using hν
  simp only [rieszPotential_def, eNorm_one, mul_one]
  rw [lintegral_rieszKelvin α x₀ ν (by fun_prop),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero
      (by simp [eNorm_eq_zero, sub_eq_zero, hx]) eNorm_ne_top)]
  refine lintegral_congr_ae (hy.mono fun y hy ↦ ?_)
  simpa only [neg_sub] using
    eNorm_sub_rpow_mul_eNorm_inversion_sub_inversion_rpow
      (α - Module.finrank ℝ E) hx hy

/-- **The Kelvin transform is involutive** on measures that do not charge its centre. -/
@[simp]
theorem rieszKelvin_rieszKelvin (α : ℝ) (x₀ : E) (ν : Measure E) (hν : ν {x₀} = 0) :
    rieszKelvin α x₀ (rieszKelvin α x₀ ν) = ν := by
  have hy : ∀ᵐ y ∂ν, y ≠ x₀ := by simpa [ae_iff] using hν
  apply Measure.ext_of_lintegral ν
  intro f hf
  rw [lintegral_rieszKelvin α x₀ _ (by fun_prop), lintegral_rieszKelvin α x₀ _ (by fun_prop)]
  refine lintegral_congr_ae (hy.mono fun x hx ↦ ?_)
  simp only [EuclideanGeometry.inversion_inversion _ one_ne_zero]
  have ha0 : ‖x - x₀‖ₑ ≠ 0 := by simp [eNorm_eq_zero, sub_eq_zero, hx]
  rw [EuclideanGeometry.eNorm_inversion_sub_center hx, one_pow, ENNReal.ofReal_one, one_div,
    ENNReal.inv_rpow, ← mul_assoc, ENNReal.mul_inv_cancel]
  · rw [one_mul]
  · simp [ENNReal.rpow_eq_zero_iff, ha0, eNorm_ne_top]
  · exact ENNReal.rpow_ne_top_of_ne_zero ha0 eNorm_ne_top

/-- **The mass of a ball about the centre** under the Kelvin transform is the integral of the kernel
outside the inverse ball: if `ν {x₀} = 0` and `R > 0`, then
`ν* (B(x₀, R)) = ∫_{‖x - x₀‖ > R⁻¹} ‖x - x₀‖ ^ (α - n) dν(x)`. -/
theorem rieszKelvin_apply_ball (α : ℝ) {x₀ : E} {ν : Measure E} (hν : ν {x₀} = 0) {R : ℝ}
    (hR : 0 < R) :
    rieszKelvin α x₀ ν (Metric.ball x₀ R) =
      ∫⁻ x in {x | R⁻¹ < ‖x - x₀‖}, ‖x - x₀‖ₑ ^ (α - Module.finrank ℝ E) ∂ν := by
  have hy : ∀ᵐ y ∂ν, y ≠ x₀ := by simpa [ae_iff] using hν
  rw [rieszKelvin_apply α x₀ ν Metric.isOpen_ball.measurableSet]
  refine setLIntegral_congr (Filter.eventuallyEqSet_iff.2 (hy.mono fun x hx ↦ ?_))
  have hx' : 0 < dist x x₀ := dist_pos.2 hx
  rw [Set.mem_preimage, Metric.mem_ball, EuclideanGeometry.dist_inversion_center, one_pow,
    one_div, inv_lt_comm₀ hx' hR, Set.mem_ofPred_eq, dist_eq_norm]

/-- **Local finiteness of the Kelvin transform** (Landkof, (4.5.2), p. 261). If `ν` is locally
finite and does not charge the centre, then its Kelvin transform of order `α` is locally finite if
and only if `ν` is `α`-tempered. -/
theorem isLocallyFiniteMeasure_rieszKelvin_iff [ProperSpace E] {α : ℝ} {x₀ : E} {ν : Measure E}
    [IsLocallyFiniteMeasure ν] (hν : ν {x₀} = 0) :
    IsLocallyFiniteMeasure (rieszKelvin α x₀ ν) ↔ IsRieszTempered α ν := by
  constructor <;> intro h
  · rw [isRieszTempered_iff_setLIntegral_eNorm_sub_rpow_lt_top x₀ (inv_pos.2 one_pos),
      ← rieszKelvin_apply_ball α hν one_pos]
    exact measure_ball_lt_top
  · refine ⟨fun z ↦ ?_⟩
    have hR : 0 < dist z x₀ + 1 := by positivity
    refine ⟨Metric.ball x₀ (dist z x₀ + 1), Metric.isOpen_ball.mem_nhds (by simp), ?_⟩
    rw [rieszKelvin_apply_ball α hν hR]
    exact (isRieszTempered_iff_setLIntegral_eNorm_sub_rpow_lt_top x₀ (inv_pos.2 hR)).1 h

end Real

namespace TauCeti

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {α : ℝ} {x₀ : E} {ν : Measure E}

/-- **The Kelvin transform preserves temperedness** (Landkof, Chapter IV, §5, p. 261). If `ν` is
locally finite, `α`-tempered and does not charge the centre, then its Kelvin transform of order `α`
is `α`-tempered. -/
theorem IsRieszTempered.rieszKelvin [IsLocallyFiniteMeasure ν] (h : IsRieszTempered α ν)
    (hν : ν {x₀} = 0) : IsRieszTempered α (Real.rieszKelvin α x₀ ν) := by
  have := (Real.isLocallyFiniteMeasure_rieszKelvin_iff hν).2 h
  rw [← Real.isLocallyFiniteMeasure_rieszKelvin_iff (Real.rieszKelvin_apply_singleton α x₀ ν hν),
    Real.rieszKelvin_rieszKelvin α x₀ ν hν]
  infer_instance

end TauCeti
