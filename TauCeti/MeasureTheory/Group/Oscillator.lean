/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Topology.Algebra.Group.Oscillator
import TauCeti.MeasureTheory.Integral.Circle.LIntegral
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.Lebesgue.Shear
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Haar measure of the oscillator group

In the coordinates `(w, α, δ)` of the oscillator group `TauCeti.Oscillator`, left and right
translations are skew products: they translate the angle `α`, move the displacement `w ∈ ℂ` by a
fixed rotation followed by a translation that may depend on `α`, and translate the central
coordinate `δ` by an amount that may depend on `w` and `α`. So they preserve Lebesgue measure
`dw dα dδ`, and the oscillator group is unimodular. With `w = 2r e^{iϑ}` the measure is
`4 r dr dϑ dα dδ`.

The construction follows `TauCeti.MeasureTheory.Group.Heisenberg.Basic`.

## Main definitions

* The instance `MeasureSpace Oscillator`: Lebesgue measure in the coordinates `(w, α, δ)`.

## Main results

* `TauCeti.Oscillator.measurePreserving_homeomorphProd`: the coordinates identify this measure with
  Lebesgue measure on `ℂ × ℝ × ℝ`; `TauCeti.Oscillator.measurePreserving_homeomorphProd_symm` is
  the same for the inverse coordinates.
* The instances `IsHaarMeasure` and `IsMulRightInvariant` for this measure.
* `TauCeti.Oscillator.lintegral_eq_lintegral_polar`: integration in the coordinates
  `(r, ϑ, α, δ)` with `w = 2r e^{iϑ}`.

## References

* A. U. Klimyk and N. Ya. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  A. A. Kirillov (ed.), *Representation Theory and Noncommutative Harmonic Analysis II*,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, Part II, Chapter 1, §1.6, p. 160.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace TauCeti.Oscillator

/-- The Borel measurable structure of the oscillator group. -/
noncomputable instance : MeasurableSpace Oscillator := borel Oscillator

instance : BorelSpace Oscillator := ⟨rfl⟩

/-- **Lebesgue measure** `dw dα dδ` on the oscillator group. -/
noncomputable instance : MeasureSpace Oscillator :=
  ⟨Measure.map homeomorphProd.symm volume⟩

/-- The measure of the oscillator group is the image of Lebesgue measure on `ℂ × ℝ × ℝ`. -/
theorem volume_eq : (volume : Measure Oscillator) = Measure.map homeomorphProd.symm volume := (rfl)

/-- The coordinates `(w, α, δ)` identify the measure of the oscillator group with Lebesgue
measure. -/
theorem measurePreserving_homeomorphProd : MeasurePreserving homeomorphProd := by
  refine ⟨homeomorphProd.continuous.measurable, ?_⟩
  rw [volume_eq, Measure.map_map homeomorphProd.continuous.measurable
    homeomorphProd.symm.continuous.measurable, homeomorphProd.self_comp_symm, Measure.map_id]

/-- The inverse coordinates carry Lebesgue measure to the measure of the oscillator group. -/
theorem measurePreserving_homeomorphProd_symm : MeasurePreserving homeomorphProd.symm :=
  ⟨homeomorphProd.symm.continuous.measurable, volume_eq.symm⟩

/-- Left translations preserve Lebesgue measure on the oscillator group. -/
instance : (volume : Measure Oscillator).IsMulLeftInvariant := by
  refine ⟨fun g ↦ (MeasurePreserving.of_semiconj measurePreserving_homeomorphProd_symm
    (measurePreserving_prod3_rotation_shear (Circle.exp (-g.angle)) g.angle
    (c := fun _ ↦ g.w) measurable_const
    (s := fun w _ ↦ g.delta - (conj g.w * ((Circle.exp (-g.angle) : ℂ) * w)).im / 4)
    (Continuous.measurable (by fun_prop))) (fun p ↦ ?_) (measurable_const_mul g)).map_eq⟩
  simp only [homeomorphProd_symm_apply]
  ext1
  · simp only [mul_w, add_comm]
  · simp only [mul_angle, add_comm]
  · simp only [mul_delta]
    ring

/-- Right translations preserve Lebesgue measure on the oscillator group: it is unimodular. -/
instance : (volume : Measure Oscillator).IsMulRightInvariant := by
  refine ⟨fun g ↦ (MeasurePreserving.of_semiconj measurePreserving_homeomorphProd_symm
    (measurePreserving_prod3_rotation_shear 1 g.angle
    (c := fun a ↦ (Circle.exp (-a) : ℂ) * g.w) (Continuous.measurable (by fun_prop))
    (s := fun w a ↦ g.delta - (conj w * ((Circle.exp (-a) : ℂ) * g.w)).im / 4)
    (Continuous.measurable (by fun_prop))) (fun p ↦ ?_) (measurable_mul_const g)).map_eq⟩
  simp only [homeomorphProd_symm_apply, Circle.coe_one, one_mul]
  ext1
  · simp only [mul_w]
  · simp only [mul_angle]
  · simp only [mul_delta]
    ring

/-- Lebesgue measure is a Haar measure on the oscillator group. -/
instance : (volume : Measure Oscillator).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := by
    rw [volume_eq]
    exact Measure.IsFiniteMeasureOnCompacts.map _ _
  toIsOpenPosMeasure := by
    rw [volume_eq]
    exact homeomorphProd.symm.continuous.isOpenPosMeasure_map homeomorphProd.symm.surjective

private theorem lintegral_polar_of_measurable {f : Oscillator → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g = 4 * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ α : ℝ, ∫⁻ δ : ℝ,
      ENNReal.ofReal r * f ⟨2 * r * Complex.exp (θ * Complex.I), α, δ⟩ := by
  -- integrate out `α` and `δ`
  let F : ℂ → ℝ≥0∞ := fun w ↦ ∫⁻ α : ℝ, ∫⁻ δ : ℝ, f ⟨w, α, δ⟩
  have hf' : Measurable fun p : ℂ × ℝ × ℝ ↦ f ⟨p.1, p.2.1, p.2.2⟩ := by
    simpa only [Function.comp_def, homeomorphProd_symm_apply] using
      hf.comp homeomorphProd.symm.continuous.measurable
  have hF' : Measurable fun p : ℂ × ℝ ↦ ∫⁻ δ : ℝ, f ⟨p.1, p.2, δ⟩ :=
    (hf'.comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  have hF : Measurable F := hF'.lintegral_prod_right'
  have hfF : ∫⁻ g, f g = ∫⁻ w, F w := by
    rw [volume_eq, lintegral_map hf homeomorphProd.symm.continuous.measurable]
    simp only [homeomorphProd_symm_apply]
    exact Measure.lintegral_prod_three volume volume volume hf'
  -- substitute `w = 2v`
  have hscale : ∫⁻ w, F w = 4 * ∫⁻ v : ℂ, F ((2 : ℝ) • v) := by
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
    rw [Measure.lintegral_comp_smul volume F two_ne_zero, Complex.finrank_real_complex, h4,
      ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hpolar := lintegral_circleLIntegral_eq_lintegral (hF.comp (measurable_const_smul (2 : ℝ))) 0
  simp only [Function.comp_apply] at hpolar
  rw [hfF, hscale, ← hpolar]
  refine congrArg (4 * ·) (lintegral_congr fun r ↦ ?_)
  rw [circleLIntegral_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ ↦ ?_
  have hp : (2 : ℝ) • circleMap 0 r θ = 2 * r * Complex.exp (θ * Complex.I) := by
    rw [circleMap, zero_add, Complex.real_smul, Complex.ofReal_ofNat, mul_assoc]
  rw [Function.comp_apply, hp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun α ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- **The Haar measure of the oscillator group in polar coordinates**: with `w = 2r e^{iϑ}`,
`r > 0` and `-π < ϑ < π`, it is `4 r dr dϑ dα dδ`. -/
theorem lintegral_eq_lintegral_polar {f : Oscillator → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ g, f g = 4 * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ α : ℝ, ∫⁻ δ : ℝ,
      ENNReal.ofReal r * f ⟨2 * r * Complex.exp (θ * Complex.I), α, δ⟩ := by
  -- Bound the iterated integral pointwise to avoid choosing representatives on each fibre.
  let P (g : Oscillator → ℝ≥0∞) := 4 * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
    ∫⁻ α : ℝ, ∫⁻ δ : ℝ, ENNReal.ofReal r * g ⟨2 * r * Complex.exp (θ * Complex.I), α, δ⟩
  have hP : Monotone P := fun _ _ h ↦
    mul_le_mul_right (lintegral_mono fun _ ↦ lintegral_mono fun _ ↦
      lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ mul_le_mul_right (h _) _) _
  obtain ⟨g, hg, hgf, heq⟩ := exists_measurable_le_lintegral_eq volume f
  refine le_antisymm (heq.trans (lintegral_polar_of_measurable hg) |>.le.trans (hP hgf)) ?_
  obtain ⟨k, hk, hfk, hfk'⟩ := hf.exists_measurable_ge_ae_eq_of_ae_le Filter.EventuallyLE.rfl
    measurable_const fun _ ↦ le_top
  exact (hP hfk).trans ((lintegral_polar_of_measurable hk).symm.trans
    (lintegral_congr_ae hfk'.symm)).le

end TauCeti.Oscillator
