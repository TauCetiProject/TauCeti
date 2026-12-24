/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Topology.Algebra.Group.Oscillator
import TauCeti.MeasureTheory.Measure.Lebesgue.Shear
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Haar measure of the oscillator group

In the coordinates `(w, α, δ)` of the oscillator group `TauCeti.Oscillator`, left and right
translations are skew products: they translate the angle `α`, rotate and translate the displacement
`w ∈ ℂ` by amounts that depend on `α`, and translate the central coordinate `δ` by an amount that
depends on `w` and `α`. So they preserve Lebesgue measure `dw dα dδ`, and the oscillator group is
unimodular. With `w = 2r e^{iϑ}` the measure is `4 r dr dϑ dα dδ`.

The construction follows `TauCeti.MeasureTheory.Group.Heisenberg.Basic`.

## Main definitions

* The instance `MeasureSpace Oscillator`: Lebesgue measure in the coordinates `(w, α, δ)`.

## Main results

* `TauCeti.Oscillator.measurePreserving_homeomorphProd`: the coordinates identify this measure with
  Lebesgue measure on `ℂ × ℝ × ℝ`.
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

/-- A self-map of the oscillator group preserves the measure if it does so in coordinates. -/
private theorem map_volume_eq_of_comp {T : Oscillator → Oscillator} {F : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ}
    (hF : MeasurePreserving F) (h : ∀ g, homeomorphProd (T g) = F (homeomorphProd g)) :
    Measure.map T volume = volume := by
  have hT : T = homeomorphProd.symm ∘ F ∘ homeomorphProd := by
    funext g
    rw [Function.comp_apply, Function.comp_apply, ← h, Homeomorph.symm_apply_apply]
  have hsymm : MeasurePreserving homeomorphProd.symm :=
    ⟨homeomorphProd.symm.continuous.measurable, volume_eq.symm⟩
  rw [hT]
  exact (hsymm.comp (hF.comp measurePreserving_homeomorphProd)).map_eq

/-- Left translations preserve Lebesgue measure on the oscillator group. -/
instance : (volume : Measure Oscillator).IsMulLeftInvariant := by
  refine ⟨fun g ↦ map_volume_eq_of_comp
    (measurePreserving_prod3_rotation_shear (Circle.exp (-g.angle)) g.angle
    (c := fun _ ↦ g.w) measurable_const
    (s := fun w _ ↦ g.delta - (conj g.w * ((Circle.exp (-g.angle) : ℂ) * w)).im / 4)
    (Continuous.measurable (by fun_prop))) fun h ↦ ?_⟩
  simp only [homeomorphProd_apply, mul_w, mul_angle, mul_delta, Prod.mk.injEq]
  exact ⟨add_comm _ _, add_comm _ _, by ring⟩

/-- Right translations preserve Lebesgue measure on the oscillator group: it is unimodular. -/
instance : (volume : Measure Oscillator).IsMulRightInvariant := by
  refine ⟨fun g ↦ map_volume_eq_of_comp
    (measurePreserving_prod3_rotation_shear 1 g.angle
    (c := fun a ↦ (Circle.exp (-a) : ℂ) * g.w) (Continuous.measurable (by fun_prop))
    (s := fun w a ↦ g.delta - (conj w * ((Circle.exp (-a) : ℂ) * g.w)).im / 4)
    (Continuous.measurable (by fun_prop))) fun h ↦ ?_⟩
  simp only [homeomorphProd_apply, mul_w, mul_angle, mul_delta, Circle.coe_one, one_mul,
    Prod.mk.injEq, true_and]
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
    rw [Measure.volume_eq_prod, lintegral_prod _ hf'.aemeasurable]
    exact lintegral_congr fun w ↦
      lintegral_prod _ (hf'.comp measurable_prodMk_left).aemeasurable
  -- substitute `w = 2v`
  have hscale : ∫⁻ w, F w = 4 * ∫⁻ v : ℂ, F ((2 : ℝ) • v) := by
    rw [← lintegral_map hF (measurable_const_smul (2 : ℝ)),
      Measure.map_addHaar_smul volume two_ne_zero, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
    have : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
    rw [Complex.finrank_real_complex, this, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hfF, hscale, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, setLIntegral_prod]
  · refine congrArg (4 * ·) (lintegral_congr fun r ↦ lintegral_congr fun θ ↦ ?_)
    have hp : (2 : ℝ) • Complex.polarCoord.symm (r, θ) = 2 * r * Complex.exp (θ * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.real_smul]
      push_cast
      ring
    rw [hp, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun α ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  · refine Measurable.aemeasurable ?_
    simp only [Complex.polarCoord_symm_apply]
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul
      (hF.comp (Continuous.measurable (by fun_prop)))

/-- **The Haar measure of the oscillator group in polar coordinates**: with `w = 2r e^{iϑ}`,
`r > 0` and `-π < ϑ < π`, it is `4 r dr dϑ dα dδ`. -/
theorem lintegral_eq_lintegral_polar {f : Oscillator → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ g, f g = 4 * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ α : ℝ, ∫⁻ δ : ℝ,
      ENNReal.ofReal r * f ⟨2 * r * Complex.exp (θ * Complex.I), α, δ⟩ := by
  classical
  -- Bound the iterated integral pointwise to avoid choosing representatives on each fibre.
  let P (g : Oscillator → ℝ≥0∞) := 4 * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
    ∫⁻ α : ℝ, ∫⁻ δ : ℝ, ENNReal.ofReal r * g ⟨2 * r * Complex.exp (θ * Complex.I), α, δ⟩
  have hP : Monotone P := fun _ _ h ↦
    mul_le_mul_right (lintegral_mono fun _ ↦ lintegral_mono fun _ ↦
      lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ mul_le_mul_right (h _) _) _
  obtain ⟨g, hg, hgf, heq⟩ := exists_measurable_le_lintegral_eq volume f
  refine le_antisymm (heq.trans (lintegral_polar_of_measurable hg) |>.le.trans (hP hgf)) ?_
  obtain ⟨s, hs, hsm, he⟩ := Filter.Eventually.exists_measurable_mem hf.ae_eq_mk
  let k := s.piecewise (hf.mk f) (fun _ ↦ ⊤)
  have hk : Measurable k := hf.measurable_mk.piecewise hsm measurable_const
  have hfk : f ≤ k := by
    intro x
    by_cases hx : x ∈ s
    · simp [k, hx, he x hx]
    · simp [k, hx]
  refine (hP hfk).trans ((lintegral_polar_of_measurable hk).symm.le.trans ?_)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hs] with x hx
  simp [k, hx, he x hx]

end TauCeti.Oscillator
