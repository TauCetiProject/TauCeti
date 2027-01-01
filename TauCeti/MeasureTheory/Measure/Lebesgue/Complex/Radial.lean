/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.RepresentationTheory.Compact.Haar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.MeasureTheory.Measure.Haar.ComplexRotation
import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Rotation-invariant measures on the complex plane

An s-finite measure on `ℂ` that is invariant under multiplication by every unit complex number is
determined by its image under the norm. If its image under `z ↦ ‖z‖ ^ 2` has a density `g` with
respect to Lebesgue measure on the line, then the measure itself has the density
`z ↦ g (‖z‖ ^ 2) / π` with respect to planar Lebesgue measure. This is because `z ↦ ‖z‖ ^ 2` maps
planar Lebesgue measure to `π` times Lebesgue measure on the half-line `[0, ∞)`.

## Main results

* `MeasureTheory.Measure.lintegral_eq_lintegral_lintegral_circle`: integration against a
  rotation-invariant measure is integration of the circle averages.
* `MeasureTheory.Measure.ext_of_map_norm_eq`: two rotation-invariant measures with the same image
  under the norm agree.
* `MeasureTheory.Measure.eq_withDensity_of_map_norm_sq_eq`: the planar density of a
  rotation-invariant measure from the density of the image under `z ↦ ‖z‖ ^ 2`.

## References

* B. Braams, `lean-SFVK`, <https://github.com/bjbraams/lean-SFVK>, `SFVK/Spheres/Unitary.lean`,
  from which the averaging over the circle is adapted.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {μ ν : Measure ℂ}

/-- The average of a measurable function over the circle of radius `t` is measurable in `t`. -/
private theorem measurable_lintegral_circle {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun t : ℝ ↦ ∫⁻ u : Circle, f (u * (t : ℂ)) ∂TauCeti.haarProb Circle :=
  Measurable.lintegral_prod_right (by fun_prop)

/-- The averaging formula `lintegral_eq_lintegral_lintegral_circle` for a measurable function. -/
private theorem lintegral_eq_lintegral_lintegral_circle_of_measurable [SFinite μ]
    (hμ : ∀ u : Circle, μ.map (fun z ↦ (u : ℂ) * z) = μ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂μ = ∫⁻ z, ∫⁻ u : Circle, f (u * (‖z‖ : ℂ)) ∂TauCeti.haarProb Circle ∂μ := by
  have hinv (u : Circle) : ∫⁻ z, f (u * z) ∂μ = ∫⁻ z, f z ∂μ := by
    rw [← lintegral_map hf (by fun_prop), hμ]
  calc ∫⁻ z, f z ∂μ
    _ = ∫⁻ u : Circle, ∫⁻ z, f (u * z) ∂μ ∂TauCeti.haarProb Circle := by simp [hinv]
    _ = ∫⁻ z, ∫⁻ u : Circle, f (u * z) ∂TauCeti.haarProb Circle ∂μ :=
      lintegral_lintegral_swap (by fun_prop)
    _ = _ := lintegral_congr fun z ↦ by
      -- `z = c ‖z‖` for the unit number `c = exp (i arg z)`, which the Haar measure absorbs
      have hz : (Circle.exp z.arg : ℂ) * (‖z‖ : ℂ) = z := by
        rw [Circle.coe_exp, mul_comm, Complex.norm_mul_exp_arg_mul_I]
      rw [← lintegral_mul_right_eq_self (fun u : Circle ↦ f (u * (‖z‖ : ℂ))) (Circle.exp z.arg)]
      simp only [Circle.coe_mul, mul_assoc, hz]

/-- If an s-finite measure `μ` on `ℂ` is invariant under multiplication by unit complex numbers,
then for every `μ`-almost everywhere measurable `f : ℂ → [0, ∞]` the lower Lebesgue integral of
`f` against `μ` equals that of its circle averages
`z ↦ ∫⁻ f(u ‖z‖) du`, where `du` is the Haar probability measure of the unit circle. -/
theorem lintegral_eq_lintegral_lintegral_circle [SFinite μ]
    (hμ : ∀ u : Circle, μ.map (fun z ↦ (u : ℂ) * z) = μ) {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ z, f z ∂μ = ∫⁻ z, ∫⁻ u : Circle, f (u * (‖z‖ : ℂ)) ∂TauCeti.haarProb Circle ∂μ := by
  rw [lintegral_congr_ae hf.ae_eq_mk,
    lintegral_eq_lintegral_lintegral_circle_of_measurable hμ hf.measurable_mk]
  -- `f` and its measurable version agree outside a measurable null set `N`, and by the formula for
  -- the indicator function of `N` almost every circle meets `N` in a null set
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hf.ae_eq_mk)
  have hI : Measurable (N.indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator hNm
  have hN1 := lintegral_eq_lintegral_lintegral_circle_of_measurable hμ hI
  rw [lintegral_indicator_one hNm, hN0] at hN1
  replace hN1 := (lintegral_eq_zero_iff
    ((measurable_lintegral_circle hI).comp measurable_norm)).1 hN1.symm
  refine lintegral_congr_ae (hN1.mono fun z hz ↦ lintegral_congr_ae ?_)
  filter_upwards [(lintegral_eq_zero_iff (hI.comp (by fun_prop))).1 hz] with u hu
  by_contra h
  have hmem : (u : ℂ) * (‖z‖ : ℂ) ∈ N := hN fun h' ↦ h h'.symm
  simp [indicator_of_mem hmem] at hu

/-- **Rotation-invariant measures on `ℂ` are determined by the norm.** Two s-finite measures on `ℂ`
that are invariant under multiplication by unit complex numbers and have the same image under
`z ↦ ‖z‖` are equal. -/
theorem ext_of_map_norm_eq [SFinite μ] [SFinite ν]
    (hμ : ∀ u : Circle, μ.map (fun z ↦ (u : ℂ) * z) = μ)
    (hν : ∀ u : Circle, ν.map (fun z ↦ (u : ℂ) * z) = ν)
    (h : μ.map (fun z ↦ ‖z‖) = ν.map (fun z ↦ ‖z‖)) : μ = ν := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have hm := measurable_lintegral_circle hf
  rw [lintegral_eq_lintegral_lintegral_circle hμ hf.aemeasurable,
    lintegral_eq_lintegral_lintegral_circle hν hf.aemeasurable,
    ← lintegral_map hm measurable_norm, h, lintegral_map hm measurable_norm]

/-- **Planar density of a rotation-invariant measure.** Let `μ` be an s-finite measure on `ℂ`,
invariant under multiplication by unit complex numbers, whose image under `z ↦ ‖z‖ ^ 2` has density
`g` with respect to Lebesgue measure on the line; `g` need not be measurable. Then `μ` has density
`z ↦ g (‖z‖ ^ 2) / π` with respect to planar Lebesgue measure. -/
theorem eq_withDensity_of_map_norm_sq_eq [SFinite μ]
    (hμ : ∀ u : Circle, μ.map (fun z ↦ (u : ℂ) * z) = μ) {g : ℝ → ℝ≥0∞}
    (h : μ.map (fun z ↦ ‖z‖ ^ 2) = volume.withDensity g) :
    μ = volume.withDensity fun z ↦ (ENNReal.ofReal Real.pi)⁻¹ * g (‖z‖ ^ 2) := by
  let G : ℝ → ℝ≥0∞ := (ENNReal.ofReal Real.pi)⁻¹ • g
  have hsq : Measurable fun z : ℂ ↦ ‖z‖ ^ 2 := by fun_prop
  -- `μ` and the measure on the right have the same image under `z ↦ ‖z‖ ^ 2`
  have hπ : ENNReal.ofReal Real.pi ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have hmap : (volume.withDensity fun z : ℂ ↦ G (‖z‖ ^ 2)).map (fun z ↦ ‖z‖ ^ 2) =
      μ.map (fun z ↦ ‖z‖ ^ 2) := by
    have hpos : (μ.map (fun z ↦ ‖z‖ ^ 2)).restrict (Ici 0) = μ.map (fun z ↦ ‖z‖ ^ 2) :=
      restrict_eq_self_of_ae_mem <|
        (ae_map_iff hsq.aemeasurable measurableSet_Ici).2 (.of_forall fun z ↦ sq_nonneg ‖z‖)
    rw [map_withDensity_comp_of_standardBorelSpace hsq.aemeasurable, Complex.map_norm_sq_volume,
      withDensity_smul_measure, withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hπ),
      smul_smul, ENNReal.mul_inv_cancel hπ ENNReal.ofReal_ne_top, one_smul, ← hpos, h,
      restrict_withDensity measurableSet_Ici]
  have hG : (fun z : ℂ ↦ (ENNReal.ofReal Real.pi)⁻¹ * g (‖z‖ ^ 2)) = fun z ↦ G (‖z‖ ^ 2) :=
    funext fun z ↦ by simp only [G, Pi.smul_apply, smul_eq_mul]
  rw [hG]
  refine ext_of_map_norm_eq hμ (fun u ↦ ?_) ?_
  · have hrot := (volume : Measure ℂ).measurePreserving_smul_of_norm_eq_one (Circle.norm_coe u)
    have h1 := map_withDensity_comp_of_standardBorelSpace (μ := (volume : Measure ℂ))
      (p := fun z ↦ (u : ℂ) * z) (by fun_prop) fun z ↦ G (‖z‖ ^ 2)
    simp only [norm_mul, Circle.norm_coe, one_mul] at h1
    simp only [smul_eq_mul] at hrot
    rw [h1, hrot.map_eq]
  · -- the norm is the square root of its square
    have h1 := congrArg (Measure.map Real.sqrt) hmap.symm
    rw [Measure.map_map (by fun_prop) hsq, Measure.map_map (by fun_prop) hsq] at h1
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h1

end MeasureTheory.Measure
