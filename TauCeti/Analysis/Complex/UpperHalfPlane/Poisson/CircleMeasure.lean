/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.Analysis.Complex.Herglotz.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
import TauCeti.Analysis.Complex.Pick.Nevanlinna
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Cayley

/-!
# The circle measure of a positive harmonic function on the upper half-plane

A positive harmonic function on the upper half-plane is `β Im z + P[μ](z)` for a mass `β ≥ 0` and a
Poisson-finite measure `μ` on the real line. This file transports the pair `(β, μ)` to the finite
measure `C_*(dμ / (π (1 + x²))) + β δ₁` on the circle (`TauCeti.IsPoissonFinite.toCircle`), where
`C(x) = (x - i) / (x + i)` is the boundary Cayley map. Its Herglotz transform has real part
`β Im z + P[μ](z)` in the coordinate `z` with `w = (z - i) / (z + i)`, so pointwise convergence of
the harmonic functions gives weak convergence of the circle measures.

## Main results

* `TauCeti.IsPoissonFinite.toCircle`: the circle measure of `(β, μ)`.
* `TauCeti.IsPoissonFinite.re_herglotzTransform_toCircle`: the real part of its Herglotz transform.
* `TauCeti.IsPoissonFinite.eq_re_add_I_mul_herglotzTransform_toCircle`: a holomorphic function with
  imaginary part `β Im z + P[μ](z)`, as a Herglotz transform.
* `TauCeti.IsPoissonFinite.tendsto_toCircle`: weak convergence of circle measures from pointwise
  convergence of the harmonic functions.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {μ : Measure ℝ} {β : ℝ≥0}

/-- **The circle measure of a Poisson-finite measure** `μ` on the real line and a mass `β ≥ 0` at
infinity: the finite measure `C_*(dμ / (π (1 + x²))) + β δ₁` on the circle, where `C` is the
boundary Cayley map `x ↦ (x - i) / (x + i)`, whose range is the circle without the point `1`. The
circle being compact, this turns questions about the pair `(β, μ)` into questions about finite
measures on a compact space. -/
def IsPoissonFinite.toCircle (hμ : IsPoissonFinite μ) (β : ℝ≥0) : FiniteMeasure Circle :=
  ⟨(μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
      (β : ℝ≥0∞) • Measure.dirac 1, by
    have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹) := by
      refine isFiniteMeasure_withDensity ?_
      simp_rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
      rw [lintegral_const_mul _ (by fun_prop)]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((isPoissonFinite_iff_lintegral_lt_top μ).1 hμ)).ne
    have : IsFiniteMeasure ((β : ℝ≥0∞) • Measure.dirac (1 : Circle)) :=
      Measure.smul_finite _ ENNReal.coe_ne_top
    infer_instance⟩

/-- The defining formula of `TauCeti.IsPoissonFinite.toCircle`. -/
theorem IsPoissonFinite.coe_toCircle (hμ : IsPoissonFinite μ) (β : ℝ≥0) :
    (hμ.toCircle β : Measure Circle) =
      (μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
        (β : ℝ≥0∞) • Measure.dirac 1 := (rfl)

/-- The atom of the circle measure at `1`, the image of the point at infinity, is `β`. -/
theorem IsPoissonFinite.toCircle_singleton_one (hμ : IsPoissonFinite μ) (β : ℝ≥0) :
    (hμ.toCircle β : Measure Circle) {1} = β := by
  simp [hμ.coe_toCircle, Measure.map_boundaryCayley_apply_one]

/-- Integration of a continuous function against the circle measure of `(β, μ)`. -/
theorem IsPoissonFinite.integral_toCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hμ : IsPoissonFinite μ) (β : ℝ≥0) {g : Circle → E} (hg : Continuous g) :
    ∫ ζ, g ζ ∂(hμ.toCircle β : Measure Circle) =
      ∫ x, (π * (1 + x ^ 2))⁻¹ • g (boundaryCayley x) ∂μ + (β : ℝ) • g 1 := by
  have hgi (ν : Measure Circle) [IsFiniteMeasure ν] : Integrable g ν :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  have hfin : IsFiniteMeasure ((μ.withDensity fun x ↦
      ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley +
        (β : ℝ≥0∞) • Measure.dirac (1 : Circle)) := by
    rw [← hμ.coe_toCircle]
    infer_instance
  have hf1 := isFiniteMeasure_of_le _ (Measure.le_add_right (le_refl
    ((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).map boundaryCayley))
      (ν' := (β : ℝ≥0∞) • Measure.dirac (1 : Circle)))
  have hf2 : IsFiniteMeasure ((β : ℝ≥0∞) • Measure.dirac (1 : Circle)) :=
    Measure.smul_finite _ ENNReal.coe_ne_top
  rw [hμ.coe_toCircle, integral_add_measure (hgi _) (hgi _), integral_smul_measure,
    integral_dirac, ENNReal.coe_toReal, integral_map (by fun_prop) hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (show 0 ≤ (π * (1 + x ^ 2))⁻¹ by positivity)]

/-- **The real part of the Herglotz transform of the circle measure** of `(β, μ)` is, in the
coordinate `z` of the upper half-plane, the positive harmonic function `β Im z + P[μ](z)`. -/
theorem IsPoissonFinite.re_herglotzTransform_toCircle (hμ : IsPoissonFinite μ) (β : ℝ≥0) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    ((hμ.toCircle β : Measure Circle).herglotzTransform ((z - I) / (z + I))).re =
      β * z.im + upperHalfPlanePoissonIntegral μ z := by
  have hd : ((μ.withDensity fun x ↦ ENNReal.ofReal (π * (1 + x ^ 2))⁻¹).withDensity
      fun x ↦ ENNReal.ofReal (1 + x ^ 2)) = ENNReal.ofReal π⁻¹ • μ := by
    rw [← withDensity_mul _ (by fun_prop) (by fun_prop), ← withDensity_const]
    congr 1
    ext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have h := (hμ.toCircle β : Measure Circle).im_I_mul_herglotzTransform_cayley_eq hz
  rwa [I_mul_im, measureReal_def, hμ.toCircle_singleton_one, hμ.coe_toCircle,
    Measure.cayleyPushforward_map_boundaryCayley_add_smul_dirac, hd,
    upperHalfPlanePoissonIntegral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    mul_inv_cancel_left₀ Real.pi_ne_zero, ← hμ.coe_toCircle, ENNReal.coe_toReal] at h

/-- The total mass of the circle measure of `(β, μ)` is the value `β + P[μ](i)` at `i` of the
positive harmonic function `β Im z + P[μ](z)`. -/
theorem IsPoissonFinite.coe_mass_toCircle (hμ : IsPoissonFinite μ) (β : ℝ≥0) :
    ((hμ.toCircle β).mass : ℝ) = β + upperHalfPlanePoissonIntegral μ I := by
  have h := hμ.re_herglotzTransform_toCircle β (z := I) (by simp)
  rw [sub_self, zero_div, Measure.herglotzTransform_zero, ofReal_re, I_im, mul_one] at h
  exact h

/-- **The Herglotz representation in half-plane coordinates**: a holomorphic function `F` on the
upper half-plane with imaginary part `β Im z + P[μ](z)` is
`F(z) = Re F(i) + i H((z - i) / (z + i))`, with `H` the Herglotz transform of the circle measure of
`(β, μ)`. -/
theorem IsPoissonFinite.eq_re_add_I_mul_herglotzTransform_toCircle (hμ : IsPoissonFinite μ)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, (F z).im = β * z.im + upperHalfPlanePoissonIntegral μ z)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    F z = (F I).re +
      I * (hμ.toCircle β : Measure Circle).herglotzTransform ((z - I) / (z + I)) := by
  set H := fun z ↦ I * (hμ.toCircle β : Measure Circle).herglotzTransform ((z - I) / (z + I))
  have hU := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hH : DifferentiableOn ℂ H upperHalfPlaneSet :=
    ((Measure.differentiableOn_herglotzTransform _).comp
      (differentiableOn_sub_I_div_add_I.mono fun w hw ↦ add_I_ne_zero_of_im_nonneg (le_of_lt hw))
      bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo).const_mul I
  obtain ⟨c, hc⟩ := ((hF.sub hH).analyticOnNhd hU).eq_const_of_im_eq_const (c₀ := 0)
    (fun w hw ↦ by simp [H, him w hw, hμ.re_herglotzTransform_toCircle β hw]) hU
    ((convex_halfSpace_im_gt 0).isConnected ⟨I, hI⟩)
  have hHI : (H I).re = 0 := by simp [H, Measure.herglotzTransform_zero]
  have h0 : F I - H I = (F I).re := by
    refine Complex.ext (by simp [hHI]) ?_
    rw [sub_im, him I hI, I_mul_im, hμ.re_herglotzTransform_toCircle β hI]
    simp
  have h1 : F z - H z = F I - H I := (hc z hz).trans (hc I hI).symm
  rw [← h0, ← h1, sub_add_cancel]

/-- **Weak convergence from convergence of the harmonic functions**: if
`βᵢ Im z + P[μᵢ](z) → β Im z + P[μ](z)` at every point of the upper half-plane, then the circle
measures of `(βᵢ, μᵢ)` converge weakly to that of `(β, μ)`. Mass of the `μᵢ` escaping to infinity is
collected by the atom at `1`. -/
theorem IsPoissonFinite.tendsto_toCircle {ι : Type*} {l : Filter ι} {μs : ι → Measure ℝ}
    {βs : ι → ℝ≥0} (hμs : ∀ i, IsPoissonFinite (μs i)) (hμ : IsPoissonFinite μ)
    (h : ∀ z ∈ upperHalfPlaneSet,
      Tendsto (fun i ↦ βs i * z.im + upperHalfPlanePoissonIntegral (μs i) z) l
        (𝓝 (β * z.im + upperHalfPlanePoissonIntegral μ z))) :
    Tendsto (fun i ↦ (hμs i).toCircle (βs i)) l (𝓝 (hμ.toCircle β)) := by
  refine tendsto_finiteMeasure_of_re_herglotzTransform_tendsto fun w hw ↦ ?_
  obtain ⟨z, hz, rfl⟩ := bijOn_sub_I_div_add_I_upperHalfPlaneSet.surjOn hw
  simpa only [IsPoissonFinite.re_herglotzTransform_toCircle _ _ hz] using h z hz

end TauCeti
