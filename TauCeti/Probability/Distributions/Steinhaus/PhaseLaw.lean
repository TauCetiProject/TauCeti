/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Probability.Distributions.Steinhaus.Basic

/-!
# Uniform complex phases

`TauCeti.Probability.phaseLaw` is the uniform probability law on the complex unit circle,
viewed as a measure on `ℂ`. It is concentrated on scalars of norm one and is invariant under
multiplication by each such scalar (`TauCeti.Probability.phaseLaw_map_const_mul`). This is the
coefficient law of Steinhaus random sums. The invariance comes from
`TauCeti.UnitAddCircle.map_mul_toCircle_haarAddCircle`: the circle-valued variable
`z ↦ z.toCircle` of Haar probability on `AddCircle 1` has a rotation-invariant law. Its moments
are those of one independent phase (`TauCeti.IndependentPhases`): the real part of a uniform phase
has mean zero (`TauCeti.Probability.integral_re_phaseLaw`) and second moment `1 / 2`
(`TauCeti.Probability.integral_re_sq_phaseLaw`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–14.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Probability

/-- The uniform law on the complex unit circle: the image of Haar probability on the circle
`AddCircle 1` of period one under the first Fourier character `t ↦ exp (2 π i t)`. -/
def phaseLaw : Measure ℂ :=
  (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map (AddCircle.fourier 1)

/-- The defining formula of `TauCeti.Probability.phaseLaw`. -/
theorem phaseLaw_def :
    phaseLaw =
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map (AddCircle.fourier 1) :=
  (rfl)

/-- The uniform phase law is a probability measure. -/
instance phaseLaw_probability : IsProbabilityMeasure phaseLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (AddCircle.fourier 1).continuous.measurable.aemeasurable).2 inferInstance

/-- The uniform phase law is concentrated on the unit circle. -/
theorem ae_norm_eq_one_phaseLaw : ∀ᵐ z ∂phaseLaw, ‖z‖ = 1 := by
  rw [phaseLaw_def, ae_map_iff (AddCircle.fourier 1).continuous.measurable.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  exact Filter.Eventually.of_forall fun t ↦ by simp

/-- Multiplication by a fixed complex number of norm one preserves the uniform phase law. -/
theorem phaseLaw_map_const_mul {a : ℂ} (ha : ‖a‖ = 1) :
    phaseLaw.map (a * ·) = phaseLaw := by
  let c : Circle := ⟨a, mem_sphere_zero_iff_norm.2 ha⟩
  have hfourier : (AddCircle.fourier 1 : AddCircle (1 : ℝ) → ℂ) = (↑) ∘ AddCircle.toCircle :=
    funext fun _ ↦ AddCircle.fourier_one
  have hm : Measurable (AddCircle.toCircle : AddCircle (1 : ℝ) → Circle) := by fun_prop
  have hmul : Measurable fun z : AddCircle (1 : ℝ) ↦ c * z.toCircle := by fun_prop
  have hcomp : (a * ·) ∘ ((↑) ∘ AddCircle.toCircle : AddCircle (1 : ℝ) → ℂ) =
      (↑) ∘ fun z ↦ c * z.toCircle := by
    funext z
    exact (Circle.coe_mul c z.toCircle).symm
  rw [phaseLaw_def, hfourier,
    Measure.map_map (measurable_const_mul a) (Circle.measurable_coe.comp hm), hcomp,
    ← Measure.map_map Circle.measurable_coe hmul, UnitAddCircle.map_mul_toCircle_haarAddCircle,
    Measure.map_map Circle.measurable_coe hm]

/-- Integrals against the uniform phase law are integrals of the single coordinate phase of the
one-dimensional torus `Unit → AddCircle 1`, which is an independent phase. -/
private theorem integral_phaseLaw_eq_integral_toCircle {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂phaseLaw = ∫ ω : Unit → AddCircle (1 : ℝ), f ((ω ()).toCircle : ℂ) := by
  have hg : Continuous fun t : AddCircle (1 : ℝ) ↦ f (t.toCircle : ℂ) := by fun_prop
  calc ∫ z, f z ∂phaseLaw = ∫ t : AddCircle (1 : ℝ), f (t.toCircle : ℂ) := by
        rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul, phaseLaw_def,
          integral_map (by fun_prop) hf.aestronglyMeasurable]
        simp only [AddCircle.fourier_one]
    _ = _ := by
        rw [← (measurePreserving_eval (fun _ : Unit ↦ (volume : Measure (AddCircle (1 : ℝ))))
          ()).map_eq]
        exact integral_map (measurable_pi_apply ()).aemeasurable hg.aestronglyMeasurable

/-- The real part of a uniform phase has mean zero. -/
@[simp]
theorem integral_re_phaseLaw : ∫ z, z.re ∂phaseLaw = 0 := by
  rw [integral_phaseLaw_eq_integral_toCircle Complex.continuous_re]
  exact independentPhases_addCircle.integral_re_eq_zero ()

/-- The real part of a uniform phase has second moment `1 / 2`. -/
@[simp]
theorem integral_re_sq_phaseLaw : ∫ z, z.re ^ 2 ∂phaseLaw = 1 / 2 := by
  rw [integral_phaseLaw_eq_integral_toCircle (by fun_prop)]
  exact independentPhases_addCircle.integral_re_sq ()

end TauCeti.Probability

