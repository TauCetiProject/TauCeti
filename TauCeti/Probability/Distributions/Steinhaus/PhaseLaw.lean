/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Measure

/-!
# Uniform complex phases

`TauCeti.Probability.phaseLaw` is the uniform probability law on the complex unit circle,
viewed as a measure on `ℂ`. It is concentrated on scalars of norm one and is invariant under
multiplication by each such scalar (`TauCeti.Probability.phaseLaw_map_const_mul`). This is the
coefficient law of Steinhaus random sums. The invariance comes from
`TauCeti.Probability.map_mul_toCircle_haarAddCircle`: the circle-valued variable
`z ↦ z.toCircle` of Haar probability on `AddCircle 1` has a rotation-invariant law.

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

instance : IsProbabilityMeasure phaseLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (AddCircle.fourier 1).continuous.measurable.aemeasurable).2 inferInstance

/-- The uniform phase law is concentrated on the unit circle. -/
theorem ae_norm_eq_one_phaseLaw : ∀ᵐ z ∂phaseLaw, ‖z‖ = 1 := by
  rw [phaseLaw_def, ae_map_iff (AddCircle.fourier 1).continuous.measurable.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  exact Filter.Eventually.of_forall fun t ↦ by simp

/-- Rotating the circle-valued variable `z ↦ z.toCircle` of Haar probability on `AddCircle 1` by
a fixed point of the circle does not change its law. -/
theorem map_mul_toCircle_haarAddCircle (a : Circle) :
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map (fun z ↦ a * z.toCircle) =
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map AddCircle.toCircle := by
  let θ : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm a
  have hrot : (fun z : AddCircle (1 : ℝ) ↦ a * z.toCircle) = AddCircle.toCircle ∘ (· + θ) := by
    funext z
    rw [Function.comp_apply, AddCircle.toCircle_add,
      ← AddCircle.homeomorphCircle_apply one_ne_zero θ,
      (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply, mul_comm]
  have hm : Measurable (AddCircle.toCircle : AddCircle (1 : ℝ) → Circle) := by fun_prop
  rw [hrot, ← Measure.map_map hm (measurable_add_const θ),
    (measurePreserving_add_right AddCircle.haarAddCircle θ).map_eq]

/-- Multiplication by a fixed complex number of norm one preserves the uniform phase law. -/
theorem phaseLaw_map_const_mul {a : ℂ} (ha : ‖a‖ = 1) :
    phaseLaw.map (a * ·) = phaseLaw := by
  let c : Circle := ⟨a, mem_sphere_zero_iff_norm.2 ha⟩
  have hfourier : (AddCircle.fourier 1 : AddCircle (1 : ℝ) → ℂ) = (↑) ∘ AddCircle.toCircle :=
    funext fun _ ↦ AddCircle.fourier_one
  have hm : Measurable (AddCircle.toCircle : AddCircle (1 : ℝ) → Circle) := by fun_prop
  have hmul : Measurable fun z : AddCircle (1 : ℝ) ↦ c * z.toCircle := by fun_prop
  have hcomp : (a * ·) ∘ ((↑) ∘ AddCircle.toCircle : AddCircle (1 : ℝ) → ℂ) =
      (↑) ∘ fun z ↦ c * z.toCircle := rfl
  rw [phaseLaw_def, hfourier,
    Measure.map_map (measurable_const_mul a) (Circle.measurable_coe.comp hm), hcomp,
    ← Measure.map_map Circle.measurable_coe hmul, map_mul_toCircle_haarAddCircle,
    Measure.map_map Circle.measurable_coe hm]

end TauCeti.Probability

