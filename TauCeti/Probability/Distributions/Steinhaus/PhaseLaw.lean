/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Measure

/-!
# Uniform complex phases

`TauCeti.Probability.phaseLaw` is the uniform probability law on the complex unit circle,
viewed as a measure on `ℂ`. It is concentrated on scalars of norm one and is invariant under
multiplication by each such scalar. This is the coefficient law of Steinhaus random sums.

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

/-- Multiplication by a fixed complex number of norm one preserves the uniform phase law. -/
theorem phaseLaw_map_const_mul {a : ℂ} (ha : ‖a‖ = 1) :
    phaseLaw.map (a * ·) = phaseLaw := by
  let c : Circle := ⟨a, mem_sphere_zero_iff_norm.2 ha⟩
  let θ : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm c
  have hrot : (a * ·) ∘ (AddCircle.fourier 1 : AddCircle (1 : ℝ) → ℂ) =
      AddCircle.fourier 1 ∘ (· + θ) := by
    funext t
    have hθ : (θ.toCircle : ℂ) = a := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero θ,
        (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
    simp [AddCircle.toCircle_add, hθ, mul_comm]
  have hf : Measurable (AddCircle.fourier 1 : AddCircle (1 : ℝ) → ℂ) :=
    (AddCircle.fourier 1).continuous.measurable
  rw [phaseLaw_def, Measure.map_map (measurable_const_mul a) hf, hrot,
    ← Measure.map_map hf (measurable_add_const θ),
    (measurePreserving_add_right AddCircle.haarAddCircle θ).map_eq]

end TauCeti.Probability

