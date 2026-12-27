/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The covariance of two functions close to constants

For a probability measure, `∫ f g - (∫ f) (∫ g)` does not change when constants `a` and `b` are
subtracted from `f` and `g`. Its norm is therefore at most
`∫ ‖f - a‖ ‖g - b‖ + (∫ ‖f - a‖) (∫ ‖g - b‖)`
(`MeasureTheory.Integrable.norm_integral_mul_sub_mul_integral_le`). For instance, if
`‖g - b‖ ≤ C` almost everywhere, this bound is at most `2 C ∫ ‖f - a‖`, which is small when `f` is
close to `a` in `L¹`. The functions take values in `ℝ` or `ℂ`, and the product `f g` is taken
without a conjugate.
-/

public section

namespace MeasureTheory

/-- For a probability measure, the difference between `∫ f g` and `(∫ f) (∫ g)` is controlled by the
distances of `f` and `g` to any two constants `a` and `b`. -/
theorem Integrable.norm_integral_mul_sub_mul_integral_le {Ω 𝕜 : Type*} [RCLike 𝕜]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → 𝕜}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (fun ω ↦ f ω * g ω) P)
    (a b : 𝕜) :
    ‖∫ ω, f ω * g ω ∂P - (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P‖ ≤
      ∫ ω, ‖f ω - a‖ * ‖g ω - b‖ ∂P + (∫ ω, ‖f ω - a‖ ∂P) * ∫ ω, ‖g ω - b‖ ∂P := by
  have h₁ : ∫ ω, (f ω - a) * (g ω - b) ∂P =
      ∫ ω, f ω * g ω ∂P - (∫ ω, f ω ∂P) * b - a * (∫ ω, g ω ∂P - b) := by
    calc ∫ ω, (f ω - a) * (g ω - b) ∂P
        = ∫ ω, (f ω * g ω - f ω * b) - a * (g ω - b) ∂P := by congr 1 with ω; ring
      _ = _ := by
        rw [integral_sub (f := fun ω ↦ f ω * g ω - f ω * b) (g := fun ω ↦ a * (g ω - b))
          (hfg.sub (hf.mul_const b)) ((hg.sub (integrable_const b)).const_mul a),
          integral_sub hfg (hf.mul_const b), integral_mul_const, integral_const_mul,
          integral_sub hg (integrable_const b)]
        simp
  have h : ∫ ω, f ω * g ω ∂P - (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P =
      ∫ ω, (f ω - a) * (g ω - b) ∂P - (∫ ω, (f ω - a) ∂P) * ∫ ω, (g ω - b) ∂P := by
    rw [h₁, integral_sub hf (integrable_const a), integral_sub hg (integrable_const b)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_mul] using norm_integral_le_integral_norm fun ω ↦ (f ω - a) * (g ω - b)
  · rw [norm_mul]
    gcongr <;> exact norm_integral_le_integral_norm _

end MeasureTheory
