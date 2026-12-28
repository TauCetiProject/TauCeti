/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Herglotz.Finite
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Moments
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# The Hamburger–Nevanlinna theorem

The asymptotic expansion of a Pick function on the positive imaginary axis determines
whether it represents a solution of a prescribed Hamburger moment problem. This allows
one to construct solutions by giving their transforms, without constructing the measures
or checking integrability of their powers separately.

* `TauCeti.exists_measure_of_tendsto` gives the representing measure with all its moments.
* The converse, uniform over the solutions, is
  `MeasureTheory.tendstoUniformlyOn_pow_mul_resolventTransform_add_sum`.

## References

* K. Schmüdgen, *The Moment Problem*, Proposition 7.12 and Theorem A.14.
-/

public section

open Complex Filter Finset MeasureTheory
open scoped Topology

namespace TauCeti

/-- **Hamburger–Nevanlinna theorem.** A Pick function with expansion
`F(iy) = -∑_{k ≤ n} sₖ (iy)⁻⁽ᵏ⁺¹⁾ + o(y⁻⁽ⁿ⁺¹⁾)` for every `n` is the resolvent transform
on the upper half-plane of a finite measure with moments `sₖ`. -/
theorem exists_measure_of_tendsto {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im) (s : ℕ → ℝ)
    (hs : ∀ n : ℕ, Tendsto (fun y : ℝ ↦ (y : ℂ) ^ (n + 1) *
      (F (y * I) + ∑ k ∈ range (n + 1), (s k : ℂ) * (y * I)⁻¹ ^ (k + 1))) atTop (𝓝 0)) :
    ∃ μ : Measure ℝ, Represents μ s ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, F z = resolventTransform μ z := by
  obtain ⟨b, μ, _, hμ, hrep⟩ := exists_eq_subtractedResolventKernel_add hF him
  -- The leading coefficient alone forces the Herglotz measure to be finite.
  have hbound : ∀ᶠ y : ℝ in atTop, y * ‖F (y * I)‖ ≤ ‖-(s 0 : ℂ)‖ + 1 := by
    have h := tendsto_mul_I_pow_mul_add_sum_of_tendsto (s := fun j ↦ s j) (hs 0)
    filter_upwards [h.norm.eventually_le_const (lt_add_one _), eventually_gt_atTop 0] with y hy hy₀
    simpa [norm_mul, abs_of_pos hy₀] using hy
  have hfin := isFiniteMeasure_of_eq_subtractedResolventKernel_add_of_bound hμ hrep
    (eventually_mul_abs_im_le_of_mul_norm_le hbound)
  have heq := eq_resolventTransform_of_eq_subtractedResolventKernel_add_of_bound hrep hbound
  refine ⟨μ, ?_, heq⟩
  apply represents_iff.mpr
  intro k
  suffices h : RepresentsUpTo μ s (2 * k) from representsUpTo_iff.mp h k (by omega)
  apply representsUpTo_of_tendsto_resolventTransform
  intro n _
  refine (tendsto_mul_I_pow_mul_add_sum_of_tendsto (s := fun j ↦ s j) (hs n)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [heq _ (by simpa using hy)]

end TauCeti
