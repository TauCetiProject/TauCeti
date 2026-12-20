/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Mean absolute projections of uniform phases

The mean absolute real projection of a uniform complex phase multiplied by `a` is
`(2 / π) * ‖a‖`. Averaging this identity against the modulus of a circular random variable
computes the mean of every absolute real projection. This is the scalar mean used when
comparing large complex sign sums with their angular averages.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory
open scoped Real

namespace TauCeti.Probability

/-- The mean absolute real projection of a uniform complex phase multiplied by `a` is
`(2 / π) * ‖a‖`, including `a = 0`. -/
theorem integral_abs_re_mul_phaseLaw (a : ℂ) :
    ∫ z : ℂ, |(a * z).re| ∂phaseLaw = (2 / π) * ‖a‖ := by
  -- Package the circle values as sphere points so measure rewrites use the same subtype.
  let f : AddCircle (1 : ℝ) → Metric.sphere (0 : ℂ) 1 :=
    fun t ↦ ⟨t.toCircle, t.toCircle.property⟩
  let ν := (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map f
  have hm : Measurable f := by fun_prop
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : Measure.IsMulLeftInvariant ν := ⟨fun c ↦ by
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_mul c) hm]
    exact UnitAddCircle.map_mul_toCircle_haarAddCircle c⟩
  have : Measure.IsHaarMeasure ν :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  have hν : ν = uniformSphereMeasure ℂ :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have h := integral_abs_inner_uniformSphereMeasure (starRingEnd ℂ a)
  rw [← hν] at h
  rw [integral_map hm.aemeasurable (by fun_prop)] at h
  dsimp only [f] at h
  rw [phaseLaw_def, integral_map (by fun_prop) (by fun_prop)]
  simpa only [Complex.inner, Complex.conj_conj, mul_comm, AddCircle.fourier_one,
    Complex.finrank_real_complex, sphereAbsMean_two, Complex.norm_conj] using h

end TauCeti.Probability
