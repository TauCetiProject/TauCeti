/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Integral.Radial.Basic

/-!
# The mean-value property with a radial weight

Let `u` be harmonic on a finite-dimensional real inner product space `E` with an additive Haar
measure `μ`. Integrating `u` against a weight which depends only on the distance to `x₀` gives
`u x₀` times the total weight: when `y ↦ w ‖y - x₀‖ • u y` is integrable,

`∫ w ‖y - x₀‖ • u y ∂μ = (∫ w ‖y - x₀‖ ∂μ) • u x₀`.

In particular the integral vanishes when `u x₀ = 0`. For a homogeneous harmonic polynomial of
positive degree and `x₀ = 0` this says that the corresponding moment of a radial density is zero.

The proof replaces the integrand by its spherical means
(`TauCeti.integral_eq_integral_comp_norm_of_integral_uniformSphereMeasure`), which the mean-value
property on spheres computes.

## Main statements

* `InnerProductSpace.HarmonicOnNhd.integral_fun_norm_sub_smul`: the mean-value property with a
  radial weight.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Chapter 1.
-/

public section

open InnerProductSpace MeasureTheory Metric Set

/-- **The mean-value property with a radial weight.** If `u` is harmonic on the whole space and
`y ↦ w ‖y - x₀‖ • u y` is integrable, its integral is the total weight `∫ w ‖y - x₀‖ ∂μ` times
`u x₀`. The weight itself need not be integrable: if it is not, both sides are `0`. -/
theorem InnerProductSpace.HarmonicOnNhd.integral_fun_norm_sub_smul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {u : E → F} (hu : HarmonicOnNhd u univ) (w : ℝ → ℝ) (x₀ : E)
    (hint : Integrable (fun y ↦ w ‖y - x₀‖ • u y) μ) :
    ∫ y, w ‖y - x₀‖ • u y ∂μ = (∫ y, w ‖y - x₀‖ ∂μ) • u x₀ := by
  rw [← integral_smul_const]
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact integral_congr_ae (ae_of_all _ fun y ↦ by rw [Subsingleton.elim x₀ y])
  -- Translate the centre to the origin.
  rw [← integral_add_right_eq_self _ x₀,
    ← integral_add_right_eq_self (fun y ↦ w ‖y - x₀‖ • u x₀) x₀]
  simp only [add_sub_cancel_right]
  refine TauCeti.integral_eq_integral_comp_norm_of_integral_uniformSphereMeasure
    (h := fun r ↦ w r • u x₀) (fun r hr ↦ ?_)
    fun _ ↦ by simpa using hint.comp_add_right x₀
  simp_rw [TauCeti.norm_smul_of_mem_sphere hr.le, add_comm _ x₀]
  rw [integral_smul, TauCeti.Probability.uniformSphereMeasure_def, ← average_eq',
    (hu.mono (subset_univ _)).average_toSphere_eq hr.le]
