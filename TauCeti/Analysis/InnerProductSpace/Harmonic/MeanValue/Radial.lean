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
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The mean-value property with a radial weight

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
let `u` be harmonic on all of `E`. The mean of `u` over every sphere about `x₀` is `u x₀`, so
integrating `u` against a weight which depends only on the distance to `x₀` gives `u x₀` times the
total weight:

`∫ w ‖y - x₀‖ • u y ∂μ = (∫ w ‖y - x₀‖ ∂μ) • u x₀`.

In particular the integral vanishes when `u x₀ = 0`. For a homogeneous harmonic polynomial of
positive degree and `x₀ = 0` this says that the corresponding moment of a radial density is zero.

## Main statements

* `InnerProductSpace.HarmonicOnNhd.integral_fun_norm_sub_smul`: the mean-value property with a
  radial weight.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Chapter 1.
-/

public section

open InnerProductSpace MeasureTheory Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The mean-value property with a radial weight.** If `u` is harmonic on the whole space and
`y ↦ w ‖y - x₀‖ • u y` is integrable, its integral is the total weight `∫ w ‖y - x₀‖ ∂μ` times
`u x₀`. The weight itself need not be integrable: if it is not, both sides are `0`. -/
theorem InnerProductSpace.HarmonicOnNhd.integral_fun_norm_sub_smul {u : E → F}
    (hu : HarmonicOnNhd u univ) (w : ℝ → ℝ) (x₀ : E)
    (hint : Integrable (fun y ↦ w ‖y - x₀‖ • u y) μ) :
    ∫ y, w ‖y - x₀‖ • u y ∂μ = (∫ y, w ‖y - x₀‖ ∂μ) • u x₀ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [← integral_smul_const]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by rw [Subsingleton.elim x₀ y])
  -- Translate the centre to the origin and integrate over spheres first.
  have hint' : Integrable (fun y ↦ w ‖y‖ • u (x₀ + y)) μ := by
    simpa [add_comm] using hint.comp_add_right x₀
  have hsphere : ∀ r ∈ Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, w ‖r • (θ : E)‖ • u (x₀ + r • (θ : E)) ∂μ.toSphere) =
      (r ^ (Module.finrank ℝ E - 1) • w r) • μ.toSphere.real univ • u x₀ := fun r hr ↦ by
    simp_rw [TauCeti.norm_smul_of_mem_sphere (mem_Ioi.1 hr).le]
    rw [integral_smul, (hu.mono (subset_univ _)).integral_toSphere_eq (mem_Ioi.1 hr).le, smul_assoc]
  calc ∫ y, w ‖y - x₀‖ • u y ∂μ = ∫ y, w ‖y‖ • u (x₀ + y) ∂μ := by
        rw [← integral_add_right_eq_self _ x₀]
        simp [add_comm]
    _ = (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • w r) •
          μ.toSphere.real univ • u x₀ := by
        rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint',
          setIntegral_congr_fun measurableSet_Ioi hsphere, integral_smul_const]
    _ = (∫ y, w ‖y - x₀‖ ∂μ) • u x₀ := by
        rw [integral_sub_right_eq_self (fun y ↦ w ‖y‖) x₀, integral_fun_norm_addHaar μ,
          Measure.toSphere_real_apply_univ, smul_smul, nsmul_eq_mul, smul_eq_mul]
        congr 1
        ring
