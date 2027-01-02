/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The mean-value property with a radial weight

Let `E` be a nontrivial finite-dimensional real normed space with an additive Haar measure `μ`. If
the mean of `u` over every sphere about `x₀` is `c`, then integrating `u` against a weight which
depends only on the distance to `x₀` gives `c` times the total weight: when `y ↦ w ‖y - x₀‖ • u y`
is integrable,

`∫ w ‖y - x₀‖ • u y ∂μ = (∫ w ‖y - x₀‖ ∂μ) • c`.

Only the spheres whose radius carries weight matter. If `E` is an inner product space and `u` is
harmonic on all of `E`, this holds with `c = u x₀`. In particular the integral vanishes when
`u x₀ = 0`. For a homogeneous harmonic polynomial of positive degree and `x₀ = 0` this says that the
corresponding moment of a radial density is zero.

## Main statements

* `TauCeti.integral_fun_norm_sub_smul_of_integral_toSphere_eq`: the weighted integral of a function
  with constant means over the spheres about a point.
* `InnerProductSpace.HarmonicOnNhd.integral_fun_norm_sub_smul`: the mean-value property with a
  radial weight.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Chapter 1.
-/

public section

open InnerProductSpace MeasureTheory Metric Set

/-- **Radial weights against a function with constant sphere means.** Suppose that the mean of `u`
over the sphere of radius `r` about `x₀` is `c` for every `r > 0` with `w r ≠ 0`. If
`y ↦ w ‖y - x₀‖ • u y` is integrable, its integral is the total weight `∫ w ‖y - x₀‖ ∂μ` times `c`.
The weight itself need not be integrable: if it is not, both sides are `0`. -/
theorem TauCeti.integral_fun_norm_sub_smul_of_integral_toSphere_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {w : ℝ → ℝ} {x₀ : E} {c : F}
    (hmean : ∀ r, 0 < r → w r ≠ 0 →
      ∫ θ : sphere (0 : E) 1, u (x₀ + r • (θ : E)) ∂μ.toSphere = μ.toSphere.real univ • c)
    (hint : Integrable (fun y ↦ w ‖y - x₀‖ • u y) μ) :
    ∫ y, w ‖y - x₀‖ • u y ∂μ = (∫ y, w ‖y - x₀‖ ∂μ) • c := by
  by_cases hF : CompleteSpace F
  swap
  · -- all integrals in `F` are `0`, so `c = 0` as soon as some sphere carries weight
    rw [integral_of_not_completeSpace hF]
    by_cases hw : ∃ r, 0 < r ∧ w r ≠ 0
    · obtain ⟨r, hr, hwr⟩ := hw
      have hc := hmean r hr hwr
      rw [integral_of_not_completeSpace hF, eq_comm, smul_eq_zero] at hc
      rw [hc.resolve_left ?_, smul_zero]
      rw [Measure.toSphere_real_apply_univ]
      exact (mul_pos (by exact_mod_cast Module.finrank_pos)
        (measureReal_ball_pos μ 0 one_pos)).ne'
    · push Not at hw
      rw [integral_eq_zero_of_ae, zero_smul]
      filter_upwards [Measure.ae_ne μ x₀] with y hy
      exact hw _ (norm_pos_iff.2 (sub_ne_zero.2 hy))
  -- Translate the centre to the origin and integrate over spheres first.
  have hint' : Integrable (fun y ↦ w ‖y‖ • u (x₀ + y)) μ := by
    simpa [add_comm] using hint.comp_add_right x₀
  have hsphere : ∀ r ∈ Ioi (0 : ℝ), (r ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, w ‖r • (θ : E)‖ • u (x₀ + r • (θ : E)) ∂μ.toSphere) =
      (r ^ (Module.finrank ℝ E - 1) • w r) • μ.toSphere.real univ • c := fun r hr ↦ by
    simp_rw [TauCeti.norm_smul_of_mem_sphere (mem_Ioi.1 hr).le]
    rw [integral_smul, smul_assoc]
    rcases eq_or_ne (w r) 0 with hwr | hwr
    · simp [hwr]
    · rw [hmean r hr hwr]
  calc ∫ y, w ‖y - x₀‖ • u y ∂μ = ∫ y, w ‖y‖ • u (x₀ + y) ∂μ := by
        rw [← integral_add_right_eq_self _ x₀]
        simp [add_comm]
    _ = (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • w r) •
          μ.toSphere.real univ • c := by
        rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint',
          setIntegral_congr_fun measurableSet_Ioi hsphere, integral_smul_const]
    _ = (∫ y, w ‖y - x₀‖ ∂μ) • c := by
        rw [integral_sub_right_eq_self (fun y ↦ w ‖y‖) x₀, integral_fun_norm_addHaar μ,
          Measure.toSphere_real_apply_univ, smul_smul, nsmul_eq_mul, smul_eq_mul]
        congr 1
        ring

/-- **The mean-value property with a radial weight.** If `u` is harmonic on the whole space and
`y ↦ w ‖y - x₀‖ • u y` is integrable, its integral is the total weight `∫ w ‖y - x₀‖ ∂μ` times
`u x₀`. The weight itself need not be integrable: if it is not, both sides are `0`. -/
theorem InnerProductSpace.HarmonicOnNhd.integral_fun_norm_sub_smul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {u : E → F} (hu : HarmonicOnNhd u univ) (w : ℝ → ℝ) (x₀ : E)
    (hint : Integrable (fun y ↦ w ‖y - x₀‖ • u y) μ) :
    ∫ y, w ‖y - x₀‖ • u y ∂μ = (∫ y, w ‖y - x₀‖ ∂μ) • u x₀ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [← integral_smul_const]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by rw [Subsingleton.elim x₀ y])
  exact TauCeti.integral_fun_norm_sub_smul_of_integral_toSphere_eq
    (fun r hr _ ↦ (hu.mono (subset_univ _)).integral_toSphere_eq hr.le) hint
