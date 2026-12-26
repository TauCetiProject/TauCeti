/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SineIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The Dirichlet integral of a sine transform

For a function `q` on the real line let `S(t) = ∫ sin(t u) q(u) du` be its sine transform. If
`q(u)` and `u q(u)` are integrable, then the improper integral of `S(t) / t` over `(0, ∞)` is

`∫₀^∞ S(t) / t dt = (π / 2) ∫ sign(u) q(u) du`.

The integral on the left need not converge absolutely. It is a limit of integrals over `[0, R]`,
and these are computed by Fubini's theorem: with the sine integral `Si`,
`∫₀^R S(t) / t dt = ∫ Si(R u) q(u) du`.

## Main results

* `MeasureTheory.Integrable.integral_inv_smul_integral_sin_smul`: the value of the integral over
  `[0, R]`.
* `MeasureTheory.Integrable.tendsto_integral_inv_smul_integral_sin_smul_atTop`: the limit as
  `R → ∞`.

The argument generalizes `tendsto_integral_integral_mul_sinc` in
`DLMF/Struve/Representations/BarnesAndSonine.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), from continuous functions on a compact interval to
integrable functions.
-/

public section

open Filter Set Real
open scoped Topology

namespace MeasureTheory.Integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ → E}

/-- The integral over `[0, R]` of a sine transform divided by its variable, in terms of the sine
integral `Si`: `∫₀^R t⁻¹ (∫ sin(t u) q(u) du) dt = ∫ Si(R u) q(u) du`, if `u q(u)` is
integrable. -/
theorem integral_inv_smul_integral_sin_smul (hq : Integrable fun u => u • q u) (R : ℝ) :
    ∫ t in (0 : ℝ)..R, t⁻¹ • ∫ u, sin (t * u) • q u = ∫ u, sineIntegral (R * u) • q u := by
  by_cases hE : CompleteSpace E
  swap; · simp [intervalIntegral, integral_of_not_completeSpace hE]
  have : IsFiniteMeasure (volume.restrict (uIoc 0 R)) := ⟨by simp⟩
  have hint : Integrable (Function.uncurry fun t u : ℝ => sinc (t * u) • u • q u)
      ((volume.restrict (uIoc 0 R)).prod volume) :=
    (hq.comp_snd (volume.restrict (uIoc 0 R))).bdd_smul 1
      (continuous_sinc.comp (continuous_fst.mul continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => abs_sinc_le_one _)
  calc ∫ t in (0 : ℝ)..R, t⁻¹ • ∫ u, sin (t * u) • q u
      = ∫ t in (0 : ℝ)..R, ∫ u, sinc (t * u) • u • q u := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht _
        have ht0 : t ≠ 0 := by simpa using ht
        rw [← MeasureTheory.integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [smul_smul]
        rw [← mul_sinc (t * u)]
        congr 1
        field_simp
    _ = ∫ u, ∫ t in (0 : ℝ)..R, sinc (t * u) • u • q u := intervalIntegral_integral_swap hint
    _ = ∫ u, sineIntegral (R * u) • q u := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := R) sinc u
        rw [zero_mul, integral_sinc_eq_sub, sineIntegral_zero, sub_zero] at h
        simp only
        rw [intervalIntegral.integral_smul_const, smul_smul, mul_comm, ← smul_eq_mul, h]

/-- **The Dirichlet integral of a sine transform**: if `q(u)` and `u q(u)` are integrable, then
`∫₀^R t⁻¹ (∫ sin(t u) q(u) du) dt → (π / 2) ∫ sign(u) q(u) du` as `R → ∞`. -/
theorem tendsto_integral_inv_smul_integral_sin_smul_atTop (hq : Integrable q)
    (hq' : Integrable fun u => u • q u) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, t⁻¹ • ∫ u, sin (t * u) • q u) atTop
      (𝓝 ((π / 2) • ∫ u, sign u • q u)) := by
  refine Tendsto.congr (fun R => (integral_inv_smul_integral_sin_smul hq' R).symm) ?_
  simp only [← MeasureTheory.integral_smul, smul_smul]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => sineIntegral π * ‖q u‖)
    (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun R => ?_)
    (hq.norm.const_mul _) (Eventually.of_forall fun u => ?_)
  · exact (continuous_sineIntegral.comp (continuous_const_mul R)).aestronglyMeasurable.smul
      hq.aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    rw [norm_smul, norm_eq_abs]
    gcongr
    exact abs_sineIntegral_le _
  · exact (tendsto_sineIntegral_mul_atTop u).smul_const _

end MeasureTheory.Integrable
