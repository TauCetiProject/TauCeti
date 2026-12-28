/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq

/-!
# Laplace transforms of Poisson integrals

The order-zero Poisson weight is integrable on the unit interval. An exponential bound
on the kernel therefore allows the Laplace transform to pass under the integral.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Struve/Representations/Mellin.lean` (`laplace_poissonWeight`).
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-- Fubini's theorem for the Laplace transform of a Poisson integral of order zero: if the
kernel `k(t, s)` is measurable and bounded by `e^{βt}` for `t > 0`, `s ∈ (0, 1]`, then for
`β < Re a` the function `t ↦ ∫₀¹ (1 − s²)^{−1/2} k(t, s) ds` has Laplace transform
`∫₀¹ (1 − s²)^{−1/2} ∫₀^∞ e^{−at} k(t, s) dt ds`. -/
theorem hasLaplace_integral_poissonWeight {a : ℂ} {β : ℝ} (hβ : β < a.re)
    {k : ℝ → ℝ → ℂ} (hk : Measurable (Function.uncurry k))
    (hkb : ∀ t s : ℝ, 0 < t → s ∈ Ioc (0 : ℝ) 1 → ‖k t s‖ ≤ Real.exp (β * t)) :
    HasLaplace (fun t : ℝ => ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) * k t s) a
      (∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) *
        ∫ t in Ioi (0 : ℝ), exp (-a * t) • k t s) := by
  set w : ℝ → ℂ := fun s => (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ)
  have hw : IntegrableOn w (Ioc 0 1) := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).1 (intervalIntegrable_one_sub_sq_cpow (by norm_num))
  let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) 1))
  set F : ℝ × ℝ → ℂ := fun p => exp (-a * p.1) * (w p.2 * k p.1 p.2)
  have hFm : AEStronglyMeasurable F μ := by
    have hk' : Measurable fun p : ℝ × ℝ => k p.1 p.2 := hk
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hG : Integrable (fun p : ℝ × ℝ => Real.exp ((β - a.re) * p.1) * ‖w p.2‖) μ :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).mul_prod hw.norm
  have hF : Integrable F μ := by
    refine hG.mono' hFm ?_
    simp only [μ]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    obtain ⟨ht, hs⟩ := hp
    have hre : (-a * (p.1 : ℂ)).re = -a.re * p.1 := by simp
    rw [norm_mul, norm_mul, norm_exp, hre]
    calc Real.exp (-a.re * p.1) * (‖w p.2‖ * ‖k p.1 p.2‖)
        ≤ Real.exp (-a.re * p.1) * (‖w p.2‖ * Real.exp (β * p.1)) := by
          gcongr; exact hkb p.1 p.2 ht hs
      _ = Real.exp ((β - a.re) * p.1) * ‖w p.2‖ := by
        rw [show (β - a.re) * p.1 = -a.re * p.1 + β * p.1 by ring, Real.exp_add]; ring
  have hinner (t : ℝ) : ∫ s in Ioc (0 : ℝ) 1, F (t, s) =
      exp (-a * t) • ∫ s in (0 : ℝ)..1, w s * k t s := by
    simp only [F]
    rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one, smul_eq_mul]
  refine HasLaplace.intro ((hF.integral_prod_left).congr (.of_forall hinner)) ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  convert integral_integral_swap (f := fun t s => F (t, s)) hF using 1
  · exact integral_congr_ae (.of_forall fun t => (hinner t).symm)
  · refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [F, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext t
    ring

end TauCeti
