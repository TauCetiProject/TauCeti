/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laplace transforms of weighted interval integrals

An exponential bound on the kernel allows the Laplace transform to pass under
an interval integral with any integrable weight.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Struve/Representations/Mellin.lean` (`laplace_poissonWeight`).
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-- The Laplace transform commutes with integration against an integrable weight on
an interval if the a.e. strongly measurable kernel grows at most as `C exp(βt)` with `β < Re a`. -/
theorem hasLaplace_intervalIntegral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℂ} {β C : ℝ} (hβ : β < a.re)
    {x y : ℝ} {w : ℝ → ℂ} (hw : IntervalIntegrable w volume x y)
    {k : ℝ → ℝ → E} (hk : AEStronglyMeasurable (Function.uncurry k)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (uIoc x y))))
    (hkb : ∀ t s : ℝ, 0 < t → s ∈ uIoc x y → ‖k t s‖ ≤ C * Real.exp (β * t)) :
    HasLaplace (fun t : ℝ => ∫ s in x..y, w s • k t s) a
      (∫ s in x..y, w s • ∫ t in Ioi (0 : ℝ), exp (-a * t) • k t s) := by
  have hw := intervalIntegrable_iff.mp hw
  let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (uIoc x y))
  let F : ℝ × ℝ → E := fun p => exp (-a * p.1) • (w p.2 • k p.1 p.2)
  have hFm : AEStronglyMeasurable F μ := by
    exact (show Measurable (fun p : ℝ × ℝ => exp (-a * p.1)) by fun_prop).aestronglyMeasurable.smul
      (hw.aestronglyMeasurable.comp_snd.smul hk)
  have hG : Integrable (fun p : ℝ × ℝ => Real.exp ((β - a.re) * p.1) * (C * ‖w p.2‖)) μ :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).mul_prod (hw.norm.const_mul C)
  have hF : Integrable F μ := by
    refine hG.mono' hFm ?_
    simp only [μ]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    obtain ⟨ht, hs⟩ := hp
    have hre : (-a * (p.1 : ℂ)).re = -a.re * p.1 := by simp
    rw [norm_smul, norm_smul, norm_exp, hre]
    calc Real.exp (-a.re * p.1) * (‖w p.2‖ * ‖k p.1 p.2‖)
        ≤ Real.exp (-a.re * p.1) * (‖w p.2‖ * (C * Real.exp (β * p.1))) := by
          gcongr; exact hkb p.1 p.2 ht hs
      _ = Real.exp ((β - a.re) * p.1) * (C * ‖w p.2‖) := by
        rw [show (β - a.re) * p.1 = -a.re * p.1 + β * p.1 by ring, Real.exp_add]; ring
  refine HasLaplace.intro ?_ ?_
  · simp_rw [← intervalIntegral.integral_smul, intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact hF.integral_prod_left.smul (if x ≤ y then 1 else -1 : ℝ)
  · simp_rw [← intervalIntegral.integral_smul]
    rw [← intervalIntegral_integral_swap (f := fun s t => F (t, s)) hF.swap]
    simp only [F, smul_comm (exp _) (w _), integral_smul]

end TauCeti
