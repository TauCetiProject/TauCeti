/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex powers on finite intervals

The weight `(1 - t) ^ s` is integrable up to one when `-1 < s.re`. On a positive interval
`[ρ, 1]`, multiplying by an arbitrary complex power of `t` and a continuous kernel preserves
integrability.

A continuous multiplier times a principal power of a continuous nonvanishing base is
integrable on a compact interval, including when the base crosses the branch cut.

For `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, the weight `t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ e`
times a function continuous on `[0, 1]` is integrable on `[0, 1]`, by comparison with the Beta
integral. For real `a > 1`, `Re δ > 0` and `Re ε > 0`, the weight
`t ^ p (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)` times a function continuous on `[1, a]` is integrable on
`[1, a]`, where the base `1 - t` lies on the branch cut: its norm is dominated by a multiple of
`|t - 1| ^ (Re δ - 1) |t - a| ^ (Re ε - 1)`.
-/

public section

open Complex MeasureTheory Set
open scoped Interval Real

namespace TauCeti

/-- The right endpoint weight `(1 - t) ^ s` is integrable when `-1 < s.re`. -/
theorem intervalIntegrable_one_sub_ofReal_cpow {s : ℂ} (hs : -1 < s.re) (ρ : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ)) ^ s) volume ρ 1 := by
  simpa only [ofReal_sub, ofReal_one, sub_zero, sub_sub_cancel] using
    ((intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1 - ρ) hs).comp_sub_left 1).symm

/-- Between `ρ > 0` and `1`, a complex power of `t` times a continuous kernel preserves
integrability of the endpoint weight `(1 - t) ^ s` when `-1 < s.re`. -/
theorem intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul {p s : ℂ} {K : ℝ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hs : -1 < s.re) (hK : ContinuousOn K (uIcc ρ 1)) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ p * (1 - (t : ℂ)) ^ s * K t) volume ρ 1 := by
  have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ p) (uIcc ρ 1) := by
    exact continuousOn_of_forall_continuousAt fun t ht =>
      continuous_ofReal.continuousAt.cpow continuousAt_const
        (ofReal_mem_slitPlane.mpr ((lt_min hρ zero_lt_one).trans_le ht.1))
  simpa only [Pi.mul_apply, mul_left_comm, mul_comm, mul_assoc] using
    (intervalIntegrable_one_sub_ofReal_cpow hs ρ).mul_continuousOn (hpow.mul hK)

/-- On a compact interval, a continuous multiplier times a principal power of a continuous
nonvanishing base is interval-integrable for any locally finite measure. -/
theorem intervalIntegrable_mul_cpow_of_ne_zero {h g : ℝ → ℂ} {α β : ℝ}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hh : ContinuousOn h (uIcc α β)) (hg : ContinuousOn g (uIcc α β))
    (hg0 : ∀ x ∈ uIcc α β, g x ≠ 0) (e : ℂ) :
    IntervalIntegrable (fun x => h x * g x ^ e) μ α β := by
  have hg_meas := (hg.mono uIoc_subset_uIcc).aemeasurable (μ := μ) measurableSet_uIoc
  have hdom : ContinuousOn (fun x => ‖h x‖ * (‖g x‖ ^ e.re * Real.exp (Real.pi * |e.im|)))
      (uIcc α β) :=
    hh.norm.mul ((hg.norm.rpow_const
      (fun x hx => Or.inl (norm_ne_zero_iff.mpr (hg0 x hx)))).mul continuousOn_const)
  exact hdom.intervalIntegrable.mono_fun'
    (((hh.mono uIoc_subset_uIcc).aemeasurable measurableSet_uIoc).mul
      (hg_meas.pow_const e)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_cpow_le_mul_exp _ _) (norm_nonneg _))

/-- For `Re γ > 0`, `Re δ > 0` and `a ∉ [0, 1]`, the weight
`t ^ (γ - 1) (1 - t) ^ (δ - 1) (a - t) ^ e` times a function continuous on `[0, 1]` is integrable on
`[0, 1]`, for every exponent `e`: its singular part is that of the Beta integral. -/
theorem intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul {a γ δ : ℂ}
    (hγ : 0 < γ.re) (hδ : 0 < δ.re) (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≠ t) (e : ℂ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (γ - 1) * (1 - t) ^ (δ - 1) * (a - t) ^ e * g t)
      volume 0 1 := by
  simpa only [mul_assoc] using (Complex.betaIntegral_convergent hγ hδ).mul_continuousOn
    (g := fun t : ℝ ↦ (a - t) ^ e * g t) (by
      rw [uIcc_of_le zero_le_one]
      exact ContinuousOn.mul (f := fun t : ℝ ↦ (a - t) ^ e) (fun t ht ↦
        (Complex.continuousAt_const_sub_ofReal_cpow_const (ha t ht) _).continuousWithinAt) hg)

/-- For real `a > 1`, `Re δ > 0` and `Re ε > 0`, the weight
`t ^ p (1 - t) ^ (δ - 1) (a - t) ^ (ε - 1)` times a function continuous on `[1, a]` is integrable on
`[1, a]`, for every exponent `p`: its norm is at most a multiple of
`|t - 1| ^ (Re δ - 1) |t - a| ^ (Re ε - 1)`. -/
theorem intervalIntegrable_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow_mul_one_a {a : ℝ}
    {δ ε : ℂ} (ha : 1 < a) (hδ : 0 < δ.re) (hε : 0 < ε.re) (p : ℂ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 1 a)) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ p * (1 - t) ^ (δ - 1) * ((a : ℂ) - t) ^ (ε - 1) *
      g t) volume 1 a := by
  have hpg : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ p * g t) (uIcc 1 a) := by
    rw [uIcc_of_le ha.le]
    exact ContinuousOn.mul (fun t ht ↦ (continuous_ofReal.continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.2 (zero_lt_one.trans_le ht.1))).continuousWithinAt) hg
  -- The dominating function `|t - 1| ^ (Re δ - 1) |t - a| ^ (Re ε - 1) C ‖t ^ p g t‖`.
  have hdom := (intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 1) (q := a)
    (by simp only [sub_re, one_re]; linarith : -1 < (δ - 1).re)
    (by simp only [sub_re, one_re]; linarith : -1 < (ε - 1).re)).mul_continuousOn
    (continuousOn_const (c := Real.exp (π * |(δ - 1).im|) * Real.exp (π * |(ε - 1).im|))
      |>.mul hpg.norm)
  refine hdom.mono_fun' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · have hm : AEStronglyMeasurable (fun t : ℝ ↦ (1 - (t : ℂ)) ^ (δ - 1) * ((a : ℂ) - t) ^ (ε - 1))
        (volume.restrict (Ι 1 a)) :=
      (((measurable_const.sub measurable_ofReal).pow_const _).mul
        ((measurable_const.sub measurable_ofReal).pow_const _)).aestronglyMeasurable
    refine (hm.mul ((hpg.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.mul_apply]
    ring
  · have h1 : ‖(1 : ℂ) - t‖ = |t - 1| := by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h2 : ‖(a : ℂ) - t‖ = |t - a| := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hb₁ := norm_cpow_le_mul_exp (1 - (t : ℂ)) (δ - 1)
    have hb₂ := norm_cpow_le_mul_exp ((a : ℂ) - t) (ε - 1)
    rw [h1] at hb₁
    rw [h2] at hb₂
    simp only [norm_mul, Pi.mul_apply]
    calc ‖(t : ℂ) ^ p‖ * ‖(1 - (t : ℂ)) ^ (δ - 1)‖ * ‖((a : ℂ) - t) ^ (ε - 1)‖ * ‖g t‖
        = ‖(1 - (t : ℂ)) ^ (δ - 1)‖ * ‖((a : ℂ) - t) ^ (ε - 1)‖ * (‖(t : ℂ) ^ p‖ * ‖g t‖) := by
          ring
      _ ≤ (|t - 1| ^ (δ - 1).re * Real.exp (π * |(δ - 1).im|)) *
            (|t - a| ^ (ε - 1).re * Real.exp (π * |(ε - 1).im|)) *
            (‖(t : ℂ) ^ p‖ * ‖g t‖) := by gcongr
      _ = _ := by ring

end TauCeti
