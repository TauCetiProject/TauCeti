/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformApproximation
public import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Approximation of contour integrals

The estimate `AbsolutelyContinuousOnInterval.norm_intervalIntegral_deriv_smul_sub_le`
uses `IntervalIntegrable.norm_intervalIntegral_deriv_smul_le` to bound the difference of two
contour integrals. It yields
`AbsolutelyContinuousOnInterval.tendsto_intervalIntegral_deriv_smul_of_tendstoUniformlyOn`
for uniform convergence on the curve trace.
-/

public section

namespace AbsolutelyContinuousOnInterval

open Filter MeasureTheory Set _root_.intervalIntegral
open scoped Interval Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {γ : ℝ → ℂ} {a b M : ℝ} {f g : ℂ → E}

/-- Along an absolutely continuous curve `γ`, the difference of the contour integrals of
trace-continuous `f` and `g` is bounded in norm by the integral of the speed times any
uniform bound `M` on their difference on the trace. -/
theorem norm_intervalIntegral_deriv_smul_sub_le
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hf : ContinuousOn f (γ '' uIcc a b)) (hg : ContinuousOn g (γ '' uIcc a b))
    (hM : ∀ z ∈ γ '' uIcc a b, ‖f z - g z‖ ≤ M) :
    ‖(∫ t in a..b, deriv γ t • f (γ t)) - (∫ t in a..b, deriv γ t • g (γ t))‖ ≤
      (∫ t in Ι a b, ‖deriv γ t‖) * M := by
  have hsub :
      (∫ t in a..b, deriv γ t • (f (γ t) - g (γ t))) =
        (∫ t in a..b, deriv γ t • f (γ t)) - (∫ t in a..b, deriv γ t • g (γ t)) := by
    simpa only [smul_sub] using
      integral_sub (hγ.intervalIntegrable_deriv_smul_comp hf)
        (hγ.intervalIntegrable_deriv_smul_comp hg)
  rw [← hsub]
  exact hγ.intervalIntegrable_deriv_of_finiteDimensional.norm_intervalIntegral_deriv_smul_le
    (f := f - g) hM

/-- Uniform convergence on the trace of an absolutely continuous curve `γ` implies
convergence of contour integrals, provided the approximants `F i` are eventually continuous
on the trace. -/
theorem tendsto_intervalIntegral_deriv_smul_of_tendstoUniformlyOn
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → E}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hF : TendstoUniformlyOn F f l (γ '' uIcc a b))
    (hc : ∀ᶠ i in l, ContinuousOn (F i) (γ '' uIcc a b)) :
    Tendsto (fun i ↦ ∫ t in a..b, deriv γ t • F i (γ t)) l
      (𝓝 (∫ t in a..b, deriv γ t • f (γ t))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hf : ContinuousOn f (γ '' uIcc a b) := hF.continuousOn hc.frequently
  let L : ℝ := ∫ t in Ι a b, ‖deriv γ t‖
  have hL : 0 ≤ L := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hden : 0 < L + 1 := add_pos_of_nonneg_of_pos hL zero_lt_one
  have hδ : 0 < ε / (L + 1) := div_pos hε hden
  filter_upwards [hc, Metric.tendstoUniformlyOn_iff.mp hF _ hδ] with i hi hclose
  have hM : ∀ z ∈ γ '' uIcc a b, ‖F i z - f z‖ ≤ ε / (L + 1) := by
    intro z hz
    rw [← dist_eq_norm, dist_comm]
    exact (hclose z hz).le
  rw [dist_eq_norm]
  calc
    _ ≤ L * (ε / (L + 1)) := hγ.norm_intervalIntegral_deriv_smul_sub_le hi hf hM
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (lt_add_one L) hδ
    _ = ε := mul_div_cancel₀ _ hden.ne'

end AbsolutelyContinuousOnInterval
