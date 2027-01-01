/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Quadratic.Values

/-!
# Special values of the regularized Gauss function

We extend Bailey's summation theorem (DLMF 15.4.30) to all lower parameters by analyticity.
-/

public section

open Filter Set
open scoped Real Topology

namespace Complex

local notation "𝐅" => regularizedGaussHypergeometric

/-- **Bailey's summation theorem** (DLMF 15.4.30) for the regularized Gauss function:
`𝐅(a, 1 - a; c; 1/2) = 2^{1-c} √π / (Γ((a + c)/2) Γ((c - a + 1)/2))` for all `a` and `c`. -/
theorem regularizedGaussHypergeometric_self_one_sub_one_half (a c : ℂ) :
    𝐅 a (1 - a) c (1 / 2) =
      2 ^ (1 - c) * √π * (Gamma ((a + c) / 2))⁻¹ * (Gamma ((c - a + 1) / 2))⁻¹ := by
  -- Both sides are entire in `c`, and they agree for `0 < re c`.
  have hl : Differentiable ℂ fun c ↦ 𝐅 a (1 - a) c (1 / 2) :=
    (differentiable_const a).regularizedGaussHypergeometric (differentiable_const (1 - a))
      differentiable_id (1 / 2)
  have hr : Differentiable ℂ fun c : ℂ ↦
      2 ^ (1 - c) * (√π : ℂ) * (Gamma ((a + c) / 2))⁻¹ * (Gamma ((c - a + 1) / 2))⁻¹ := by
    refine ((((differentiable_id.const_sub 1).const_cpow (Or.inl two_ne_zero)).mul_const _).mul
      (differentiable_one_div_Gamma.comp ?_)).mul (differentiable_one_div_Gamma.comp ?_) <;>
    fun_prop
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 1)
    (hl.differentiableOn.analyticOnNhd isOpen_univ)
    (hr.differentiableOn.analyticOnNhd isOpen_univ) ?_) c
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (0 : ℝ) < (1 : ℂ).re by simp)] with c hc
  have hc' := ne_neg_natCast_of_re_pos hc
  have h := ordinaryHypergeometric_self_one_sub_one_half (a := a) hc'
  rw [← gaussHypergeometric_eq_ordinaryHypergeometric _ _ hc' (by norm_num),
    gaussHypergeometric_def] at h
  refine mul_left_cancel₀ (Gamma_ne_zero hc') (h.trans ?_)
  rw [div_eq_mul_inv, mul_inv]
  ring

end Complex
