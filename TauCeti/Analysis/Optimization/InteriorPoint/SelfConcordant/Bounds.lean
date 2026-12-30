/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.LocalNorm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.HessianComparison

/-!
# Bounds on a self-concordant function along a segment

Let `f` be self-concordant on `U`, let `x, x + h ∈ U`, and let `r = |h|ₓ` be the local norm of `h`
at `x`. Then

`f(x) + Df(x)[h] + r - log (1 + r) ≤ f(x + h)`, and, if `r < 1`,
`f(x + h) ≤ f(x) + Df(x)[h] - r - log (1 - r)`.

The lower bound needs no restriction on `r`. The Hessian may be degenerate, and `f` need not tend
to infinity at the frontier of `U`. For `f = -log` on `(0, ∞)` the lower bound is an equality for
`h ≥ 0` and the upper bound for `h ≤ 0`.

The derivative of `f` in the direction `h` increases from `x` to `x + h` by at least
`r² / (1 + r)`.

The bounds on `f` compare `s ↦ f (x + s h)` on `[0, 1]` with `s ↦ s a - log (1 + s a)`, for
`a = r` and `a = -r`: the bounds on the local norm along the segment order the second derivatives.

## Main results

* `TauCeti.SelfConcordantOn.sq_localNorm_div_le_fderiv_add_sub`: the lower bound
  `r² / (1 + r) ≤ Df(x + h)[h] - Df(x)[h]`.
* `TauCeti.SelfConcordantOn.bounds`: the two bounds on `f(x + h)`.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, (2.4)–(2.5), p. 20.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, (9.48),
  p. 502, and (9.54), p. 504.
* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, Theorems 5.1.8 and 5.1.9.
-/

public section

open Set

namespace TauCeti

/-- The first two derivatives of `s ↦ s a - log (1 + s a)` where `1 + s a ≠ 0`. -/
private theorem hasDerivAt_mul_sub_log (a : ℝ) {s : ℝ} (hs : 1 + s * a ≠ 0) :
    HasDerivAt (fun s ↦ s * a - Real.log (1 + s * a)) (a - a / (1 + s * a)) s ∧
      HasDerivAt (fun s ↦ a - a / (1 + s * a)) ((a / (1 + s * a)) ^ 2) s := by
  have hl : HasDerivAt (fun s : ℝ ↦ 1 + s * a) a s := (hasDerivAt_mul_const a).const_add 1
  refine ⟨(hasDerivAt_mul_const a).fun_sub (hl.log hs),
    (((hasDerivAt_const s a).fun_div hl hs).const_sub a).congr_deriv ?_⟩
  rw [div_pow]
  ring

/-- **Strong monotonicity of the derivative of a self-concordant function** (Nesterov,
Theorem 5.1.8). If `f` is self-concordant on `U`, `x, x + h ∈ U` and `r = |h|ₓ`, then
`r² / (1 + r) ≤ Df(x + h)[h] - Df(x)[h]`. -/
theorem SelfConcordantOn.sq_localNorm_div_le_fderiv_add_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x h : E} (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hxh : x + h ∈ U) :
    localNorm f x h ^ 2 / (1 + localNorm f x h) ≤ fderiv ℝ f (x + h) h - fderiv ℝ f x h := by
  set r := localNorm f x h
  have hr0 : 0 ≤ r := localNorm_nonneg f x h
  have hU {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : x + s • h ∈ U := hf.convex.add_smul_mem hx hxh hs
  have hpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 + s * r := by
    linarith [mul_nonneg hs.1 hr0]
  -- `s ↦ Df(x + s h)[h]` has derivative `|h|² ≥ (r / (1 + s r))²` at `x + s h`, and the right-hand
  -- side is the derivative of `s ↦ r - r / (1 + s r)`.
  have hm := monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1)
    (fun s hs ↦ ((hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds (hU hs))).of_le
      (by norm_num)).hasDerivAt_comp_add_smul_and_fderiv_apply.2.fun_sub
        (hasDerivAt_mul_sub_log r (hpos hs).ne').2) fun s hs ↦ by
      have hs := interior_subset hs
      rw [sub_nonneg, ← hf.sq_localNorm (hU hs)]
      exact pow_le_pow_left₀ (div_nonneg hr0 (hpos hs).le)
        (hf.le_localNorm_add_smul hx hs.1 (hU hs)) 2
  have key := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_smul, one_smul, add_zero, zero_mul, one_mul, div_one, sub_self, sub_zero] at key
  have hsplit : r ^ 2 / (1 + r) = r - r / (1 + r) := by
    have : 1 + r ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- **Bounds on a self-concordant function** (Nemirovski, §2.2, (2.4)–(2.5); Nesterov,
Theorems 5.1.8 and 5.1.9). If `f` is self-concordant on `U`, `x, x + h ∈ U` and `r = |h|ₓ`, then
`f(x) + Df(x)[h] + r - log (1 + r) ≤ f(x + h)`, and, if moreover `r < 1`,
`f(x + h) ≤ f(x) + Df(x)[h] - r - log (1 - r)`. -/
theorem SelfConcordantOn.bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {U : Set E} {x h : E} (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U) :
    f x + fderiv ℝ f x h + (localNorm f x h - Real.log (1 + localNorm f x h)) ≤ f (x + h) ∧
      (localNorm f x h < 1 →
        f (x + h) ≤
          f x + fderiv ℝ f x h + (-localNorm f x h - Real.log (1 - localNorm f x h))) := by
  set r := localNorm f x h
  have hr0 : 0 ≤ r := localNorm_nonneg f x h
  have hU {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : x + s • h ∈ U := hf.convex.add_smul_mem hx hxh hs
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    ((hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds (hU hs))).of_le
      (by norm_num)).hasDerivAt_comp_add_smul_and_fderiv_apply.imp_left
        Filter.Eventually.self_of_nhds
  have hI {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hc := HasDerivAt.continuousOn fun s hs ↦ (hd s hs).1
  have hc' := HasDerivAt.continuousOn fun s hs ↦ (hd s hs).2
  constructor
  · have hpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 + s * r := by
      linarith [mul_nonneg hs.1 hr0]
    have hm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := hasDerivAt_mul_sub_log r (hpos hs).ne'
    have key := sub_add_sub_mul_sub_le_sub_of_hasDerivAt_of_hasDerivAt_le zero_le_one
      (HasDerivAt.continuousOn fun s hs ↦ (hm s hs).1)
      (HasDerivAt.continuousOn fun s hs ↦ (hm s hs).2) hc hc' (fun s hs ↦ (hm s (hI hs)).1)
      (fun s hs ↦ (hm s (hI hs)).2) (fun s hs ↦ (hd s (hI hs)).1) (fun s hs ↦ (hd s (hI hs)).2)
      fun s hs ↦ by
        have hs := hI hs
        rw [← hf.sq_localNorm (hU hs)]
        exact pow_le_pow_left₀ (div_nonneg hr0 (hpos hs).le)
          (hf.le_localNorm_add_smul hx hs.1 (hU hs)) 2
    simp only [zero_smul, one_smul, add_zero, zero_mul, one_mul, Real.log_one, div_one, sub_self,
      sub_zero] at key
    linarith
  · intro hr
    have hsr {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * r < 1 :=
      (mul_le_of_le_one_left hr0 hs.2).trans_lt hr
    have hpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 + s * -r := by linarith [hsr hs]
    have hm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := hasDerivAt_mul_sub_log (-r) (hpos hs).ne'
    have key := sub_add_sub_mul_sub_le_sub_of_hasDerivAt_of_hasDerivAt_le zero_le_one hc hc'
      (HasDerivAt.continuousOn fun s hs ↦ (hm s hs).1)
      (HasDerivAt.continuousOn fun s hs ↦ (hm s hs).2) (fun s hs ↦ (hd s (hI hs)).1)
      (fun s hs ↦ (hd s (hI hs)).2) (fun s hs ↦ (hm s (hI hs)).1) (fun s hs ↦ (hm s (hI hs)).2)
      fun s hs ↦ by
        have hs := hI hs
        rw [← hf.sq_localNorm (hU hs), neg_div, neg_sq, mul_neg, ← sub_eq_add_neg]
        exact pow_le_pow_left₀ (localNorm_nonneg _ _ _)
          (hf.localNorm_add_smul_le hx hs.1 (hU hs) (hsr hs)) 2
    simp only [zero_smul, one_smul, add_zero, zero_mul, one_mul, Real.log_one, div_one, sub_self,
      ← sub_eq_add_neg] at key
    linarith

end TauCeti
