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
* `TauCeti.SelfConcordantOn.abs_fderiv_add_sub_sub_le`: the error of the linear approximation of
  `Df`.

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

/-- Lower comparison for the second derivative along a ray in direction `h`. -/
private theorem SelfConcordantOn.sq_div_le_fderiv_fderiv_add_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x h : E} {s : ℝ}
    (hf : SelfConcordantOn f U) (hx : x ∈ U) (hs : 0 ≤ s) (hxs : x + s • h ∈ U) :
    (localNorm f x h / (1 + s * localNorm f x h)) ^ 2 ≤
      fderiv ℝ (fderiv ℝ f) (x + s • h) h h := by
  rw [← hf.sq_localNorm hxs]
  have := localNorm_nonneg f x h
  exact pow_le_pow_left₀ (by positivity) (hf.le_localNorm_add_smul hx hs hxs) 2

/-- **Lower bound on the increase of the directional derivative** (Nesterov,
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
      exact sub_nonneg.2 (hf.sq_div_le_fderiv_fderiv_add_smul hx hs.1 (hU hs))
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
      fun s hs ↦ hf.sq_div_le_fderiv_fderiv_add_smul hx hs.1.le (hU (hI hs))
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

namespace SelfConcordantOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x h : E}

/-- The change of the second derivative along a segment, applied to the direction of the segment
and a second direction. -/
private theorem abs_fderiv_fderiv_add_smul_sub_le (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hxh : x + h ∈ U) (hr : localNorm f x h < 1) (v : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |fderiv ℝ (fderiv ℝ f) (x + s • h) h v - fderiv ℝ (fderiv ℝ f) x h v| ≤
      localNorm f x h * localNorm f x v * (((1 - s * localNorm f x h) ^ 2)⁻¹ - 1) := by
  set r := localNorm f x h
  set q := localNorm f x v
  have hr0 : 0 ≤ r := localNorm_nonneg f x h
  have : 0 ≤ q := localNorm_nonneg f x v
  have hU {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • h ∈ U := hf.convex.add_smul_mem hx hxh ht
  have hu {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t * r := by nlinarith [ht.1, ht.2]
  have hd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :=
    ((hf.differentiableAt_fderiv_fderiv (hU ht)).hasDerivAt_fderiv_fderiv_apply_line
      h v).sub_const (fderiv ℝ (fderiv ℝ f) x h v)
  have hB {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ r * q * (((1 - t * r) ^ 2)⁻¹ - 1)) (2 * r ^ 2 * q / (1 - t * r) ^ 3)
        t := by
    have h1 := ((((hasDerivAt_mul_const r).const_sub 1).fun_pow 2).fun_inv
      (pow_ne_zero 2 (hu ht).ne')).sub_const 1 |>.const_mul (r * q)
    refine h1.congr_deriv ?_
    have := (hu ht).ne'
    rw [eq_div_iff (pow_ne_zero 3 this)]
    field_simp
    norm_num
    rw [mul_comm r t, mul_div_cancel_right₀ _ this]
  rw [← Real.norm_eq_abs]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht ↦ (hd ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
    (fun t ht ↦ (hB ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun t ht ↦ ?_) hs
  -- The third derivative is bounded by the local norms at `x + t h`, and those by the ones at `x`.
  have ht' := Ico_subset_Icc_self ht
  have hut := hu ht'
  have hsmul : localNorm f x (t • h) = t * r := by rw [localNorm_smul, abs_of_nonneg ht.1]
  have h1 : localNorm f (x + t • h) h ≤ r / (1 - t * r) :=
    hf.localNorm_add_smul_le hx ht.1 (hU ht') (by linarith)
  have h2 : localNorm f (x + t • h) v ≤ q / (1 - t * r) := by
    simpa only [hsmul] using
      (hf.localNorm_comparison hx (hU ht') (by rw [hsmul]; linarith) v).2
  rw [Real.norm_eq_abs]
  calc _ ≤ 2 * localNorm f (x + t • h) h * localNorm f (x + t • h) h *
        localNorm f (x + t • h) v := hf.abs_third_le_localNorm (hU ht') h h v
    _ ≤ 2 * (r / (1 - t * r)) * (r / (1 - t * r)) * (q / (1 - t * r)) := by
        have := localNorm_nonneg f (x + t • h) h
        have := localNorm_nonneg f (x + t • h) v
        gcongr
    _ = _ := by field_simp

/-- **Linear approximation of the derivative of a self-concordant function.** If `x, x + h ∈ U` and
`r = |h|ₓ < 1`, then `|Df(x + h)[v] - Df(x)[v] - D²f(x)[h, v]| ≤ r² / (1 - r) |v|ₓ` for every
direction `v`. -/
theorem abs_fderiv_add_sub_sub_le (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (hr : localNorm f x h < 1) (v : E) :
    |fderiv ℝ f (x + h) v - fderiv ℝ f x v - fderiv ℝ (fderiv ℝ f) x h v| ≤
      localNorm f x h ^ 2 / (1 - localNorm f x h) * localNorm f x v := by
  set r := localNorm f x h
  set q := localNorm f x v
  have hr0 : 0 ≤ r := localNorm_nonneg f x h
  have hU {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • h ∈ U := hf.convex.add_smul_mem hx hxh ht
  have hu {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t * r := by nlinarith [ht.1, ht.2]
  have hd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • h) v - fderiv ℝ f x v -
        t * fderiv ℝ (fderiv ℝ f) x h v)
        (fderiv ℝ (fderiv ℝ f) (x + t • h) h v - fderiv ℝ (fderiv ℝ f) x h v) t := by
    have hc := (hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds (hU ht))).fderiv_right (m := 2)
      (by norm_num)
    exact ((hasDerivAt_fderiv_apply_line (hc.differentiableAt (by norm_num)) v).sub_const _).fun_sub
      (hasDerivAt_mul_const _)
  have hB {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ q * ((1 - t * r)⁻¹ - 1 - t * r)) (r * q * (((1 - t * r) ^ 2)⁻¹ - 1))
        t := by
    have h1 := ((((hasDerivAt_mul_const r).const_sub 1).fun_inv (hu ht).ne').sub_const 1).fun_sub
      (hasDerivAt_mul_const (x := t) r) |>.const_mul q
    refine h1.congr_deriv ?_
    have := (hu ht).ne'
    field_simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht ↦ (hd ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
    (fun t ht ↦ (hB ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact hf.abs_fderiv_fderiv_add_smul_sub_le hx hxh hr v (Ico_subset_Icc_self ht))
    (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, one_mul, Real.norm_eq_abs] at key
  refine key.trans_eq ?_
  have : 1 - r ≠ 0 := (sub_pos.2 hr).ne'
  field_simp
  ring

end SelfConcordantOn

end TauCeti
