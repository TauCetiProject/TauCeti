/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.NewtonDecrement
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.DikinEllipsoid
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.HessianComparison

/-!
# The full Newton step for a self-concordant function

Let `f` be self-concordant on `U`, let `x ∈ U`, and let `λ(x)` be the Newton decrement of `f` at
`x`. If `λ(x) < 1` and `f` tends to infinity at the frontier of `U`, then the Newton point
`x₊ = x - D²f(x)⁻¹ Df(x)` lies in `U`, and

`λ(x₊) ≤ (λ(x) / (1 - λ(x)))²`.

The bound follows from an estimate of the error of the linear approximation of `Df` in local norms:
if `x + h ∈ U` and `r = |h|ₓ < 1`, then
`|Df(x + h)[v] - Df(x)[v] - D²f(x)[h, v]| ≤ r² / (1 - r) |v|ₓ` for every direction `v`. For the
Newton step `h`, the terms `Df(x)[v]` and `D²f(x)[h, v]` cancel.

The space need not be finite-dimensional and the Hessian may be degenerate. Where the Hessian is
not invertible, the Newton point is `x` and the Newton decrement is `0`, by convention.

## Main results

* `TauCeti.SelfConcordantOn.localNorm_comparison`: the local norms at `x` and at `x + h` differ by
  at most a factor `1 / (1 - |h|ₓ)`.
* `TauCeti.SelfConcordantOn.abs_fderiv_add_sub_sub_le`: the error of the linear approximation of
  `Df`.
* `TauCeti.SelfConcordantOn.newtonMap_mem`: the Newton point lies in `U`.
* `TauCeti.SelfConcordantOn.newtonDecrement_newtonMap_le`: the bound on the Newton decrement at the
  Newton point, for any self-concordant `f` for which that point lies in `U`.
* `TauCeti.newtonMap_mem_and_newtonDecrement_le`: the two together.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd edition, Springer, 2018, Theorem 5.2.2,
  (5.2.6), p. 356, with `M = 1`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

namespace SelfConcordantOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x h : E}

/-- **Comparison of local norms.** If `x, x + h ∈ U` and `r = |h|ₓ < 1`, then for every direction
`v`, `(1 - r) |v|ₓ ≤ |v|_{x + h} ≤ |v|ₓ / (1 - r)`. -/
theorem localNorm_comparison (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (hr : localNorm f x h < 1) (v : E) :
    (1 - localNorm f x h) * localNorm f x v ≤ localNorm f (x + h) v ∧
      localNorm f (x + h) v ≤ localNorm f x v / (1 - localNorm f x h) := by
  have hr' := sub_pos.2 hr
  have hv := localNorm_nonneg f x v
  have h := hf.hessian_comparison hx hxh hr v
  rw [← hf.sq_localNorm hx, ← hf.sq_localNorm hxh, ← mul_pow, ← div_pow] at h
  exact ⟨le_of_sq_le_sq h.1 (localNorm_nonneg _ _ _),
    le_of_sq_le_sq h.2 (div_nonneg hv hr'.le)⟩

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
    (fun t ht ↦ hf.abs_fderiv_fderiv_add_smul_sub_le hx hxh hr v (Ico_subset_Icc_self ht))
    (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, one_mul, Real.norm_eq_abs] at key
  refine key.trans_eq ?_
  have : 1 - r ≠ 0 := (sub_pos.2 hr).ne'
  field_simp
  ring

/-- **The Newton point lies in the domain.** If `f` is self-concordant on `U`, tends to infinity at
the frontier of `U`, and its Newton decrement at `x ∈ U` is less than `1`, then the Newton point
of `x` lies in `U`. -/
theorem newtonMap_mem (hf : SelfConcordantOn f U)
    (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop) (hx : x ∈ U)
    (hlam : newtonDecrement f x < 1) : newtonMap (fderiv ℝ f) x ∈ U := by
  simpa using hf.add_mem_of_localNorm_lt_one (h := newtonMap (fderiv ℝ f) x - x) hbar hx
    (by simpa using hlam)

/-- **The Newton decrement after a full Newton step.** If `f` is self-concordant on `U`, the point
`x` and its Newton point `x₊` lie in `U`, and `λ(x) < 1`, then `λ(x₊) ≤ (λ(x) / (1 - λ(x)))²`. -/
theorem newtonDecrement_newtonMap_le (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hx' : newtonMap (fderiv ℝ f) x ∈ U) (hlam : newtonDecrement f x < 1) :
    newtonDecrement f (newtonMap (fderiv ℝ f) x) ≤
      (newtonDecrement f x / (1 - newtonDecrement f x)) ^ 2 := by
  by_cases hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible
  swap
  · rw [newtonMap_eq_self_of_not_isInvertible hH, newtonDecrement_eq_zero_of_not_isInvertible hH]
    positivity
  set y := newtonMap (fderiv ℝ f) x with hy
  set l := newtonDecrement f x
  have : 0 ≤ l := newtonDecrement_nonneg f x
  have hl1 : 0 < 1 - l := sub_pos.2 hlam
  have hstep : localNorm f x (y - x) = l := localNorm_newtonMap_fderiv_sub f x
  have hxy : x + (y - x) = y := add_sub_cancel x y
  -- The Newton equation: `Df(x)[v] + D²f(x)[y - x, v] = 0`.
  have hnewton (v : E) : fderiv ℝ (fderiv ℝ f) x (y - x) v = -fderiv ℝ f x v := by
    rw [hy, ← sub_newtonDir, sub_sub_cancel_left, map_neg, fderiv_apply_newtonDir hH,
      neg_apply]
  have hbound (v : E) : |fderiv ℝ f y v| ≤ (l / (1 - l)) ^ 2 * localNorm f y v := by
    have h1 := hf.abs_fderiv_add_sub_sub_le hx (by rwa [hxy]) (by rwa [hstep]) v
    have h2 := (hf.localNorm_comparison hx (by rwa [hxy]) (by rwa [hstep]) v).1
    rw [hxy, hstep, hnewton, sub_neg_eq_add, sub_add_cancel] at h1
    rw [hxy, hstep, ← le_div_iff₀' hl1] at h2
    calc |fderiv ℝ f y v| ≤ l ^ 2 / (1 - l) * localNorm f x v := h1
      _ ≤ l ^ 2 / (1 - l) * (localNorm f y v / (1 - l)) := by gcongr
      _ = _ := by field_simp
  rw [← fderiv_apply_newtonDir_div_localNorm]
  exact div_le_of_le_mul₀ (localNorm_nonneg _ _ _) (by positivity)
    ((le_abs_self _).trans (hbound _))

end SelfConcordantOn

/-- **The full Newton step** (Nesterov, Theorem 5.2.2, (5.2.6)). If `f` is self-concordant on `U`,
tends to infinity at the frontier of `U`, and its Newton decrement `λ(x)` at `x ∈ U` is less than
`1`, then the Newton point `x₊` lies in `U` and `λ(x₊) ≤ (λ(x) / (1 - λ(x)))²`. -/
theorem newtonMap_mem_and_newtonDecrement_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hf : SelfConcordantOn f U)
    (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop) {x : E} (hx : x ∈ U)
    (hlam : newtonDecrement f x < 1) :
    newtonMap (fderiv ℝ f) x ∈ U ∧
      newtonDecrement f (newtonMap (fderiv ℝ f) x) ≤
        (newtonDecrement f x / (1 - newtonDecrement f x)) ^ 2 :=
  ⟨hf.newtonMap_mem hbar hx hlam,
    hf.newtonDecrement_newtonMap_le hx (hf.newtonMap_mem hbar hx hlam) hlam⟩

end TauCeti
