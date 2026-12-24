/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.LocalNorm
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Convex.Star
import TauCeti.Analysis.ODE.Gronwall.Power

/-!
# Comparison of the Hessians of a self-concordant function

Let `f` be self-concordant on `U`, let `x ∈ U`, and let `r = |h|ₓ` be the local norm of a direction
`h` at `x`. Along the line through `x` in the direction `h`, the local norm of `h` satisfies, for
`s ≥ 0` with `x + s h ∈ U`,

`r / (1 + s r) ≤ |h|_{x + s h}`, and `|h|_{x + s h} ≤ r / (1 - s r)` if `s r < 1`.

If `x + h ∈ U` and `r < 1`, then the Hessians of `f` at `x` and at `x + h` differ by at most a
factor `1 / (1 - r)²`: for every direction `g`,

`(1 - r)² D²f(x)[g, g] ≤ D²f(x + h)[g, g] ≤ D²f(x)[g, g] / (1 - r)²`.

The Hessian may be degenerate, and `f` need not tend to infinity at the frontier of `U`.

## Main results

* `TauCeti.SelfConcordantOn.localNorm_add_smul_le`,
  `TauCeti.SelfConcordantOn.le_localNorm_add_smul`: the two bounds on `|h|_{x + s h}`.
* `TauCeti.SelfConcordantOn.hessian_comparison`: the comparison of the Hessians.
* `TauCeti.SelfConcordantOn.mul_localNorm_le_localNorm_add`,
  `TauCeti.SelfConcordantOn.mul_localNorm_add_le_localNorm`: the same comparison for local norms,
  `(1 - r) |g|ₓ ≤ |g|_{x + h}` and `(1 - r) |g|_{x + h} ≤ |g|ₓ`, for every `r`.
* `TauCeti.SelfConcordantOn.fderiv_fderiv_add_self_pos`: a direction of positive curvature
  `D²f(x)[v, v] > 0` stays one after a step with `r < 1`.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, item I, (2.2), p. 20, with the proof on pp. 20–22.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, (9.46),
  p. 501, for the two bounds along the line.
-/

public section

open Set

namespace TauCeti.SelfConcordantOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x h : E}

/-- **The local norm along a line, from above.** If `x, x + s h ∈ U`, `0 ≤ s` and `s |h|ₓ < 1`,
then the local norm of `h` at `x + s h` is at most `|h|ₓ / (1 - s |h|ₓ)`. -/
theorem localNorm_add_smul_le (hf : SelfConcordantOn f U) (hx : x ∈ U) {s : ℝ} (hs : 0 ≤ s)
    (hxs : x + s • h ∈ U) (hr : s * localNorm f x h < 1) :
    localNorm f (x + s • h) h ≤ localNorm f x h / (1 - s * localNorm f x h) := by
  have hU {t : ℝ} (ht : t ∈ Icc 0 s) : x + t • h ∈ U :=
    (hf.convex.starConvex hx).add_smul_mem_of_le hxs ht.1 ht.2
  have hd (t : ℝ) (ht : t ∈ Icc 0 s) :=
    (hf.differentiableAt_fderiv_fderiv (hU ht)).hasDerivAt_fderiv_fderiv_apply_line h h
  -- `φ t = D²f(x + t h)[h, h]` satisfies `φ' ≤ 2 φ ^ (3 / 2)`, a power Grönwall inequality.
  have key := rpow_le_div_one_sub_of_deriv_le_mul_rpow (q := 1 / 2) (C := 2) hs (by norm_num)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf.fderiv_fderiv_self_nonneg (hU ht) h)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      have := (le_abs_self _).trans
        (hf.abs_fderiv_fderiv_fderiv_le (hU (Ioo_subset_Icc_self ht)) h)
      convert this using 3
      norm_num)
  simp only [← Real.sqrt_eq_rpow, zero_smul, add_zero, ← localNorm_def] at key
  simpa using key (by simpa using hr)

/-- **The local norm along a line, from below.** If `x, x + s h ∈ U` and `0 ≤ s`, then the local
norm of `h` at `x + s h` is at least `|h|ₓ / (1 + s |h|ₓ)`. -/
theorem le_localNorm_add_smul (hf : SelfConcordantOn f U) (hx : x ∈ U) {s : ℝ} (hs : 0 ≤ s)
    (hxs : x + s • h ∈ U) :
    localNorm f x h / (1 + s * localNorm f x h) ≤ localNorm f (x + s • h) h := by
  have h0 := localNorm_nonneg f x h
  rw [div_le_iff₀ (by positivity)]
  rcases lt_or_ge (s * localNorm f (x + s • h) h) 1 with h1 | h1
  · -- The direction `-h` leads back from `x + s h` to `x`.
    have := hf.localNorm_add_smul_le (h := -h) hxs hs (by simpa using hx) (by simpa using h1)
    simp only [localNorm_neg, smul_neg, add_neg_cancel_right] at this
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0, localNorm_nonneg f (x + s • h) h]

/-- If `x, x + s h ∈ U`, `0 ≤ s` and `s r < 1`, where `r = |h|ₓ`, then the function
`ψ(s) = D²f(x + s h)[g, g]` satisfies `|(1 - s r) ψ'(s)| ≤ 2 r ψ(s)`. -/
private theorem abs_one_sub_mul_third_le (hf : SelfConcordantOn f U) (hx : x ∈ U) (g : E) {s : ℝ}
    (hs : 0 ≤ s) (hxs : x + s • h ∈ U) (hr : s * localNorm f x h < 1) :
    |(1 - s * localNorm f x h) * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + s • h) h g g| ≤
      2 * localNorm f x h * fderiv ℝ (fderiv ℝ f) (x + s • h) g g := by
  have h1 : (1 - s * localNorm f x h) * localNorm f (x + s • h) h ≤ localNorm f x h := by
    rw [← le_div_iff₀' (sub_pos.2 hr)]
    exact hf.localNorm_add_smul_le hx hs hxs hr
  have h2 := hf.abs_third_le_localNorm hxs h g g
  rw [mul_assoc _ (localNorm f _ g), ← sq, hf.sq_localNorm hxs] at h2
  have h3 := hf.fderiv_fderiv_self_nonneg hxs g
  rw [abs_mul, abs_of_pos (sub_pos.2 hr)]
  linarith [mul_le_mul_of_nonneg_left h2 (sub_pos.2 hr).le, mul_le_mul_of_nonneg_right h1 h3]

/-- **Hessian comparison** (Nemirovski, §2.2, (2.2)). If `f` is self-concordant on `U`,
`x, x + h ∈ U` and `r = |h|ₓ < 1`, then
`(1 - r)² D²f(x)[g, g] ≤ D²f(x + h)[g, g] ≤ D²f(x)[g, g] / (1 - r)²` for every direction `g`. -/
theorem hessian_comparison (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (hr : localNorm f x h < 1) (g : E) :
    (1 - localNorm f x h) ^ 2 * fderiv ℝ (fderiv ℝ f) x g g ≤
        fderiv ℝ (fderiv ℝ f) (x + h) g g ∧
      fderiv ℝ (fderiv ℝ f) (x + h) g g ≤
        fderiv ℝ (fderiv ℝ f) x g g / (1 - localNorm f x h) ^ 2 := by
  set r := localNorm f x h
  have hU {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : x + s • h ∈ U := hf.convex.add_smul_mem hx hxh hs
  have hpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 - s * r := by
    linarith [mul_le_of_le_one_left (localNorm_nonneg f x h) hs.2]
  set ψ : ℝ → ℝ := fun s ↦ fderiv ℝ (fderiv ℝ f) (x + s • h) g g with hψdef
  set ψ' : ℝ → ℝ := fun s ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + s • h) h g g
  have hψ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt ψ (ψ' s) s :=
    (hf.differentiableAt_fderiv_fderiv (hU hs)).hasDerivAt_fderiv_fderiv_apply_line g g
  have hrate {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |(1 - s * r) * ψ' s| ≤ 2 * r * ψ s :=
    hf.abs_one_sub_mul_third_le hx g hs.1 (hU hs) (by linarith [hpos hs])
  have hlin (s : ℝ) : HasDerivAt (fun s ↦ (1 - s * r) ^ 2) (-(2 * (1 - s * r) * r)) s := by
    simpa using (((hasDerivAt_id s).mul_const r).const_sub 1).fun_pow 2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · -- The derivative of `ψ / (1 - s r) ^ 2` is `(1 - s r) ((1 - s r) ψ' + 2 r ψ) / (1 - s r) ^ 4`.
    have hm := monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hψ hs).fun_div (hlin s) (pow_pos (hpos hs) 2).ne') fun s hs ↦ by
        have hs := interior_subset hs
        have := mul_nonneg (hpos hs).le (neg_le_iff_add_nonneg'.1 (abs_le.1 (hrate hs)).1)
        exact div_nonneg (by linarith) (sq_nonneg _)
    simpa only [hψdef, zero_smul, one_smul, add_zero, zero_mul, one_mul, sub_zero, one_pow, div_one,
      le_div_iff₀' (pow_pos (sub_pos.2 hr) 2)] using hm h0 h1 zero_le_one
  · -- The derivative of `(1 - s r) ^ 2 ψ` is `(1 - s r) ((1 - s r) ψ' - 2 r ψ)`.
    have hm := antitoneOn_of_hasDerivAt_nonpos (convex_Icc 0 1)
      (fun s hs ↦ (hlin s).fun_mul (hψ hs)) fun s hs ↦ by
        have hs := interior_subset hs
        have := mul_nonneg (hpos hs).le (sub_nonneg.2 (abs_le.1 (hrate hs)).2)
        linarith
    have := hm h0 h1 zero_le_one
    simp only [hψdef, zero_smul, one_smul, add_zero, zero_mul, one_mul, sub_zero, one_pow] at this
    rwa [le_div_iff₀' (pow_pos (sub_pos.2 hr) 2)]

/-- **Local norms after a step, from below.** If `f` is self-concordant on `U`, `x, x + h ∈ U` and
`r = |h|ₓ`, then `(1 - r) |g|ₓ ≤ |g|_{x + h}` for every direction `g`. For `r < 1` this is the
square root of the lower half of `TauCeti.SelfConcordantOn.hessian_comparison`; for `1 ≤ r` the
left side is nonpositive. -/
theorem mul_localNorm_le_localNorm_add (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (g : E) : (1 - localNorm f x h) * localNorm f x g ≤ localNorm f (x + h) g := by
  rcases le_or_gt 1 (localNorm f x h) with hr | hr
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) (localNorm_nonneg f x g)).trans
      (localNorm_nonneg f (x + h) g)
  rw [localNorm_def f x g, localNorm_def f (x + h) g, ← Real.sqrt_sq (sub_pos.2 hr).le,
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (hf.hessian_comparison hx hxh hr g).1

/-- **Local norms after a step, from above.** If `f` is self-concordant on `U`, `x, x + h ∈ U` and
`r = |h|ₓ`, then `(1 - r) |g|_{x + h} ≤ |g|ₓ` for every direction `g`. For `r < 1` this is the
square root of the upper half of `TauCeti.SelfConcordantOn.hessian_comparison`; for `1 ≤ r` the
left side is nonpositive. -/
theorem mul_localNorm_add_le_localNorm (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (g : E) : (1 - localNorm f x h) * localNorm f (x + h) g ≤ localNorm f x g := by
  rcases le_or_gt 1 (localNorm f x h) with hr | hr
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) (localNorm_nonneg f (x + h) g)).trans
      (localNorm_nonneg f x g)
  rw [localNorm_def f x g, localNorm_def f (x + h) g, ← Real.sqrt_sq (sub_pos.2 hr).le,
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt
    ((le_div_iff₀' (pow_pos (sub_pos.2 hr) 2)).1 (hf.hessian_comparison hx hxh hr g).2)

/-- If the Hessian of a self-concordant function at `x` is positive in a direction `v`, that is,
`0 < D²f(x)[v, v]`, then so is the Hessian at `x + h`, for a step `h` with `x + h ∈ U` and
`|h|ₓ < 1`. In particular, positive definiteness survives such a step. This follows from the lower
half of `TauCeti.SelfConcordantOn.hessian_comparison`. -/
theorem fderiv_fderiv_add_self_pos (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (hr : localNorm f x h < 1) {v : E} (hv : 0 < fderiv ℝ (fderiv ℝ f) x v v) :
    0 < fderiv ℝ (fderiv ℝ f) (x + h) v v :=
  (mul_pos (pow_pos (sub_pos.2 hr) 2) hv).trans_le (hf.hessian_comparison hx hxh hr v).1

end TauCeti.SelfConcordantOn
