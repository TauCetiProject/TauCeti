/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.DualLocalNorm
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative.Symmetric
import TauCeti.Analysis.Convex.Star
import TauCeti.Analysis.ODE.Gronwall.Power
import TauCeti.NumericalAnalysis.Galerkin.WellPosedness

/-!
# Comparison of the Hessians of a self-concordant function

Let `f` be self-concordant on `U`, let `x ∈ U`, and let `r = |h|ₓ` be the local norm of a direction
`h` at `x`. Along the line through `x` in the direction `h`, the local norm of `h` satisfies, for
`s ≥ 0` with `x + s h ∈ U`,

`r / (1 + s r) ≤ |h|_{x + s h}`, and `|h|_{x + s h} ≤ r / (1 - s r)` if `s r < 1`.

If `x + h ∈ U` and `r < 1`, then the Hessians of `f` at `x` and at `x + h` differ by at most a
factor `1 / (1 - r)²`: for every direction `g`,

`(1 - r)² D²f(x)[g, g] ≤ D²f(x + h)[g, g] ≤ D²f(x)[g, g] / (1 - r)²`.

Consequently the dual local norms at the two points differ by at most a factor `1 / (1 - r)`, and
the Hessian is invertible at every point of `U` if it is invertible at one of them.

The Hessian may be degenerate, and `f` need not tend to infinity at the frontier of `U`.

## Main results

* `TauCeti.SelfConcordantOn.localNorm_add_smul_le`,
  `TauCeti.SelfConcordantOn.le_localNorm_add_smul`: the two bounds on `|h|_{x + s h}`.
* `TauCeti.SelfConcordantOn.hessian_comparison`: the comparison of the Hessians.
* `TauCeti.SelfConcordantOn.localNorm_comparison`: the local norms at `x` and at `x + h` differ by
  at most a factor `1 / (1 - |h|ₓ)`.
* `TauCeti.SelfConcordantOn.isInvertible_fderiv_fderiv_iff`: the Hessian is invertible at one point
  of `U` if and only if it is invertible at another.
* `TauCeti.SelfConcordantOn.dualLocalNorm_comparison`: the comparison of the dual local norms.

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

/-- **Invertibility of the Hessian is constant.** If `f` is self-concordant on `U`, then its second
derivative is invertible at one point of `U` if and only if it is invertible at every other. -/
theorem isInvertible_fderiv_fderiv_iff (hf : SelfConcordantOn f U) {y : E} (hx : x ∈ U)
    (hy : y ∈ U) :
    (fderiv ℝ (fderiv ℝ f) x).IsInvertible ↔ (fderiv ℝ (fderiv ℝ f) y).IsInvertible := by
  -- `U` is connected, so it suffices to compare nearby points, where `|y - x|ₓ < 1`.
  refine hf.convex.isPreconnected.induction₂ (fun x y ↦ (fderiv ℝ (fderiv ℝ f) x).IsInvertible ↔
    (fderiv ℝ (fderiv ℝ f) y).IsInvertible) (fun x hx ↦ ?_) (fun _ _ _ _ _ _ ↦ Iff.trans)
    (fun _ _ _ _ ↦ Iff.symm) hx hy
  have hcont : Continuous fun y ↦ localNorm f x (y - x) := by
    simp only [localNorm_def]
    fun_prop
  have hnear : ∀ᶠ y in nhds x, localNorm f x (y - x) < 1 :=
    (hcont.tendsto x).eventually_lt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with y hy hr
  have hxy : x + (y - x) ∈ U := by rwa [add_sub_cancel]
  have hc : 0 < (1 - localNorm f x (y - x)) ^ 2 := pow_pos (sub_pos.2 hr) 2
  have hle := hf.hessian_comparison hx hxy hr
  rw [add_sub_cancel] at hle
  exact ⟨fun hH ↦ hH.of_mul_apply_self_le (isSymmSndFDerivAt f _).eq
      (hf.fderiv_fderiv_self_nonneg hx) hc fun g ↦ (hle g).1,
    fun hH ↦ hH.of_mul_apply_self_le (isSymmSndFDerivAt f _).eq
      (hf.fderiv_fderiv_self_nonneg hy) hc fun g ↦ (le_div_iff₀' hc).1 (hle g).2⟩

/-- **Comparison of dual local norms.** If `f` is self-concordant on `U`, `x, x + h ∈ U` and
`r = |h|ₓ < 1`, then `(1 - r) |s|⋆ₓ ≤ |s|⋆_{x + h} ≤ |s|⋆ₓ / (1 - r)` for every continuous linear
functional `s`. Where the second derivatives are not invertible, all three are `0`. -/
theorem dualLocalNorm_comparison (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (hr : localNorm f x h < 1) (s : E →L[ℝ] ℝ) :
    (1 - localNorm f x h) * dualLocalNorm f x s ≤ dualLocalNorm f (x + h) s ∧
      dualLocalNorm f (x + h) s ≤ dualLocalNorm f x s / (1 - localNorm f x h) := by
  have hr0 : 0 < 1 - localNorm f x h := sub_pos.2 hr
  have hiff := hf.isInvertible_fderiv_fderiv_iff hx hxh
  by_cases hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible
  swap
  · simp [hH, ← hiff]
  have hle := hf.localNorm_comparison hx hxh hr
  rw [← le_inv_mul_iff₀ hr0, div_eq_inv_mul]
  exact ⟨dualLocalNorm_le_mul_of_localNorm_le (hiff.1 hH) (hf.fderiv_fderiv_self_nonneg hxh)
      (fun v ↦ (hle v).2.trans_eq (div_eq_inv_mul _ _)) s,
    dualLocalNorm_le_mul_of_localNorm_le hH (hf.fderiv_fderiv_self_nonneg hx)
      (fun v ↦ (le_inv_mul_iff₀ hr0).2 (hle v).1) s⟩

end TauCeti.SelfConcordantOn
