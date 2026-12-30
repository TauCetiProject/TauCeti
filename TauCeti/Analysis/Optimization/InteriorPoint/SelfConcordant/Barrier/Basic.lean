/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.LocalNorm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.ODE.Gronwall.Power

/-!
# Self-concordant barriers

A *`ν`-self-concordant barrier* for an open convex set `U` of a real normed space is a
self-concordant function `F` on `U` whose first derivative is controlled by its second:

`DF(x)[v] ^ 2 ≤ ν * D²F(x)[v, v]` for every `x ∈ U` and every `v`.

The parameter `ν` governs the complexity of path-following methods. As for
`TauCeti.SelfConcordantOn`, the blow-up of `F` at the frontier of `U` is not part of the
definition; results that need it assume it separately.

The main result is the *barrier inequality*: for `ν > 0` and `x, y ∈ U`,
`DF(x)[y - x] < ν`. Along the segment from `x` to `y` the function `φ s = DF(x + s (y - x))[y - x]`
satisfies `φ ^ 2 ≤ ν * φ'`, and a function with this property on `[0, 1]` has `φ 0 < ν`
(`TauCeti.mul_sub_lt_of_sq_le_mul_hasDerivAt`).

It follows that for `ν ≥ 0`, a continuous linear functional `c` and `t > 0`, a minimizer `xt` of
`t c + F` over `U` satisfies `c xt - c y ≤ ν / t` for every `y ∈ U`. For a given `y` it is enough
that `xt ∈ U` minimizes `t c + F` over the segment from `xt` to `y`.

## Main definitions

* `TauCeti.IsSelfConcordantBarrier F U ν`: `F` is a `ν`-self-concordant barrier for `U`.

## Main results

* `TauCeti.IsSelfConcordantBarrier.fderiv_sub_lt`: the barrier inequality
  `DF(x)[y - x] < ν` for `ν > 0` and `x, y ∈ U`.
* `TauCeti.IsSelfConcordantBarrier.fderiv_sub_le`: the non-strict form `DF(x)[y - x] ≤ ν` for
  `ν ≥ 0` and `x, y ∈ U`.
* `TauCeti.IsSelfConcordantBarrier.sub_le_div_of_isMinOn_segment`: for `ν ≥ 0`, a continuous
  linear functional `c` and `t > 0`, if `x ∈ U` minimizes `t c + F` over the segment from `x` to
  `y ∈ U`, then `c x - c y ≤ ν / t`.
* `TauCeti.centralPath_gap`: for `ν ≥ 0`, a continuous linear functional `c` and `t > 0`, a
  minimizer `xt` of `t c + F` over `U` satisfies `c xt - c y ≤ ν / t` for every `y ∈ U`.
* `TauCeti.IsSelfConcordantBarrier.abs_fderiv_apply_le_sqrt_mul_localNorm`: the barrier condition
  in terms of the local norm, `|DF(x)[v]| ≤ √ν |v|ₓ`.
* `TauCeti.isSelfConcordantBarrier_iff_sq_deriv_le`: on the real line the barrier condition is
  `F' x ^ 2 ≤ ν * F'' x`.
* `TauCeti.isSelfConcordantBarrier_neg_log`: `-log` is a `1`-self-concordant barrier for
  `(0, ∞)`.
* `TauCeti.IsSelfConcordantBarrier.fderiv_apply_eq_zero`: the first derivative of a barrier
  vanishes in every direction in which the second derivative vanishes; in particular the identity
  of `ℝ` is a barrier for no `ν` (`TauCeti.not_isSelfConcordantBarrier_id`).
* `TauCeti.IsSelfConcordantBarrier.mono_param`, `TauCeti.IsSelfConcordantBarrier.mono`: the
  parameter may be increased, and the set may be shrunk to an open convex subset.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018: Definition 5.3.2, p. 369, in the form (5.3.6), Example 5.3.1,
  p. 370, Theorem 5.3.7, (5.3.10), p. 375, and Theorem 5.3.10, (5.3.23), p. 379.
-/

public section

open Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {U : Set E} {ν : ℝ}

/-- `F` is a *`ν`-self-concordant barrier* for `U`: it is self-concordant on `U`, and
`DF(x)[v] ^ 2 ≤ ν * D²F(x)[v, v]` for every `x ∈ U` and every direction `v` (Nesterov,
Definition 5.3.2 in the form (5.3.6)). The blow-up at the frontier of `U` is not part of the
definition. -/
structure IsSelfConcordantBarrier (F : E → ℝ) (U : Set E) (ν : ℝ) : Prop
    extends SelfConcordantOn F U where
  sq_fderiv_le : ∀ x ∈ U, ∀ v : E, fderiv ℝ F x v ^ 2 ≤ ν * fderiv ℝ (fderiv ℝ F) x v v

theorem isSelfConcordantBarrier_iff : IsSelfConcordantBarrier F U ν ↔ SelfConcordantOn F U ∧
    ∀ x ∈ U, ∀ v : E, fderiv ℝ F x v ^ 2 ≤ ν * fderiv ℝ (fderiv ℝ F) x v v :=
  ⟨fun h ↦ ⟨h.toSelfConcordantOn, h.sq_fderiv_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsSelfConcordantBarrier

/-- A `ν`-self-concordant barrier is a `ν'`-self-concordant barrier for every `ν' ≥ ν`. -/
theorem mono_param {ν' : ℝ} (h : IsSelfConcordantBarrier F U ν) (hν : ν ≤ ν') :
    IsSelfConcordantBarrier F U ν' :=
  ⟨h.toSelfConcordantOn, fun x hx v ↦ (h.sq_fderiv_le x hx v).trans
    (mul_le_mul_of_nonneg_right hν (h.fderiv_fderiv_self_nonneg hx v))⟩

/-- A self-concordant barrier for `U` is one, with the same parameter, for every open convex
subset of `U`. -/
theorem mono {V : Set E} (h : IsSelfConcordantBarrier F U ν) (hV : IsOpen V) (hVc : Convex ℝ V)
    (hVU : V ⊆ U) : IsSelfConcordantBarrier F V ν :=
  ⟨h.toSelfConcordantOn.mono hV hVc hVU, fun x hx v ↦ h.sq_fderiv_le x (hVU hx) v⟩

/-- The first derivative of a self-concordant barrier vanishes in every direction in which its
second derivative vanishes. -/
theorem fderiv_apply_eq_zero (h : IsSelfConcordantBarrier F U ν) {x : E} (hx : x ∈ U) {v : E}
    (hv : fderiv ℝ (fderiv ℝ F) x v v = 0) : fderiv ℝ F x v = 0 := by
  have h2 := h.sq_fderiv_le x hx v
  rw [hv, mul_zero] at h2
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))

/-- The barrier condition in terms of the local norm: `|DF(x)[v]| ≤ √ν |v|ₓ` for `x ∈ U` and every
direction `v`. For `ν < 0` this says that the derivative vanishes on `U`. -/
theorem abs_fderiv_apply_le_sqrt_mul_localNorm (h : IsSelfConcordantBarrier F U ν) {x : E}
    (hx : x ∈ U) (v : E) : |fderiv ℝ F x v| ≤ √ν * localNorm F x v := by
  rw [localNorm_def, ← Real.sqrt_mul' ν (h.fderiv_fderiv_self_nonneg hx v)]
  exact Real.abs_le_sqrt (h.sq_fderiv_le x hx v)

/-- **The barrier inequality.** For a `ν`-self-concordant barrier `F` for `U` with `ν > 0`, and
`x, y ∈ U`, the derivative of `F` at `x` in the direction `y - x` is less than `ν`. -/
theorem fderiv_sub_lt (h : IsSelfConcordantBarrier F U ν) (hν : 0 < ν) {x y : E} (hx : x ∈ U)
    (hy : y ∈ U) : fderiv ℝ F x (y - x) < ν := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (y - x) ∈ U := fun s hs ↦
    h.convex.add_smul_sub_mem hx hy hs
  -- The derivative in the direction `y - x`, along the segment from `x` to `y`.
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (x + s • (y - x)) (y - x))
        (fderiv ℝ (fderiv ℝ F) (x + s • (y - x)) (y - x) (y - x)) s := fun s hs ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) s := by
      simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hmem s hs))).hasFDerivAt_fderiv_apply
      (by norm_num) (y - x)).comp_hasDerivAt s hline
  have hlt := mul_sub_lt_of_sq_le_mul_hasDerivAt zero_le_one hν
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
    fun s hs ↦ h.sq_fderiv_le _ (hmem s (Ioo_subset_Icc_self hs)) (y - x)
  rwa [zero_smul, add_zero, sub_zero, mul_one] at hlt

/-- **The barrier inequality, non-strict form.** For a `ν`-self-concordant barrier `F` for `U`
with `ν ≥ 0`, and `x, y ∈ U`, the derivative of `F` at `x` in the direction `y - x` is at most
`ν`. Unlike `TauCeti.IsSelfConcordantBarrier.fderiv_sub_lt`, this allows `ν = 0`. -/
theorem fderiv_sub_le (h : IsSelfConcordantBarrier F U ν) (hν : 0 ≤ ν) {x y : E} (hx : x ∈ U)
    (hy : y ∈ U) : fderiv ℝ F x (y - x) ≤ ν :=
  le_of_forall_gt_imp_ge_of_dense fun _ hμ ↦
    ((h.mono_param hμ.le).fderiv_sub_lt (hν.trans_lt hμ) hx hy).le

/-- Let `F` be a `ν`-self-concordant barrier for `U` with `ν ≥ 0`, let `c` be a continuous linear
functional and `t > 0`. If `x ∈ U` minimizes `t c + F` over the segment from `x` to `y ∈ U`, then
`c x - c y ≤ ν / t`. -/
theorem sub_le_div_of_isMinOn_segment (h : IsSelfConcordantBarrier F U ν) (hν : 0 ≤ ν)
    (c : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 < t) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hmin : IsMinOn (fun z ↦ t * c z + F z) (segment ℝ x y) x) : c x - c y ≤ ν / t := by
  have hF := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt
    (by norm_num)).hasFDerivAt
  -- The derivative of `t c + F` at `x` is nonnegative in the direction `y - x`.
  have h0 := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    ((t • c).hasFDerivAt.add hF).hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset Subset.rfl)
  simp only [add_apply, smul_apply, smul_eq_mul, map_sub] at h0
  have hle := h.fderiv_sub_le hν hx hy
  rw [map_sub] at hle
  rw [le_div_iff₀ ht]
  linarith

end IsSelfConcordantBarrier

/-- **The gap on the central path.** Let `F` be a `ν`-self-concordant barrier for `U` with
`ν ≥ 0`, let `c` be a continuous linear functional and `t > 0`, and let `xt ∈ U` minimize
`t c + F` over `U`. Then `c xt - c y ≤ ν / t` for every `y ∈ U` (Nesterov, Theorem 5.3.10,
(5.3.23)). -/
theorem centralPath_gap (h : IsSelfConcordantBarrier F U ν) (hν : 0 ≤ ν) (c : E →L[ℝ] ℝ)
    {t : ℝ} (ht : 0 < t) {xt : E} (hxt : xt ∈ U) (hmin : IsMinOn (fun x ↦ t * c x + F x) U xt) :
    ∀ y ∈ U, c xt - c y ≤ ν / t := fun _ hy ↦
  h.sub_le_div_of_isMinOn_segment hν c ht hxt hy
    (hmin.of_subset (h.convex.segment_subset hxt hy))

/-- **Self-concordant barriers on the real line.** A function `f` on `U ⊆ ℝ` is a
`ν`-self-concordant barrier for `U` exactly when it is self-concordant on `U` and
`f' x ^ 2 ≤ ν * f'' x` for every `x ∈ U`. -/
theorem isSelfConcordantBarrier_iff_sq_deriv_le {f : ℝ → ℝ} {U : Set ℝ} :
    IsSelfConcordantBarrier f U ν ↔
      SelfConcordantOn f U ∧ ∀ x ∈ U, deriv f x ^ 2 ≤ ν * deriv (deriv f) x := by
  rw [isSelfConcordantBarrier_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · have h1 := h 1
    rwa [fderiv_fderiv_apply_one_one, fderiv_apply_one_eq_deriv] at h1
  · rw [fderiv_fderiv_apply_eq_smul_iteratedDeriv]
    simp only [fderiv_eq_smul_deriv, iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul]
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr h)]

/-- **`-log` is a `1`-self-concordant barrier** for `(0, ∞)`, with equality in the barrier
condition: its first and second derivatives are `-1 / x` and `1 / x ^ 2` (Nesterov,
Example 5.3.1). -/
theorem isSelfConcordantBarrier_neg_log :
    IsSelfConcordantBarrier (fun x : ℝ ↦ -Real.log x) (Ioi 0) 1 := by
  refine isSelfConcordantBarrier_iff_sq_deriv_le.2 ⟨selfConcordantOn_neg_log, fun x _ ↦ ?_⟩
  have h1 : deriv (fun x : ℝ ↦ -Real.log x) = fun x ↦ -x⁻¹ :=
    funext fun x ↦ by rw [deriv.fun_neg, Real.deriv_log']
  simp [h1, deriv.fun_neg, deriv_inv, inv_pow]

/-- The identity of `ℝ` is a self-concordant barrier for no parameter `ν`: a nonconstant linear
function has vanishing second derivative and nonvanishing first derivative (Nesterov,
Example 5.3.1). -/
theorem not_isSelfConcordantBarrier_id (ν : ℝ) :
    ¬IsSelfConcordantBarrier (fun x : ℝ ↦ x) univ ν := by
  intro h
  have hid : fderiv ℝ (fun x : ℝ ↦ x) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ :=
    funext fun _ ↦ fderiv_fun_id
  have h0 := h.fderiv_apply_eq_zero (mem_univ (0 : ℝ)) (v := 1) (by simp [hid])
  simp at h0

end TauCeti
