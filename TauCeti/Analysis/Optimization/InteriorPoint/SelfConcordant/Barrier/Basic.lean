/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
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

## Main definitions

* `TauCeti.IsSelfConcordantBarrier F U ν`: `F` is a `ν`-self-concordant barrier for `U`.

## Main results

* `TauCeti.IsSelfConcordantBarrier.fderiv_sub_lt`: the barrier inequality
  `DF(x)[y - x] < ν` for `ν > 0` and `x, y ∈ U`.
* `TauCeti.IsSelfConcordantBarrier.fderiv_sub_le_of_mem_closure`: the barrier inequality
  `DF(x)[w - x] ≤ ν` for `ν ≥ 0`, `x ∈ U` and `w` in the closure of `U`.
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
  p. 370, and Theorem 5.3.7, (5.3.10), p. 375.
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

/-- **The barrier inequality up to the closure.** For a `ν`-self-concordant barrier `F` for `U`
with `ν ≥ 0`, a point `x ∈ U` and a point `w` in the closure of `U`, the derivative of `F` at `x`
in the direction `w - x` is at most `ν`.

Here `ν` may be `0`, and then `DF(x) = 0`. The hypothesis `0 ≤ ν` cannot be dropped: the constant
function `0` is a `ν`-barrier for every real `ν`, and at `w = x` the conclusion reads `0 ≤ ν`. -/
theorem fderiv_sub_le_of_mem_closure (h : IsSelfConcordantBarrier F U ν) (hν : 0 ≤ ν) {x w : E}
    (hx : x ∈ U) (hw : w ∈ closure U) : fderiv ℝ F x (w - x) ≤ ν := by
  rcases hν.eq_or_lt with rfl | hν
  · have h2 := h.sq_fderiv_le x hx (w - x)
    rw [zero_mul] at h2
    exact (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))).le
  by_contra hlt
  push Not at hlt
  have ha : 0 < fderiv ℝ F x (w - x) := hν.trans hlt
  -- The point at which the inequality `fderiv_sub_lt` is applied: `x + (ν / a) (w - x)`.
  have hs : ν / fderiv ℝ F x (w - x) < 1 := (div_lt_one ha).2 hlt
  have hmem : x + (ν / fderiv ℝ F x (w - x)) • (w - x) ∈ U := by
    have := h.convex.add_smul_sub_mem_interior' hw (h.isOpen.interior_eq.symm ▸ hx)
      (t := 1 - ν / fderiv ℝ F x (w - x)) ⟨by linarith, by have := div_pos hν ha; linarith⟩
    rw [h.isOpen.interior_eq] at this
    convert this using 1
    simp only [sub_smul, smul_sub, one_smul]
    abel
  have hlt' := h.fderiv_sub_lt hν hx hmem
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, div_mul_cancel₀ ν ha.ne'] at hlt'
  exact lt_irrefl _ hlt'

end IsSelfConcordantBarrier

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
