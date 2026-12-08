/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.MeanValue.RiccatiInequality
import TauCeti.Analysis.Calculus.SecondDerivative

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
(`mul_sub_lt_of_sq_le_mul_hasDerivAt`).

## Main definitions

* `TauCeti.IsSelfConcordantBarrier F U ν`: `F` is a `ν`-self-concordant barrier for `U`.

## Main results

* `TauCeti.IsSelfConcordantBarrier.fderiv_sub_lt`: the barrier inequality
  `DF(x)[y - x] < ν` for `ν > 0` and `x, y ∈ U`.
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
  · rw [fderiv_eq_smul_deriv, fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_succ,
      iteratedDeriv_one, smul_eq_mul, smul_eq_mul, mul_pow, mul_left_comm, sq v]
    exact mul_le_mul_of_nonneg_left h (mul_self_nonneg v)

/-- **`-log` is a `1`-self-concordant barrier** for `(0, ∞)`, with equality in the barrier
condition: its first and second derivatives are `-1 / x` and `1 / x ^ 2` (Nesterov,
Example 5.3.1). -/
theorem isSelfConcordantBarrier_neg_log :
    IsSelfConcordantBarrier (fun x : ℝ ↦ -Real.log x) (Ioi 0) 1 := by
  refine isSelfConcordantBarrier_iff_sq_deriv_le.2 ⟨selfConcordantOn_neg_log, fun x _ ↦ ?_⟩
  have h1 : deriv (fun x : ℝ ↦ -Real.log x) = fun x ↦ -x⁻¹ :=
    funext fun x ↦ by rw [deriv.fun_neg, Real.deriv_log']
  rw [h1, deriv.fun_neg, deriv_inv, neg_neg, one_mul, neg_sq, inv_pow]

/-- The identity of `ℝ` is a self-concordant barrier for no parameter `ν`: a nonconstant linear
function has vanishing second derivative and nonvanishing first derivative (Nesterov,
Example 5.3.1). -/
theorem not_isSelfConcordantBarrier_id (ν : ℝ) :
    ¬IsSelfConcordantBarrier (fun x : ℝ ↦ x) univ ν := by
  intro h
  have hid : fderiv ℝ (fun x : ℝ ↦ x) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ :=
    funext fun _ ↦ fderiv_fun_id
  have h0 := h.fderiv_apply_eq_zero (mem_univ (0 : ℝ)) (v := 1) (by simp [hid])
  rw [hid] at h0
  exact one_ne_zero h0

end TauCeti
