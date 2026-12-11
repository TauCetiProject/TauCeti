/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exponential bounds on the upper half-plane

An exponential growth bound with real rate `k` on the upper half-plane (typically at `i∞`), in
the form `exp (2 π k Im z / w)` or `exp (k Im z)`, remains valid after increasing `k`. This
monotonicity feeds the independence of a cusp Laurent expansion from the chosen growth bound, and
the closure properties of exponential growth conditions such as that defining weak forms. Every
bound `O(exp (c Im z))` is also a bound `O(exp (2 π k Im z / w))` with an integer rate `k`, for
any `w > 0` (`TauCeti.UpperHalfPlane.exists_isBigO_exp_div`): the form of the growth condition at
a cusp of width `w`.

-/

public section

open UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- An exponential growth bound `O(exp (C · Im z))` on `ℍ` remains valid after increasing the
real rate `C`. -/
theorem isBigO_exp_mul_im_of_le {E : Type*} [Norm E] {l : Filter ℍ} {C C' : ℝ} (hCC' : C ≤ C')
    {f : ℍ → E} (hf : f =O[l] fun z ↦ Real.exp (C * z.im)) :
    f =O[l] fun z ↦ Real.exp (C' * z.im) :=
  hf.trans <| Asymptotics.isBigO_of_le _ fun z ↦ by
    simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hCC' z.im_pos.le

/-- An exponential growth bound on `ℍ` remains valid after increasing its real rate. Since the
comparison holds pointwise, this works along any filter, in particular `atImInfty`. -/
theorem isBigO_exp_of_le {E : Type*} [Norm E] {l : Filter ℍ} {w : ℝ} (hw : 0 ≤ w)
    {k k' : ℝ} (hkk' : k ≤ k') {f : ℍ → E}
    (hf : f =O[l] fun z ↦ Real.exp (2 * Real.pi * k * z.im / w)) :
    f =O[l] fun z ↦ Real.exp (2 * Real.pi * k' * z.im / w) := by
  have hrate (c : ℝ) (z : ℍ) : 2 * Real.pi * c * z.im / w = 2 * Real.pi * c / w * z.im := by
    ring
  simp only [hrate] at hf ⊢
  exact isBigO_exp_mul_im_of_le (div_le_div_of_nonneg_right (by gcongr) hw) hf

/-- **An exponential growth bound has an integer rate.** For `w > 0`, a bound `O(exp (c · Im z))`
on `ℍ` is a bound `O(exp (2 π k Im z / w))` for an integer `k`, namely `k = ⌈c w / (2 π)⌉`. -/
theorem exists_isBigO_exp_div {E : Type*} [Norm E] {l : Filter ℍ} {c w : ℝ} (hw : 0 < w)
    {f : ℍ → E} (hf : f =O[l] fun z ↦ Real.exp (c * z.im)) :
    ∃ k : ℤ, f =O[l] fun z ↦ Real.exp (2 * Real.pi * k * z.im / w) := by
  refine ⟨⌈c * w / (2 * Real.pi)⌉, ?_⟩
  have hc : c ≤ 2 * Real.pi * ⌈c * w / (2 * Real.pi)⌉ / w := by
    rw [le_div_iff₀ hw, ← div_le_iff₀' (by positivity)]
    exact Int.le_ceil _
  have hrate (k : ℝ) (z : ℍ) : 2 * Real.pi * k * z.im / w = 2 * Real.pi * k / w * z.im := by
    ring
  simp only [hrate]
  exact isBigO_exp_mul_im_of_le hc hf

end TauCeti.UpperHalfPlane
