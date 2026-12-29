/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.OrderAtInfty
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Analysis.Analytic.Order

/-!
# Analytic order and q-expansion order

The formal order of the q-expansion of an upper-half-plane function equals the analytic
order of its cusp function at zero, whenever that cusp function is analytic there. This
comparison applies both to periodic functions and to twisted functions used to construct
Laurent expansions at cusps, including the zero germ with infinite order.

Mathlib's `UpperHalfPlane.analyticOrderAt_eq_qExpansion_order` is the special case of a periodic,
holomorphic function bounded at infinity, where analyticity of the cusp function is automatic.
For such a function, Mathlib's `UpperHalfPlane.orderAtInfty_eq_qExpansion_order` relates the
order at `i ∞` to the order of the `q`-expansion; this file reads off the latter as a natural
number from the former. Exponential decay at `i ∞` likewise bounds the order of the
`q`-expansion from below, with boundedness at `i ∞` following from the decay.

## References

* [Mathlib PR #39083](https://github.com/leanprover-community/mathlib4/pull/39083)
  (Chris Birkbeck) — the upstream draft from which the order comparison is ported.
-/

public noncomputable section

open UpperHalfPlane

open scoped Manifold

namespace TauCeti

variable {h : ℝ}

/-- The order of the `q`-expansion equals the analytic order of the `cuspFunction` at `0`. -/
lemma qExpansion_order_eq_analyticOrderAt_cuspFunction {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    (qExpansion h f).order = analyticOrderAt (cuspFunction h f) 0 := by
  refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf, PowerSeries.nat_le_order_iff]
  simp [qExpansion_coeff, Nat.factorial_ne_zero]

/-- If an `h`-periodic holomorphic function bounded at `i ∞` has order `n / h` at `i ∞`, then
its `q`-expansion at period `h` vanishes to order exactly `n`. -/
lemma qExpansion_order_eq_of_orderAtInfty_eq {f : ℍ → ℂ} {n : ℕ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (hf : orderAtInfty f = ((n / h : ℝ) : EReal)) :
    (qExpansion h f).order = n := by
  rw [orderAtInfty_eq_qExpansion_order hh hfper hfhol hfbdd,
    EReal.div_eq_iff (by simp) (by simp) (by simpa using hh.ne')] at hf
  have : ((qExpansion h f).order : EReal) = ((n : ℕ∞) : EReal) := by
    simpa [← EReal.coe_mul, hh.ne'] using hf
  exact_mod_cast this

open Asymptotics in
/-- If an `h`-periodic holomorphic function decays at `i ∞` like `exp(-2π R Im τ)` for a period
`h > 0`, then the order of its `q`-expansion at period `h` exceeds every natural number strictly
below `h R`. -/
theorem qExpansion_order_gt_of_isBigO_exp {f : ℍ → ℂ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h) (hfhol : MDiff f) {R : ℝ}
    (hdecay : f =O[atImInfty] fun τ ↦ Real.exp (-2 * Real.pi * R * τ.im)) {N : ℕ}
    (hN : (N : ℝ) < h * R) :
    (N : ℕ∞) < (qExpansion h f).order := by
  have hR : 0 < R := pos_of_mul_pos_right ((Nat.cast_nonneg N).trans_lt hN) hh.le
  have hdecay' : f =O[atImInfty] fun τ ↦ Real.exp (-(2 * Real.pi * τ.im * R)) :=
    hdecay.congr_right fun τ ↦ by ring_nf
  have hfbdd : IsBoundedAtImInfty f := hdecay'.trans <| isBigO_of_le _ fun τ ↦ by
    simp only [Real.norm_eq_abs, Real.abs_exp, Pi.one_apply, abs_one, Real.exp_le_one_iff,
      neg_nonpos]
    exact mul_nonneg (mul_nonneg Real.two_pi_pos.le τ.im_pos.le) hR.le
  have horder := le_orderAtInfty_of_isBigO hdecay'
  rw [orderAtInfty_eq_qExpansion_order hh hfper hfhol hfbdd] at horder
  have hN' : (N : ℝ) / h < R := (div_lt_iff₀ hh).mpr (by rwa [mul_comm])
  have hlt := (EReal.coe_lt_coe hN').trans_le horder
  rw [EReal.coe_div, EReal.coe_natCast] at hlt
  have hlt' := (EReal.strictMono_div_right_of_pos (EReal.coe_pos.mpr hh)
    (EReal.coe_ne_top h)).lt_iff_lt.mp hlt
  exact ENat.natCast_lt_toENNReal.mp (EReal.natCast_lt_ennrealToEReal.mp hlt')

end TauCeti
