/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.Multiquadratic.Quadratic.RootDiscr

/-!
# The lower root-discriminant bound at the theta-chain scale

The imaginary quadratic subfield from an auxiliary prime bounds the host's root discriminant
from below. A power lower bound for the logarithm of the auxiliary prime then makes the root
discriminant exceed the square of the real degree, which is polynomially bounded in the scale.
-/

public section

open Filter Real
open scoped Topology

namespace TauCeti

/-- Uniformly in the host, the auxiliary radicand and the degree `f`, a polynomial bound for `f`
and a power lower bound for `log d` imply `f² ≤ rd(E)` when `E` contains `√(-d)` with `d`
squarefree. In a CM host one takes `f` to be the degree of the maximal real subfield. -/
theorem eventually_sq_le_rootDiscr_of_auxiliary_radicand {c A : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (E : Type*) [Field E] [NumberField E] (f d : ℕ),
      Squarefree d → (f : ℝ) ≤ C * x ^ A → x ^ c ≤ log (d : ℝ) →
      (∃ z : E, z ^ 2 = algebraMap ℤ E (-(d : ℤ))) →
      (f : ℝ) ^ 2 ≤ _root_.NumberField.rootDiscr E := by
  let B := max (A + 1) 0
  have hpow := eventually_const_mul_rpow_le_rpow (b := A + 1) (by linarith) C
  have hlog := ((isLittleO_log_rpow_atTop hc).const_mul_left (4 * B)).eventuallyLE
  filter_upwards [eventually_ge_atTop (1 : ℝ), hpow, hlog] with x hx hxpow hxlog
    E _ _ f d hsf hf hd ⟨z, hz⟩
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hxlog' : 4 * B * log x ≤ x ^ c :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx₀.le c)]
      using hxlog)
  have hd₀ : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, (rpow_pos_of_pos hx₀ c).not_ge] at hd
  have hf' : (f : ℝ) ≤ x ^ B :=
    (hf.trans hxpow).trans (rpow_le_rpow_of_exponent_le hx (le_max_left ..))
  have hf₄ : (f : ℝ) ^ 4 ≤ d := calc
    _ ≤ (x ^ B) ^ (4 : ℕ) := by gcongr
    _ = x ^ (4 * B) := by rw [← rpow_mul_natCast hx₀.le, Nat.cast_ofNat, mul_comm B]
    _ ≤ _ := (log_le_log_iff (rpow_pos_of_pos hx₀ _) (by exact_mod_cast hd₀)).mp (by
      rw [log_rpow hx₀]; exact hxlog'.trans hd)
  have hdiscr : (d : ℝ) ≤ |(Multiquadratic.fundamentalDiscriminant (-(d : ℤ)) : ℝ)| := by
    by_cases hm : (-(d : ℤ)) % 4 = 1
    · simp [Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hm]
    · have hdnonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      simp only [Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hm, Int.cast_mul,
        Int.cast_neg, Int.cast_natCast, abs_mul, abs_neg, Int.cast_ofNat]
      rw [abs_of_nonneg hdnonneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
  have hsf' : Squarefree (-(d : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hsf)
  have hroot := Multiquadratic.sqrt_abs_fundamentalDiscriminant_le_rootDiscr_of_sq_eq hsf' hz
  have hsqrt : (f : ℝ) ^ 2 ≤ √(d : ℝ) :=
    (le_sqrt (sq_nonneg _) (Nat.cast_nonneg d)).mpr (by simpa only [← pow_mul] using hf₄)
  exact hsqrt.trans ((sqrt_le_sqrt hdiscr).trans hroot)

end TauCeti
