/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Polynomial decay of Schwartz functions along a Peetre-type inequality

A Schwartz function `f` satisfies `‖f y‖ ≤ C (1 + ‖y‖) ^ (-k)` for every `k`. In applications the
point `y` is often a perturbation of another point `v`, for instance `y = x + ℓ` with `x` in a
ball (summing over a lattice), or `y = a • z` with `a` in a compact set of dilations, and one wants
the decay in terms of `v` instead. A Peetre-type inequality `1 + ‖v‖ ≤ A (1 + ‖y‖)` transfers the
bound, at the cost of a factor `A ^ k`; the point `v` may live in any seminormed group.

## Main statements

* `SchwartzMap.exists_norm_le_mul_one_add_norm_pow_inv`: there is `C ≥ 0` with
  `‖f y‖ ≤ C A ^ k (1 + ‖v‖) ^ (-k)` whenever `1 + ‖v‖ ≤ A (1 + ‖y‖)`.
* `SchwartzMap.eNorm_le_ofReal_mul_ofReal_one_add_norm_rpow_neg`: the decay at the point itself,
  `‖f x‖ₑ ≤ C (1 + ‖x‖) ^ (-k)` with `C = 2 ^ k (‖f‖_{0,0} + ‖f‖_{k,0})` for the seminorms
  `‖f‖_{j,0} = SchwartzMap.seminorm ℝ j 0 f`.
* `SchwartzMap.exists_norm_le_mul_one_add_norm_rpow`: for every real exponent `s` there is `C`
  with `‖f y‖ ≤ C (1 + ‖y‖) ^ s`, the form of the decay hypotheses on functions that are not
  assumed Schwartz.
-/

public section

namespace SchwartzMap

open scoped SchwartzMap

variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [SeminormedAddCommGroup E']

/-- **Polynomial decay of a Schwartz function, transferred along a Peetre-type inequality.** For
every `k` there is `C ≥ 0` such that `‖f y‖ ≤ C * A ^ k * (1 + ‖v‖)^(-k)` whenever
`1 + ‖v‖ ≤ A * (1 + ‖y‖)`, for a point `v` of any seminormed group. -/
theorem exists_norm_le_mul_one_add_norm_pow_inv (f : 𝓢(E, F)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (y : E) (v : E'), 1 + ‖v‖ ≤ A * (1 + ‖y‖) →
      ‖f y‖ ≤ C * A ^ k * ((1 + ‖v‖) ^ k)⁻¹ := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, (1 + ‖y‖) ^ k * ‖f y‖ ≤ C :=
    ⟨_, fun y ↦ by
      simpa using f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl y⟩
  refine ⟨C, le_trans (by positivity) (hC 0), fun A y v hv ↦ ?_⟩
  -- The premise forces `A > 0`, since both `1 + ‖v‖` and `1 + ‖y‖` are positive.
  have hA : 0 ≤ A := by nlinarith [norm_nonneg v, norm_nonneg y]
  have hpos : 0 < (1 + ‖v‖) ^ k := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖f y‖ * (1 + ‖v‖) ^ k
      ≤ ‖f y‖ * (A ^ k * (1 + ‖y‖) ^ k) := by
        rw [← mul_pow]
        gcongr
    _ = A ^ k * ((1 + ‖y‖) ^ k * ‖f y‖) := by ring
    _ ≤ A ^ k * C := by gcongr; exact hC y
    _ = C * A ^ k := mul_comm _ _

/-- A Schwartz function is bounded by a multiple of the radial profile `(1 + ‖x‖) ^ (-k)`, with a
constant given by its `(0, 0)` and `(k, 0)` seminorms. -/
theorem eNorm_le_ofReal_mul_ofReal_one_add_norm_rpow_neg (f : 𝓢(E, F)) (k : ℕ) (x : E) :
    ‖f x‖ₑ ≤
      ENNReal.ofReal (2 ^ k * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ k 0 f)) *
        ENNReal.ofReal ((1 + ‖x‖) ^ (-(k : ℝ))) := by
  have hx : 0 ≤ (1 + ‖x‖) ^ (-(k : ℝ)) := by positivity
  rw [← ENNReal.ofReal_mul' hx, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := k) (norm_nonneg x)
    (norm_nonneg _) (f.norm_le_seminorm ℝ x) (by simpa using f.norm_pow_mul_le_seminorm ℝ k x)

/-- **Power decay of a Schwartz function with a real exponent.** For every `s : ℝ` there is `C`
such that `‖f y‖ ≤ C * (1 + ‖y‖) ^ s` for all `y`. -/
theorem exists_norm_le_mul_one_add_norm_rpow (f : 𝓢(E, F)) (s : ℝ) :
    ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ s := by
  obtain ⟨C, hC₀, hC⟩ := f.exists_norm_le_mul_one_add_norm_pow_inv (E' := E) ⌈-s⌉₊
  refine ⟨C, fun y ↦ ?_⟩
  have h1 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  calc ‖f y‖ ≤ C * ((1 + ‖y‖) ^ ⌈-s⌉₊)⁻¹ := by simpa using hC 1 y y (by simp)
    _ = C * (1 + ‖y‖) ^ (-(⌈-s⌉₊ : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    _ ≤ C * (1 + ‖y‖) ^ s :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [Nat.le_ceil (-s)])) hC₀

end SchwartzMap
