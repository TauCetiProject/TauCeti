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
* `SchwartzMap.exists_norm_le_mul_one_add_norm_rpow`: for every real `r` there is `C` with
  `‖f x‖ ≤ C (1 + ‖x‖) ^ r`.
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

/-- For every real `r` there is `C` with `‖f x‖ ≤ C (1 + ‖x‖) ^ r` for all `x`. -/
theorem exists_norm_le_mul_one_add_norm_rpow (f : 𝓢(E, F)) (r : ℝ) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ r := by
  obtain ⟨C, hC, h⟩ := f.exists_norm_le_mul_one_add_norm_pow_inv (E' := E) ⌈-r⌉₊
  refine ⟨C, fun x ↦ (h 1 x x (one_mul _).ge).trans ?_⟩
  rw [one_pow, mul_one, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  gcongr
  · linarith [norm_nonneg x]
  · linarith [Nat.le_ceil (-r)]

end SchwartzMap
