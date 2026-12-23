/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Real powers of norms and of extended norms

A weighted geometric-mean bound `‖x‖ ≤ c ‖x₀‖ ^ (1 - θ) ‖x₁‖ ^ θ`, for `c ≥ 0` and `0 ≤ θ ≤ 1`,
holds for the norms exactly when it holds for the extended norms
(`TauCeti.enorm_le_ofReal_mul_rpow_mul_rpow_iff`). Interpolation inequalities on the intersection
of a compatible couple have this form, and Hölder's inequality takes them for extended norms.

An even power of the extended norm of a real number `x` is that power of `x`
(`Real.eNorm_pow_of_even`), which turns a bound on an even moment into one on an extended norm.
-/

public section

namespace TauCeti

/-- A weighted geometric-mean bound `‖x‖ ≤ c ‖x₀‖ ^ (1 - θ) ‖x₁‖ ^ θ`, for `c ≥ 0` and
`0 ≤ θ ≤ 1`, holds for the extended norms exactly when it holds for the norms. -/
theorem enorm_le_ofReal_mul_rpow_mul_rpow_iff {E E₀ E₁ : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup E₀] [SeminormedAddGroup E₁] {c θ : ℝ} (hc : 0 ≤ c)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {x : E} {x₀ : E₀} {x₁ : E₁} :
    ‖x‖ₑ ≤ ENNReal.ofReal c * (‖x₀‖ₑ ^ (1 - θ) * ‖x₁‖ₑ ^ θ) ↔
      ‖x‖ ≤ c * (‖x₀‖ ^ (1 - θ) * ‖x₁‖ ^ θ) := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.2 hθ.2),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ.1, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff (by positivity)]

/-- For `n` even, the `n`-th power of the extended norm of a real number `x` is `x ^ n`. -/
theorem _root_.Real.eNorm_pow_of_even (x : ℝ) {n : ℕ} (hn : Even n) :
    ‖x‖ₑ ^ n = ENNReal.ofReal (x ^ n) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), hn.pow_abs]

end TauCeti
