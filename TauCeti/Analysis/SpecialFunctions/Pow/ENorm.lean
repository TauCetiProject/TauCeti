/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Real powers of norms and of extended norms

A weighted geometric-mean bound `‖x‖ ≤ c ‖x₀‖ ^ (1 - θ) ‖x₁‖ ^ θ`, for `c ≥ 0` and `0 ≤ θ ≤ 1`,
holds for the norms exactly when it holds for the extended norms
(`TauCeti.enorm_le_ofReal_mul_rpow_mul_rpow_iff`). Interpolation inequalities on the intersection
of a compatible couple have this form, and Hölder's inequality takes them for extended norms.
Likewise a linear bound `‖a‖ ≤ M ‖b‖` with `M : ℝ≥0` holds for the norms exactly when it holds
for the extended norms (`TauCeti.enorm_le_coe_mul_enorm_iff`). For `r ≥ 0` the number
`(‖x‖ ^ 2) ^ (r / 2)` is `‖x‖ₑ ^ r` in `ℝ≥0∞` (`TauCeti.ofReal_norm_sq_rpow_div_two`).

A bound `‖u‖ ≤ A dist(x, x') ^ β (a + b)` on an increment, such as that of a singular kernel between
two poles `x` and `x'`, gives the same bound for the extended norm and the extended distance
(`TauCeti.eNorm_le_mul_edist_rpow_mul_add`). Hölder conditions are stated in extended distances.

For `s ≥ 0` the product `‖x‖ₑ ^ s * ‖x + z‖ₑ ^ (-s)` is at most
`2 ^ s * (1 + ‖z‖ₑ ^ s * ‖x + z‖ₑ ^ (-s))` (`TauCeti.enorm_rpow_mul_enorm_add_rpow_neg_le`). This
moves the weight from `x` to `z` in estimates of negative powers of the norm of a translate.
-/

public section

open scoped NNReal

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

/-- A linear bound `‖a‖ ≤ M ‖b‖`, for `M : ℝ≥0`, holds for the extended norms exactly when it
holds for the norms. -/
theorem enorm_le_coe_mul_enorm_iff {E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]
    (a : E) (b : F) (M : ℝ≥0) : ‖a‖ₑ ≤ M * ‖b‖ₑ ↔ ‖a‖ ≤ M * ‖b‖ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]

/-- For `r ≥ 0` the real power `(‖x‖ ^ 2) ^ (r / 2)` is `‖x‖ₑ ^ r` in `ℝ≥0∞`. -/
theorem ofReal_norm_sq_rpow_div_two {E : Type*} [SeminormedAddGroup E] (x : E) {r : ℝ}
    (hr : 0 ≤ r) : ENNReal.ofReal ((‖x‖ ^ 2) ^ (r / 2)) = ‖x‖ₑ ^ r := by
  rw [Real.sq_rpow_div_two (norm_nonneg _), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr,
    ofReal_norm]

/-- A bound `‖u‖ ≤ A dist(x, x') ^ β (a + b)` on a norm passes to the extended norm and the extended
distance. The exponent `β` and the numbers `a` and `b` can have any sign. -/
theorem eNorm_le_mul_edist_rpow_mul_add {X E : Type*} [PseudoMetricSpace X] [SeminormedAddGroup E]
    {x x' : X} {u : E} {A : ℝ≥0} {a b β : ℝ} (h : ‖u‖ ≤ A * dist x x' ^ β * (a + b)) :
    ‖u‖ₑ ≤ A * edist x x' ^ β * (ENNReal.ofReal a + ENNReal.ofReal b) := by
  have hd : ENNReal.ofReal (dist x x' ^ β) ≤ edist x x' ^ β := by
    rw [edist_dist]
    rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h0 | h0
    · rcases le_or_gt 0 β with hβ | hβ
      · exact (ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ).ge
      · simp [← h0, ENNReal.zero_rpow_of_neg hβ]
    · exact (ENNReal.ofReal_rpow_of_pos h0).ge
  calc ‖u‖ₑ ≤ ENNReal.ofReal (A * dist x x' ^ β * (a + b)) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h
    _ = A * ENNReal.ofReal (dist x x' ^ β) * ENNReal.ofReal (a + b) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul A.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by gcongr; exact ENNReal.ofReal_add_le

/-- For `s ≥ 0`, `‖x‖ ^ s * ‖x + z‖ ^ (-s) ≤ 2 ^ s * (1 + ‖z‖ ^ s * ‖x + z‖ ^ (-s))`, with extended
norms and powers in `ℝ≥0∞`. -/
theorem enorm_rpow_mul_enorm_add_rpow_neg_le {E : Type*} [SeminormedAddGroup E] {s : ℝ}
    (hs : 0 ≤ s) (x z : E) :
    ‖x‖ₑ ^ s * ‖x + z‖ₑ ^ (-s) ≤ 2 ^ s * (1 + ‖z‖ₑ ^ s * ‖x + z‖ₑ ^ (-s)) := by
  have h : ‖x‖ₑ ≤ ‖x + z‖ₑ + ‖z‖ₑ := by simpa using eNorm_sub_le (a := x + z) (b := z)
  calc ‖x‖ₑ ^ s * ‖x + z‖ₑ ^ (-s)
      ≤ 2 ^ s * (‖x + z‖ₑ ^ s + ‖z‖ₑ ^ s) * ‖x + z‖ₑ ^ (-s) := by
        gcongr
        exact (ENNReal.rpow_le_rpow h hs).trans
          (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hs)
    _ = 2 ^ s * (‖x + z‖ₑ ^ s * ‖x + z‖ₑ ^ (-s) + ‖z‖ₑ ^ s * ‖x + z‖ₑ ^ (-s)) := by ring
    _ ≤ 2 ^ s * (1 + ‖z‖ₑ ^ s * ‖x + z‖ₑ ^ (-s)) := by
        gcongr
        rw [ENNReal.rpow_neg]
        exact ENNReal.mul_inv_le_one _

end TauCeti
