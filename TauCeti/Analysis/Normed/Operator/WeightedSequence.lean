/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Vanishing of weighted bilateral sequences

The theorem `TauCeti.eq_zero_of_tendsto_norm_mul_pow_of_backward_recurrence` shows that a
bilateral sequence `a : ℤ → E` vanishes if its weights `‖a n‖ * r ^ n` for `n : ℕ`
tend to zero at a positive radius with `‖T‖ ≤ r ^ d` and it satisfies
`a k = q ^ (k + d) • T (a (k + d))`
for a continuous linear map `T`, a positive step `d`, and `‖q‖ ≤ 1`. The theorem
`eqOn_zero_of_differentiableOn_rescale_mul_eq_pow_smul` applies this result to Laurent coefficients
of holomorphic solutions of `X(qz)B = z^d A X(z)` on `ℂˣ`.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]
  {q : 𝕜} {T : E →L[𝕜] E} {d : ℕ} {a : ℤ → E}

open Filter Topology

/-- A backward recurrence of positive step forces a bilateral sequence to vanish when the
nonnegative coefficients decay after weighting by a positive radius with `‖T‖ ≤ r ^ d`. -/
theorem eq_zero_of_tendsto_norm_mul_pow_of_backward_recurrence (hq : ‖q‖ ≤ 1) (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) (hT : ‖T‖ ≤ r ^ d)
    (ha : Tendsto (fun n : ℕ ↦ ‖a n‖ * r ^ n) atTop (𝓝 0))
    (hrec : ∀ k : ℤ, a k = q ^ (k + d) • T (a (k + d))) : ∀ k : ℤ, a k = 0 := by
  let w (i : ℤ) := if 0 ≤ i then ‖a i‖ * r ^ i.toNat else 0
  have hw : Tendsto w cofinite (𝓝 0) := by
    rw [Int.cofinite_eq, tendsto_sup]
    constructor
    · exact tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun i hi ↦
        (ite_eq_right hi.not_ge).symm)
    · have hnat : Tendsto Int.toNat atTop atTop :=
        tendsto_atTop.2 fun n ↦ (eventually_ge_atTop (n : ℤ)).mono fun i hi ↦ by omega
      exact (ha.comp hnat).congr' ((eventually_ge_atTop 0).mono fun i hi ↦ by
        simp [w, hi])
  have hstep (i : ℤ) (hi : 0 ≤ i) : ‖w i‖ ≤ ‖w (i + d)‖ := by
    have hid : 0 ≤ i + d := by omega
    have hq' : ‖q‖ ^ (i + d) ≤ 1 := by
      rw [← Int.toNat_of_nonneg hid, zpow_natCast]
      exact pow_le_one₀ (norm_nonneg _) hq
    simp only [w, ite_eq_left hi, ite_eq_left hid, Real.norm_of_nonneg
      (show 0 ≤ ‖a i‖ * r ^ i.toNat by positivity), Real.norm_of_nonneg
      (show 0 ≤ ‖a (i + d)‖ * r ^ (i + d : ℤ).toNat by positivity)]
    rw [hrec i, norm_smul, norm_zpow, show (i + d : ℤ).toNat = i.toNat + d by omega, pow_add]
    calc
      _ ≤ 1 * (r ^ d * ‖a (i + d)‖) * r ^ i.toNat := by
        gcongr
        exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
      _ = _ := by ring
  have hshift (N : ℕ) : ∀ m : ℤ, 0 ≤ m + N * d → a m = 0 := by
    induction N with
    | zero =>
      intro m hm
      have hm' : 0 ≤ m := by simpa using hm
      have hz := eq_zero_of_tendsto_cofinite_of_norm_le_step hw (n := m)
        (show (d : ℤ) ≠ 0 by omega) fun k ↦ by
          rw [add_mul, one_mul, ← add_assoc]
          exact hstep _ (by positivity)
      simpa [w, hm', hr.ne'] using hz
    | succ N ih =>
      intro m hm; rw [hrec m, ih (m + d) (by push_cast at hm; linarith), map_zero, smul_zero]
  intro k
  exact hshift (-k).toNat k
    (by nlinarith [Int.self_le_toNat (-k), show (1 : ℤ) ≤ d by exact_mod_cast hd])

end TauCeti
