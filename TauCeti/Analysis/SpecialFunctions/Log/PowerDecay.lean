/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic decay at exponentially large arguments

Decay faster than every inverse power of the logarithm becomes power decay at all arguments
whose logarithms are bounded below by a positive power of the reference scale, even with a
fixed additive loss in that lower bound.
-/

public section

open Filter Real

namespace TauCeti

/-- An inverse-logarithmic power bound with exponent `B` gives an upper bound `x^r` at all
positive arguments `y` with `log y ≥ x^δ - 1`, provided `r ≥ -δ B / 2` and `δ > 0`. -/
theorem eventually_abs_le_rpow_of_log_rpow_decay {f : ℝ → ℝ} {B : ℕ} {δ r : ℝ} (hδ : 0 < δ)
    (hBr : -(δ / 2) * (B : ℝ) ≤ r) (hf : ∀ᶠ y : ℝ in atTop, |f y| ≤ log y ^ (-(B : ℝ))) :
    ∀ᶠ x : ℝ in atTop, ∀ y > 0, x ^ δ - 1 ≤ log y → |f y| ≤ x ^ r := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hf
  let A' := max A 1
  have hA' : 0 < A' := zero_lt_one.trans_le (le_max_right ..)
  have hp : ∀ᶠ x : ℝ in atTop, log A' + 1 ≤ x ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop _
  have hq : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (δ / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℝ), hp, hq] with x hx hp hq
  intro y hy hxy
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hAy : A' ≤ y := (log_le_log_iff hA' hy).mp (by linarith)
  have hxlog : x ^ (δ / 2) ≤ log y := by
    have he : x ^ δ = (x ^ (δ / 2)) ^ 2 := by
      rw [← rpow_mul_natCast hx₀, (by push_cast; ring : δ / 2 * (2 : ℕ) = δ)]
    rw [he] at hxy
    nlinarith only [hxy, hq, mul_nonneg (sub_nonneg.mpr hq)
      (by linarith only [hq] : 0 ≤ x ^ (δ / 2) + 1)]
  calc
    |f y| ≤ log y ^ (-(B : ℝ)) := hA y ((le_max_left ..).trans hAy)
    _ ≤ (x ^ (δ / 2)) ^ (-(B : ℝ)) :=
      rpow_le_rpow_of_nonpos (by positivity) hxlog (neg_nonpos.mpr (Nat.cast_nonneg B))
    _ ≤ x ^ r := by
      rw [← rpow_mul hx₀, mul_neg, ← neg_mul]
      exact rpow_le_rpow_of_exponent_le hx hBr

/-- Suppose `f` and `g` both decay as `log y ^ (-B)` at infinity. If `δ > 0` and
`r > -δ B / 2 + max α 0`, then for all sufficiently large `x` the weighted error
`|f y| + L * |g y|` is at most `x ^ r`, uniformly over positive `y` with
`log y ≥ x ^ δ - 1` and weights `L ≤ x ^ α + 1`. -/
theorem eventually_abs_add_mul_abs_le_rpow_of_log_rpow_decay {f g : ℝ → ℝ} {B : ℕ}
    {δ α r : ℝ} (hδ : 0 < δ) (hBr : -(δ / 2) * (B : ℝ) + max α 0 < r)
    (hf : ∀ᶠ y : ℝ in atTop, |f y| ≤ log y ^ (-(B : ℝ)))
    (hg : ∀ᶠ y : ℝ in atTop, |g y| ≤ log y ^ (-(B : ℝ))) :
    ∀ᶠ x : ℝ in atTop, ∀ y > 0, x ^ δ - 1 ≤ log y → ∀ L ≤ x ^ α + 1,
      |f y| + L * |g y| ≤ x ^ r := by
  let s := -(δ / 2) * (B : ℝ)
  let a := max α 0
  have hgap : 0 < r - (a + s) := sub_pos.mpr ((add_comm a s).trans_lt hBr)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hgap).eventually_ge_atTop 3,
    eventually_abs_le_rpow_of_log_rpow_decay hδ (le_refl s) hf,
    eventually_abs_le_rpow_of_log_rpow_decay hδ (le_refl s) hg] with x hx hthree hfx hgx
  intro y hy hxy L hL
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have ha : 1 ≤ x ^ a := one_le_rpow hx (le_max_right α 0)
  have hL' : L ≤ x ^ a + 1 :=
    hL.trans (add_le_add_left (rpow_le_rpow_of_exponent_le hx (le_max_left α 0)) 1)
  calc
    _ ≤ x ^ s + (x ^ a + 1) * x ^ s :=
      add_le_add (hfx y hy hxy) ((mul_le_mul_of_nonneg_right hL' (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hgx y hy hxy) (by positivity)))
    _ = (x ^ a + 2) * x ^ s := by ring
    _ ≤ (x ^ (r - (a + s)) * x ^ a) * x ^ s :=
      mul_le_mul_of_nonneg_right
        ((by linarith only [ha] : x ^ a + 2 ≤ 3 * x ^ a).trans
          (mul_le_mul_of_nonneg_right hthree (by positivity))) (by positivity)
    _ = x ^ r := by
      rw [mul_assoc, ← rpow_add hxpos, ← rpow_add hxpos, sub_add_cancel]

end TauCeti
