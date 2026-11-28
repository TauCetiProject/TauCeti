/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Size bounds for thin theta-chain windows

At scale `x`, the least base weight is `exp (x ^ ε) / (|A| * exp (x ^ (ε / 3)))`.
The radius of a thin congruence window includes the rounded depth term `⌊2b / ℓ*⌋₊`.
Since `ℓ* = mb / D`, the factor `b` cancels in that term and the radius grows only
polynomially. The resulting size bound holds at one common threshold for all the
polynomially bounded rank and weight choices, including those at different translates.

The depth normalization is that of `Formalism.BasicNotions.LevelStarExponents.lStar`
in [Levent Alpöge's formalization](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalRingCardinality/DataParams.lean).
-/

public section

open Filter Real

namespace TauCeti.ThetaLift

/-- The width factor in the thin-window budget is uniformly bounded in the input size `u`.
The stretched-exponential weight scale `b` does not enter the bound. -/
private theorem thinWindow_width_le {u y : ℝ} {A k m t N Sc η : ℕ} (b : ℝ) (hu : 1 ≤ u)
    (hA : (A : ℝ) ≤ u) (hk : (k : ℝ) ≤ u) (ht : (t : ℝ) ≤ u)
    (hN : (N : ℝ) ≤ u) (hSc : (Sc : ℝ) ≤ u) (hη : (η : ℝ) ≤ u) (hy : y ∈ Set.Icc 0 u) :
    let D := (A : ℝ) * (t : ℝ) ^ 2 * (N + (t : ℝ)) * y ^ 2 +
      (k : ℝ) * (A : ℝ) ^ 2 * (Sc + (t : ℝ) + y)
    Sc + 2 * (η : ℝ) + 2 * (⌊2 * b / (m * b / D)⌋₊ : ℝ) + t + y + 4 ≤ 29 * u ^ 6 := by
  intro D
  obtain ⟨hy₀, hy⟩ := hy
  have hD : D ≤ 5 * u ^ 6 := calc
    D = ((A : ℝ) * (t : ℝ) ^ 2 * y ^ 2) * (N + t) + (k * (A : ℝ) ^ 2) * (Sc + t + y) := by
      dsimp [D]
      ring
    _ ≤ (u * u ^ 2 * u ^ 2) * (u + u) + (u * u ^ 2) * (u + u + u) := by gcongr
    _ = 2 * u ^ 6 + 3 * u ^ 4 := by ring
    _ ≤ 5 * u ^ 6 := by linarith [pow_le_pow_right₀ hu (by decide : (4 : ℕ) ≤ 6)]
  have hσ : (⌊2 * b / (m * b / D)⌋₊ : ℝ) ≤ 10 * u ^ 6 := by
    by_cases hb : b = 0
    · simp only [hb, mul_zero, zero_div, Nat.floor_zero, Nat.cast_zero]
      positivity
    rw [div_div_eq_mul_div, mul_right_comm 2 b D, mul_div_mul_right _ _ hb]
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · simp only [Nat.cast_zero, div_zero, Nat.floor_zero]
      positivity
    have hD₀ : 0 ≤ D := by dsimp [D]; positivity
    have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm₁
    refine (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) hD₀) hm₀.le)).trans
      ((div_le_iff₀ hm₀).2 ?_)
    exact (by linarith : 2 * D ≤ 10 * u ^ 6).trans (le_mul_of_one_le_right (by positivity) hm₁)
  have hu6 : u ≤ u ^ 6 := by simpa using pow_le_pow_right₀ hu (by decide : (1 : ℕ) ≤ 6)
  linarith [hSc.trans hu6, hη.trans hu6, ht.trans hu6, hy.trans hu6, one_le_pow₀ hu (n := 6)]

/-- Thin-window size inequality at the stretched-exponential scales of a theta chain.
The threshold works for every choice of the input ranks and weights bounded by `x ^ C`.
Here `A` is the order of the host subgroup, `m` the chain length, `r` the target rank,
`N` the last ambient rank, `t` the rank step, `Sc` the cloud size, and `η` the separation
width. The depth threshold `ℓ` and its rounded contribution are computed at that same scale. -/
theorem eventually_thinWindow_budget {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (A k m r t N Sc η : ℕ),
      0 < A → 0 < m →
      (A : ℝ) ≤ x ^ C → (k : ℝ) ≤ x ^ C → (r : ℝ) ≤ x ^ C →
      (t : ℝ) ≤ x ^ C → (N : ℝ) ≤ x ^ C → (Sc : ℝ) ≤ x ^ C → (η : ℝ) ≤ x ^ C →
      let b := exp (x ^ ε)
      let w := b / ((A : ℝ) * exp (x ^ (ε / 3)))
      let D := (A : ℝ) * (t : ℝ) ^ 2 * (N + (t : ℝ)) * (x ^ ε) ^ 2 +
        (k : ℝ) * (A : ℝ) ^ 2 * (Sc + (t : ℝ) + x ^ ε)
      let ℓ := m * b / D
      x * r * (Sc + 2 * (η : ℝ) + 2 * (⌊2 * b / ℓ⌋₊ : ℝ) + t + x ^ ε + 4) ≤ m * w := by
  let c := max ε C
  have hpoly := ((isLittleO_rpow_exp_pos_mul_atTop ((1 + 8 * c) / ε)
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto (tendsto_rpow_atTop hε)).const_mul_left (29 : ℝ)
  have hlow := (tendsto_rpow_atTop (div_pos hε (by norm_num : (0 : ℝ) < 3))).eventually_ge_atTop 2
  filter_upwards [hpoly.eventuallyLE, hlow, eventually_ge_atTop (1 : ℝ)] with x hp hlow hx
  intro A k m r t N Sc η hA hm hAb hkb hrb htb hNb hScb hηb b w D ℓ
  let u := x ^ c
  have hu : 1 ≤ u := one_le_rpow hx (hε.le.trans (le_max_left ..))
  have hCu : x ^ C ≤ u := rpow_le_rpow_of_exponent_le hx (le_max_right ..)
  have hy : x ^ ε ≤ u := rpow_le_rpow_of_exponent_le hx (le_max_left ..)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hwidth := thinWindow_width_le (y := x ^ ε) (m := m) b hu (hAb.trans hCu) (hkb.trans hCu)
    (htb.trans hCu) (hNb.trans hCu) (hScb.trans hCu) (hηb.trans hCu) ⟨by positivity, hy⟩
  -- Spend at most half of the larger exponential on the smaller scale.
  have hhalf : x ^ (ε / 3) ≤ (1 / 2) * x ^ ε := by
    have hcube : (x ^ (ε / 3)) ^ (3 : ℕ) = x ^ ε := by
      rw [← rpow_mul_natCast hx₀.le]
      congr 1
      norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (sq_nonneg (x ^ (ε / 3)))]
  have hdom : 29 * x * u ^ 8 ≤ exp (x ^ ε - x ^ (ε / 3)) := calc
    _ = 29 * (x ^ ε) ^ ((1 + 8 * c) / ε) := by
      rw [← rpow_mul hx₀.le, mul_div_cancel₀ _ hε.ne', rpow_add hx₀,
        rpow_one, mul_comm 8 c, rpow_mul hx₀.le]
      simp only [rpow_ofNat, u]
      ring
    _ ≤ exp ((1 / 2) * x ^ ε) := by
      simpa only [Function.comp_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg
        (rpow_nonneg (rpow_nonneg hx₀.le _) _), abs_of_pos (by norm_num : (0 : ℝ) < 29),
        abs_of_pos (exp_pos _)] using hp
    _ ≤ _ := exp_le_exp.mpr (by linarith)
  dsimp only [w]
  rw [← mul_div_assoc, div_mul_eq_div_div_swap, le_div_iff₀ (by positivity : 0 < (A : ℝ))]
  calc
    _ ≤ x * r * (29 * u ^ 6) * A := by gcongr
    _ ≤ x * u * (29 * u ^ 6) * u := by gcongr <;> first | exact hrb.trans hCu | exact hAb.trans hCu
    _ = 29 * x * u ^ 8 := by ring
    _ ≤ exp (x ^ ε - x ^ (ε / 3)) := hdom
    _ ≤ m * b / exp (x ^ (ε / 3)) := by
      rw [exp_sub, mul_div_assoc]
      exact le_mul_of_one_le_left (by positivity) hm₁

end TauCeti.ThetaLift
