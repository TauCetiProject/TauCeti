/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Size bounds for thin theta-chain windows

At scale `x`, the least base size `w''` (the left endpoint of the thin window) is
`exp (x ^ ε) / (|A| * exp (x ^ (ε / 3)))`.
The radius of a thin congruence window includes the rounded depth term `⌊2b / ℓ*⌋₊`.
Since `ℓ* = mb / D`, the factor `b` cancels in that term and the radius grows only
polynomially. The resulting size bound holds at one common threshold for all the
polynomially bounded rank and weight choices, including those at different translates.

## Main results

* `TauCeti.ThetaLift.eventually_sizeThin_of_le`: the `SizeThin` inequality for any depth
  denominator `D` with `0 ≤ D ≤ x ^ C`.
* `TauCeti.ThetaLift.eventually_sizeThin`: the `SizeThin` inequality for the theta-chain depth
  polynomial `D`, whose inputs are bounded by `x ^ C`.

The depth normalization is that of `Formalism.BasicNotions.LevelStarExponents.lStar`
in [Levent Alpöge's formalization](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalRingCardinality/DataParams.lean).
-/

public section

open Filter Real

namespace TauCeti.ThetaLift

/-- The width factor in the thin-window budget is bounded linearly in an upper bound `u` for its
inputs and for the depth denominator `D`. The stretched-exponential weight scale `b` does not
enter the bound. -/
private theorem thinWindow_width_le {u y D : ℝ} {m Sc η t : ℕ} (b : ℝ) (hu : 1 ≤ u)
    (hD₀ : 0 ≤ D) (hD : D ≤ u) (ht : (t : ℝ) ≤ u) (hSc : (Sc : ℝ) ≤ u) (hη : (η : ℝ) ≤ u)
    (hy : y ≤ u) :
    Sc + 2 * (η : ℝ) + 2 * (⌊2 * b / (m * b / D)⌋₊ : ℝ) + t + y + 4 ≤ 13 * u := by
  have hσ : (⌊2 * b / (m * b / D)⌋₊ : ℝ) ≤ 2 * u := by
    by_cases hb : b = 0
    · simp only [hb, mul_zero, zero_div, Nat.floor_zero, Nat.cast_zero]
      positivity
    rw [div_div_eq_mul_div, mul_right_comm 2 b D, mul_div_mul_right _ _ hb]
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · simp only [Nat.cast_zero, div_zero, Nat.floor_zero, Nat.cast_zero]
      positivity
    have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm₁
    refine (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) hD₀) hm₀.le)).trans
      ((div_le_iff₀ hm₀).2 ?_)
    exact (by linarith : 2 * D ≤ 2 * u).trans (le_mul_of_one_le_right (by positivity) hm₁)
  linarith

/-- Thin-window size inequality `SizeThin` at the stretched-exponential scales of a theta chain,
for an arbitrary depth denominator `D` with `0 ≤ D ≤ x ^ C`. The threshold works for every choice
of the input ranks, weights and depth denominator bounded by `x ^ C`. Here `A` is the order of the
host subgroup, `m` the chain length, `r` the target rank, `t` the rank step, `Sc` the cloud size,
and `η` the separation width. The depth threshold `ℓ` and its rounded contribution are computed
at that same scale. -/
theorem eventually_sizeThin_of_le {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (A m r t Sc η : ℕ) (D : ℝ),
      0 < A → 0 < m →
      (A : ℝ) ≤ x ^ C → (r : ℝ) ≤ x ^ C → (t : ℝ) ≤ x ^ C → (Sc : ℝ) ≤ x ^ C →
      (η : ℝ) ≤ x ^ C → 0 ≤ D → D ≤ x ^ C →
      let b := exp (x ^ ε)
      let w := b / ((A : ℝ) * exp (x ^ (ε / 3)))
      let ℓ := m * b / D
      x * r * (Sc + 2 * (η : ℝ) + 2 * (⌊2 * b / ℓ⌋₊ : ℝ) + t + x ^ ε + 4) ≤ m * w := by
  let c := max ε C
  have hpoly := ((isLittleO_rpow_exp_pos_mul_atTop ((1 + 3 * c) / ε)
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto (tendsto_rpow_atTop hε)).const_mul_left (13 : ℝ)
  have hlow := eventually_const_mul_rpow_le_rpow (show ε / 3 < ε by linarith) 2
  filter_upwards [hpoly.eventuallyLE, hlow, eventually_ge_atTop (1 : ℝ)] with x hp hlow hx
  intro A m r t Sc η D hA hm hAb hrb htb hScb hηb hD₀ hDb b w ℓ
  let u := x ^ c
  have hu : 1 ≤ u := one_le_rpow hx (hε.le.trans (le_max_left ..))
  have hCu : x ^ C ≤ u := rpow_le_rpow_of_exponent_le hx (le_max_right ..)
  have hy : x ^ ε ≤ u := rpow_le_rpow_of_exponent_le hx (le_max_left ..)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hwidth := thinWindow_width_le (m := m) b hu hD₀ (hDb.trans hCu) (htb.trans hCu)
    (hScb.trans hCu) (hηb.trans hCu) hy
  -- Spend at most half of the larger exponential on the smaller scale.
  have hhalf : x ^ (ε / 3) ≤ (1 / 2) * x ^ ε := by linarith
  have hexp : x ^ (1 + c * 3) = (x ^ ε) ^ ((1 + 3 * c) / ε) := by
    rw [← rpow_mul hx₀.le]
    congr 1
    field_simp
  have hdom : 13 * x * u ^ 3 ≤ exp (x ^ ε - x ^ (ε / 3)) := calc
    _ = 13 * x ^ (1 + c * 3) := by
      rw [rpow_add hx₀, rpow_one, rpow_mul hx₀.le, rpow_ofNat]
      ring
    _ = 13 * (x ^ ε) ^ ((1 + 3 * c) / ε) := by rw [hexp]
    _ ≤ exp ((1 / 2) * x ^ ε) := by
      simpa only [Function.comp_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg
        (rpow_nonneg (rpow_nonneg hx₀.le _) _), abs_of_pos (by norm_num : (0 : ℝ) < 13),
        abs_of_pos (exp_pos _)] using hp
    _ ≤ _ := exp_le_exp.mpr (by linarith [hhalf])
  dsimp only [w]
  rw [← mul_div_assoc, div_mul_eq_div_div_swap, le_div_iff₀ (by positivity : 0 < (A : ℝ))]
  calc
    _ ≤ x * r * (13 * u) * A := by gcongr
    _ ≤ x * u * (13 * u) * u := by gcongr <;> first | exact hrb.trans hCu | exact hAb.trans hCu
    _ = 13 * x * u ^ 3 := by ring
    _ ≤ exp (x ^ ε - x ^ (ε / 3)) := hdom
    _ ≤ m * b / exp (x ^ (ε / 3)) := by
      rw [exp_sub, mul_div_assoc]
      exact le_mul_of_one_le_left (by positivity) hm₁

/-- Thin-window size inequality `SizeThin` at the stretched-exponential scales of a theta chain.
The threshold works for every choice of the input ranks and weights bounded by `x ^ C`.
Here `A` is the order of the host subgroup, `m` the chain length, `r` the target rank,
`N` the last ambient rank, `t` the rank step, `Sc` the cloud size, and `η` the separation
width. The depth threshold `ℓ` and its rounded contribution are computed at that same scale. -/
theorem eventually_sizeThin {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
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
  -- Every input, including `x ^ ε`, is at most `u = x ^ c`, so `D ≤ 5 u ^ 6 ≤ x ^ (6 c + 1)`.
  let c := max ε C
  filter_upwards [eventually_sizeThin_of_le hε (6 * c + 1), eventually_ge_atTop (5 : ℝ)]
    with x hgen hx
  intro A k m r t N Sc η hA hm hAb hkb hrb htb hNb hScb hηb
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  let u := x ^ c
  have hc : 0 < c := hε.trans_le (le_max_left ..)
  have hu : 1 ≤ u := one_le_rpow hx₁ hc.le
  have hCu : x ^ C ≤ u := rpow_le_rpow_of_exponent_le hx₁ (le_max_right ..)
  have hy : x ^ ε ≤ u := rpow_le_rpow_of_exponent_le hx₁ (le_max_left ..)
  have hCC : x ^ C ≤ x ^ (6 * c + 1) :=
    rpow_le_rpow_of_exponent_le hx₁ (by linarith [le_max_right ε C])
  have hAu := hAb.trans hCu
  have htu := htb.trans hCu
  have hNu := hNb.trans hCu
  have hku := hkb.trans hCu
  have hScu := hScb.trans hCu
  have hD : (A : ℝ) * (t : ℝ) ^ 2 * (N + (t : ℝ)) * (x ^ ε) ^ 2 +
      (k : ℝ) * (A : ℝ) ^ 2 * (Sc + (t : ℝ) + x ^ ε) ≤ x ^ (6 * c + 1) := calc
    _ = ((A : ℝ) * (t : ℝ) ^ 2 * (x ^ ε) ^ 2) * (N + t) + (k * (A : ℝ) ^ 2) * (Sc + t + x ^ ε) := by
      ring
    _ ≤ (u * u ^ 2 * u ^ 2) * (u + u) + (u * u ^ 2) * (u + u + u) := by gcongr
    _ = 2 * u ^ 6 + 3 * u ^ 4 := by ring
    _ ≤ 5 * u ^ 6 := by linarith [pow_le_pow_right₀ hu (by decide : (4 : ℕ) ≤ 6)]
    _ ≤ x * u ^ 6 := by gcongr
    _ = x ^ (6 * c + 1) := by
      rw [rpow_add hx₀, rpow_one, mul_comm 6 c, rpow_mul hx₀.le, rpow_ofNat]
      ring
  exact hgen A m r t Sc η _ hA hm (hAb.trans hCC) (hrb.trans hCC) (htb.trans hCC)
    (hScb.trans hCC) (hηb.trans hCC) (by positivity) hD

end TauCeti.ThetaLift
