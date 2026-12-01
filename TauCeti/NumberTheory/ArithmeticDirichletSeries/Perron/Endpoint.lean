/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Endpoint corrections for Perron sums

Subtracting two Perron step sums gives the sum on a left-open, right-closed
interval, plus half the lower endpoint coefficient and minus half the upper
endpoint coefficient. Each correction is present only at an integer endpoint.
This converts a truncated Perron estimate to the sharp interval convention
without moving the integration line or the endpoints.
-/

public section

namespace TauCeti

open Finset

/-- The Perron step sum at a positive cutoff is the inclusive summatory function
minus half the endpoint coefficient, when the cutoff is an integer. -/
theorem tsum_mul_perronStep_div_eq_sum_Ioc_sub (f : ℕ → ℂ) {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, f n * perronStep (x / n) =
      (∑ n ∈ Ioc 0 ⌊x⌋₊, f n) - if x = (⌊x⌋₊ : ℝ) then f ⌊x⌋₊ / 2 else 0 := by
  have hI : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := Icc_add_one_left_eq_Ioc 0 _
  by_cases he : x = (⌊x⌋₊ : ℝ)
  · have hp : 0 < ⌊x⌋₊ := Nat.cast_pos.mp (he ▸ hx)
    calc
      _ = (∑ n ∈ Ico 1 ⌊x⌋₊, f n) + f ⌊x⌋₊ / 2 := by
        conv_lhs => rw [he]
        exact tsum_mul_perronStep_natCast hp f
      _ = _ := by
        rw [ite_eq_left he, ← hI, ← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hp]
        ring
  · have hlt : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx.le) (Ne.symm he)
    have hc : ⌈x⌉₊ = ⌊x⌋₊ + 1 :=
      le_antisymm (Nat.ceil_le.mpr (by simpa using (Nat.lt_floor_add_one x).le))
        (Nat.lt_ceil.mpr hlt)
    rw [ite_eq_right he, sub_zero, tsum_mul_perronStep_div f (fun n _ hn ↦ he (by simp [hn])),
      hc, Ico_add_one_right_eq_Icc, hI]

/-- A subtracted Perron step sum gives the sharp sum over `(a, b]` with two
endpoint corrections of opposite sign. -/
theorem tsum_mul_sub_perronStep_div (f : ℕ → ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑' n : ℕ, f n * (perronStep (b / n) - perronStep (a / n)) =
      (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n) +
        (if a = (⌊a⌋₊ : ℝ) then f ⌊a⌋₊ / 2 else 0) -
        (if b = (⌊b⌋₊ : ℝ) then f ⌊b⌋₊ / 2 else 0) := by
  simp_rw [mul_sub]
  rw [(summable_mul_perronStep_div f b).tsum_sub (summable_mul_perronStep_div f a),
    tsum_mul_perronStep_div_eq_sum_Ioc_sub f (ha.trans_le hab),
    tsum_mul_perronStep_div_eq_sum_Ioc_sub f ha,
    ← sum_Ioc_consecutive f (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hab)]
  abel

end TauCeti
