/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-!
# Rounding to a multiple, and nearest vertices under odd subdivisions

In an ordered field with a floor, `round (t / a) * a` is a multiple of `a > 0` nearest to `t`. It is
at distance at most `a / 2` from `t` (`TauCeti.abs_sub_round_div_mul_le`). It is the only
multiple of `a` within this distance, unless `t` is the midpoint between two neighbouring multiples
(`TauCeti.exists_eq_add_of_abs_sub_mul_le`).

In coarse grid units an integer fine vertex has coordinate `a / n`. For odd subdivision
factor `n`, its nearest coarse vertex is unique. Moreover rounding through an intermediate
grid agrees with direct rounding whenever the intermediate grid subdivides each coarse
interval into an odd number of parts. This applies at every level of the triadic grids.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]

/-- Rounding to the nearest integer preserves weak inequalities. -/
theorem round_mono : Monotone (round : R → ℤ) := by
  intro a b hab
  rw [round_eq_div, round_eq_div]
  exact Int.ediv_le_ediv (by decide)
    (add_le_add_left (Int.floor_mono (mul_le_mul_of_nonneg_left hab zero_le_two)) _)

/-- Coordinatewise rounding stays in every closed integer box containing the point.
In particular a coordinate fixed on a face remains fixed. -/
theorem round_mem_Icc {ι : Type*} {x : ι → R} {l u : ι → ℤ}
    (hx : x ∈ Set.Icc (fun i ↦ (l i : R)) (fun i ↦ (u i : R))) :
    (fun i ↦ round (x i)) ∈ Set.Icc l u := by
  exact ⟨fun i ↦ by simpa using round_mono (hx.1 i),
    fun i ↦ by simpa using round_mono (hx.2 i)⟩

end TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
  {n : ℕ}

/-- Rounding `t / a` moves `t` by at most `a / 2`: `|t - round (t / a) * a| ≤ a / 2` for `0 < a`. -/
theorem TauCeti.abs_sub_round_div_mul_le (t : K) {a : K} (ha : 0 < a) :
    |t - round (t / a) * a| ≤ a / 2 := by
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (t / a)) ha.le
  rwa [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, sub_mul, div_mul_cancel₀ t ha.ne',
    one_div_mul_eq_div] at h

omit [FloorRing K] in
/-- If two different multiples `i a` and `j a` of `a > 0` are both at distance at most `a / 2` from
`t`, then `i = j ± 1` and `t` is the midpoint between them. -/
theorem TauCeti.exists_eq_add_of_abs_sub_mul_le {a t : K} (ha : 0 < a) {i j : ℤ} (hij : i ≠ j)
    (hi : |t - i * a| ≤ a / 2) (hj : |t - j * a| ≤ a / 2) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ i = j + δ ∧ t - j * a = δ * (a / 2) := by
  rw [abs_le] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have h₁ : (i : K) + 1 ≤ j := by exact_mod_cast hlt
    have h₂ : (j : K) = i + 1 := le_antisymm (by nlinarith) h₁
    refine ⟨-1, .inr rfl, ?_, ?_⟩
    · have : j = i + 1 := by exact_mod_cast h₂
      lia
    · push_cast
      nlinarith
  · have h₁ : (j : K) + 1 ≤ i := by exact_mod_cast hlt
    have h₂ : (i : K) = j + 1 := le_antisymm (by nlinarith) h₁
    refine ⟨1, .inl rfl, by exact_mod_cast h₂, ?_⟩
    push_cast
    nlinarith

/-- In fine grid units the rounding error for an odd subdivision is at least half a step
below half the coarse spacing. -/
theorem Int.abs_sub_mul_round_div_le (a : ℤ) (hn : Odd n) :
    |(a : K) - n * round ((a : K) / n)| ≤ ((n : K) - 1) / 2 := by
  have hp : (0 : K) < n := by exact_mod_cast hn.pos
  have h := abs_sub_round ((a : K) / n)
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  have hi : (2 : ℤ) * |a - n * round ((a : K) / n)| ≤ n := by
    have h' : 2 * |(a : K) - n * round ((a : K) / n)| ≤ n := by linarith
    exact_mod_cast h'
  have hs : (2 : ℤ) * |a - n * round ((a : K) / n)| + 1 ≤ n := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hs' : 2 * |(a : K) - n * round ((a : K) / n)| + 1 ≤ n := by exact_mod_cast hs
  linarith

/-- For odd subdivision factors the rounded vertex is strictly closer than every other
integer vertex. -/
theorem Int.abs_sub_round_div_lt (a b : ℤ) (hn : Odd n) (hb : round ((a : K) / n) ≠ b) :
    |(a : K) / n - round ((a : K) / n)| < |(a : K) / n - b| := by
  have hp : (0 : K) < n := by exact_mod_cast hn.pos
  have h := a.abs_sub_mul_round_div_le (K := K) hn
  by_contra! he
  apply hb
  have hl : |(a : K) / n - b| < 1 / 2 := by
    apply he.trans_lt
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith
  rw [abs_lt] at hl
  exact round_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Rounding first to an intermediate grid with an odd number of steps per coarse
interval gives the same vertex as rounding directly to the coarse grid. -/
@[simp] theorem TauCeti.round_round_div_of_odd (x : K) (hn : Odd n) :
    round ((round x : K) / n) = round (x / n) := by
  have hp : (0 : K) < n := by exact_mod_cast hn.pos
  have h := abs_le.mp ((round x).abs_sub_mul_round_div_le (K := K) hn)
  obtain ⟨hl, hu⟩ := round_eq_iff.mp (rfl : round x = round x)
  symm
  apply round_eq_iff.mpr
  constructor
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith
