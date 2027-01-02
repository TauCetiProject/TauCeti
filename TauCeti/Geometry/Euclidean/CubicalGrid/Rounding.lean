/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Round
public import TauCeti.Geometry.Euclidean.CubicalGrid.Refinement
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Rounding in closed cubical grid cells

In unit cube coordinates, rounding to a refinement preserves every original cell,
including all faces shared by adjacent cells. For triadic grids, rounding through
any intermediate level agrees with rounding directly.
-/

public section

namespace TauCeti.CubicalGrid

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]
  {n r : ℕ}

/-- Round a coordinate to the nearest multiple of `1 / n`, breaking ties upwards.
The zero-edge grid has only the origin. -/
noncomputable def roundCoord (n : ℕ) (x : K) : K :=
  (round (n * x) : K) / n

/-- Rounding preserves the order of coordinates. -/
theorem monotone_roundCoord [IsStrictOrderedRing K] (n : ℕ) :
    Monotone (roundCoord (K := K) n) := by
  intro x y h
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr
    (round_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)))) (Nat.cast_nonneg n)

/-- Every original tick is fixed by rounding to a positive refinement. -/
theorem roundCoord_tick (hr : 0 < r) (a : ℕ) :
    roundCoord (n * r) ((a : K) / n) = (a : K) / n := by
  by_cases hn : n = 0
  · simp [hn, roundCoord]
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr' : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [roundCoord, Nat.cast_mul, mul_comm (n : K), mul_assoc, mul_div_cancel₀ _ hn',
    ← Nat.cast_mul, round_natCast, Int.cast_natCast, Nat.cast_mul, mul_div_mul_left _ _ hr']

/-- An odd number of fine intervals per coarse edge permits rounding in two steps. -/
theorem roundCoord_roundCoord [IsStrictOrderedRing K] (hr : Odd r) (x : K) :
    roundCoord n (roundCoord (n * r) x) = roundCoord n x := by
  by_cases hn : n = 0
  · simp [hn, roundCoord]
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr' : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  rw [roundCoord, roundCoord, Nat.cast_mul, ← div_div, ← mul_div_assoc,
    mul_div_cancel₀ _ hn', round_round_div_of_odd _ hr, mul_comm (n : K),
    mul_assoc, mul_div_cancel_left₀ _ hr']
  rfl

/-- Coordinatewise rounding to a refinement preserves each closed cell separately,
so it also preserves every union of cells and every intersection of faces. -/
theorem Cell.mapsTo_roundCoord {m q : ℕ} (c : Cell m n q) (hr : 0 < r) :
    Set.MapsTo (fun x i ↦ roundCoord (n * r) (x i)) c.carrier c.carrier := by
  rw [c.carrier_eq_carrierOfTicks]
  intro x hx
  rw [mem_carrierOfTicks_iff] at hx ⊢
  constructor
  · intro i
    have h := (monotone_roundCoord (n * r)).mapsTo_Icc (hx.1 i)
    simpa only [roundCoord_tick hr] using h
  · intro i
    simp only [hx.2 i, roundCoord_tick hr]

end TauCeti.CubicalGrid
