/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.ValMinAbs

/-!
# The residue window and the fold by negation

If `2 * |z| < n` then `z` lies strictly inside the window `(-n/2, n/2]` that `ZMod.valMinAbs`
picks representatives from, so `ZMod.valMinAbs` returns `z` itself from the residue of `z` modulo
`n`. Two integers with the same residue modulo `n` are equal as soon as they differ by less than
`n`; in particular two integers inside the window that agree modulo `n` are equal.

This is the arithmetic behind the size bound in a modular reconstruction: bound the integer you
are looking for by half the modulus and its residue determines it.

For an even modulus `2m` with `m ≥ 1`, the absolute value of `ZMod.valMinAbs` takes the values
`0, …, m`, and two residues have the same one exactly when they are equal or opposite. Written as
`x ↦ min x (2m - x)`, this is the fold of the cycle `ZMod (2m)` onto the path `{0, …, m}`.

## Main definitions

* `ZMod.cycleFold`: the map `x ↦ min x (2m - x)` from `ZMod (2m)` to `{0, …, m}`.

## Main results

* `TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt`: `((z : ZMod n)).valMinAbs = z`.
* `TauCeti.ZMod.eq_of_intCast_eq_of_natAbs_sub_lt`: two integers agreeing modulo `n` and
  differing by less than `n` are equal.
* `ZMod.cycleFold_surjective`: every vertex of the path is the image of its residue.
* `ZMod.cycleFold_eq_cycleFold_iff`: for `m ≥ 1`, the fibres of the fold are the sets
  `{x, -x}`.
-/

public section

namespace TauCeti

namespace ZMod

/-- **An integer of absolute value less than half the modulus is returned by `ZMod.valMinAbs`.**
Such a `z` is the representative of its own residue class that `ZMod.valMinAbs` chooses. -/
theorem valMinAbs_intCast_of_two_mul_natAbs_lt {n : ℕ} {z : ℤ} (h : 2 * z.natAbs < n) :
    ((z : ZMod n)).valMinAbs = z := by
  have : NeZero n := ⟨by omega⟩
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> omega

/-- **An integer is determined by its residue within distance less than the modulus.** Two
integers that agree modulo `n` and differ by less than `n` are equal. -/
theorem eq_of_intCast_eq_of_natAbs_sub_lt {n : ℕ} {z w : ℤ} (hzw : (z - w).natAbs < n)
    (h : (z : ZMod n) = w) : z = w :=
  Int.eq_of_sub_eq_zero <| Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_eq_intCast_iff_dvd_sub w z n).1 h.symm) hzw

end ZMod

end TauCeti

/-! ### The fold of an even cycle by negation -/

namespace ZMod

/-- The fold `x ↦ min x (2m - x)` of the cycle of length `2m`, `m ≥ 1`, onto the path `{0, …, m}`,
where `x` is represented in `{0, …, 2m - 1}`. It identifies `x` with `-x`. For `m = 0` the domain is
`ZMod 0 = ℤ`, and the fold is constant with value `0`. -/
def cycleFold (m : ℕ) (x : ZMod (2 * m)) : Fin (m + 1) :=
  ⟨min x.val (2 * m - x.val), by omega⟩

/-- The value of the fold. -/
@[simp]
theorem val_cycleFold (m : ℕ) (x : ZMod (2 * m)) :
    (cycleFold m x : ℕ) = min x.val (2 * m - x.val) := by
  rw [cycleFold]

variable {m : ℕ}

/-- The fold maps the residue of `k ≤ m` to `k`. -/
@[simp]
theorem cycleFold_natCast (k : Fin (m + 1)) : cycleFold m (k : ℕ) = k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim (α := Fin 1) _ _
  · ext
    rw [val_cycleFold, val_natCast_of_lt (by omega)]
    omega

/-- The fold of the cycle maps onto the path. -/
theorem cycleFold_surjective (m : ℕ) : Function.Surjective (cycleFold m) :=
  fun k ↦ ⟨(k : ℕ), cycleFold_natCast k⟩

/-- The fold identifies `x` with `-x`. -/
@[simp]
theorem cycleFold_neg (x : ZMod (2 * m)) : cycleFold m (-x) = cycleFold m x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim (α := Fin 1) _ _
  have : NeZero m := ⟨hm.ne'⟩
  ext
  simpa only [val_cycleFold, valMinAbs_natAbs_eq_min] using natAbs_valMinAbs_neg x

/-- **The fibres of the fold.** Two residues have the same image exactly when they are equal or
opposite. This needs `m ≥ 1`: for `m = 0` the domain is `ℤ`, and the fold is constant. -/
theorem cycleFold_eq_cycleFold_iff [NeZero m] {x y : ZMod (2 * m)} :
    cycleFold m x = cycleFold m y ↔ x = y ∨ x = -y := by
  rw [← natAbs_valMinAbs_eq_natAbs_valMinAbs, valMinAbs_natAbs_eq_min,
    valMinAbs_natAbs_eq_min, ← val_cycleFold, ← val_cycleFold, Fin.val_inj]

end ZMod
