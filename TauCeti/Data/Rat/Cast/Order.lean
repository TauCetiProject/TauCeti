/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Data.Rat.Cast.Order
public import TauCeti.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas

/-!
# Order properties of casts from `ℚ` into ordered fields

This module complements `Mathlib.Data.Rat.Cast.Order` by generalizing `Rat.cast_pos_of_pos` and
`Rat.cast_mono` from linearly ordered fields to partially ordered strictly ordered fields with
`PosMulReflectLT`, and generalizing `Rat.cast_strictMono` and `Rat.cast_pos` to star-ordered
division rings (such as `ℂ` with `ComplexOrder`).

In a partially ordered strictly ordered field with `PosMulReflectLT`, the rational cast is
monotone (`Rat.cast_mono_of_partialOrder`) and additive, so it bundles as an order-preserving
additive monoid homomorphism `Rat.castOrderAddMonoidHom K : ℚ →+o K`. This lets APIs that change
coefficients along a map `K →+o L` move rational data to `K`, for example from `ℚ` to `ℝ`.

In a linearly ordered field, the absolute value of a nonzero rational is at least the inverse of its
denominator (`Rat.inv_den_le_abs`).

## Main results

* `Rat.cast_pos_of_partialOrder`: casting a positive rational into a partially ordered strictly
  ordered field with `PosMulReflectLT` preserves strict positivity.
* `Rat.cast_mono_of_partialOrder`: casting from `ℚ` into a partially ordered strictly ordered
  field with `PosMulReflectLT` is monotone.
* `Rat.cast_strictMono_of_starOrderedRing`: casting from `ℚ` into any star-ordered division ring
  is strictly monotone.
* `Rat.cast_pos_iff_of_starOrderedRing`: casting from `ℚ` into any star-ordered division ring
  preserves and reflects positivity.
* `Rat.castOrderAddMonoidHom`: the rational cast into a partially ordered strictly ordered
  field with `PosMulReflectLT`, as an order-preserving additive monoid homomorphism.
* `Rat.castOrderAddMonoidHom_comp_intCastOrderAddMonoidHom`: composing the standard
  integer-to-rational and rational casts gives the standard integer cast.
* `Rat.inv_den_le_abs`: `(q.den)⁻¹ ≤ |q|` for `q ≠ 0`, in a linearly ordered field.
* `Rat.inv_den_le_abs_sub_mul`: the same lower bound for nonzero `x - q * y` with integer
  `x` and `y`.
-/

public section

namespace Rat

/-- Casting a positive rational into a partially ordered strictly ordered field with
`PosMulReflectLT` preserves strict positivity. -/
theorem cast_pos_of_partialOrder {K : Type*} [Field K] [PartialOrder K]
    [IsStrictOrderedRing K] [PosMulReflectLT K] {q : ℚ} (hq : 0 < q) : (0 : K) < q := by
  rw [Rat.cast_def]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr hq).le
  have hn0 : 0 < n := Int.natCast_pos.mp (hn ▸ Rat.num_pos.mpr hq)
  rw [hn, Int.cast_natCast]
  exact div_pos (Nat.cast_pos.mpr hn0) (Nat.cast_pos.mpr q.pos)

/-- Casting from `ℚ` into a partially ordered strictly ordered field with `PosMulReflectLT` is
monotone. -/
theorem cast_mono_of_partialOrder {K : Type*} [Field K] [PartialOrder K]
    [IsStrictOrderedRing K] [PosMulReflectLT K] : Monotone ((↑) : ℚ → K) := by
  intro p q hpq
  rcases hpq.eq_or_lt with rfl | hlt
  · rfl
  · have hpos : (0 : K) < ((q - p : ℚ) : K) := cast_pos_of_partialOrder (sub_pos.mpr hlt)
    rw [Rat.cast_sub, sub_pos] at hpos
    exact hpos.le

/-- The canonical cast `ℚ → K` into any star-ordered division ring is strictly monotone. Unlike
`Rat.cast_strictMono`, the partial order on `K` need not be linear (for instance `K = ℂ` with
`ComplexOrder`). -/
@[gcongr, mono]
theorem cast_strictMono_of_starOrderedRing {K : Type*} [DivisionRing K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] : StrictMono (Rat.cast : ℚ → K) := by
  have : CharZero K := ⟨(strictMono_nat_of_lt_succ fun n : ℕ ↦ by simp).injective⟩
  let f : ℚ →⋆ₙ+* K :=
    { toFun := Rat.cast
      map_zero' := Rat.cast_zero
      map_add' := Rat.cast_add
      map_mul' := Rat.cast_mul
      map_star' := fun r ↦ by simp [star_ratCast] }
  exact Monotone.strictMono_of_injective
    (fun _ _ h ↦ NonUnitalStarRingHom.map_le_map_of_map_star f h) Rat.cast_injective

/-- The canonical cast `ℚ → K` into any star-ordered division ring preserves and reflects
positivity. -/
@[simp]
theorem cast_pos_iff_of_starOrderedRing {K : Type*} [DivisionRing K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] (q : ℚ) : (0 : K) < (q : K) ↔ 0 < q := by
  simpa only [Rat.cast_zero] using
    (cast_strictMono_of_starOrderedRing (K := K)).lt_iff_lt (a := 0) (b := q)

/-- A nonzero rational number is at least the inverse of its denominator in absolute value, in every
linearly ordered field. -/
theorem inv_den_le_abs {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q : ℚ}
    (hq : q ≠ 0) : (q.den : K)⁻¹ ≤ |(q : K)| := by
  have h : (1 : K) ≤ |(q.num : K)| := by exact_mod_cast Int.one_le_abs (num_ne_zero.2 hq)
  rw [cast_def, abs_div, Nat.abs_cast, ← one_div]
  exact div_le_div_of_nonneg_right h q.den.cast_nonneg

/-- Every nonzero value of `x - r y` at integer arguments has absolute value at least the
reciprocal of the denominator of the rational number `r`. -/
theorem inv_den_le_abs_sub_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r : ℚ) {x y : ℤ} (h : (x : K) ≠ r * y) :
    (r.den : K)⁻¹ ≤ |(x : K) - r * y| := by
  have hne : (x : ℚ) - r * y ≠ 0 := by
    exact sub_ne_zero.mpr fun he ↦ h (by exact_mod_cast he)
  have hd : ((x : ℚ) - r * y).den ∣ r.den := by
    simpa using Rat.mul_den_dvd r y
  have hle := Nat.le_of_dvd r.den_pos hd
  refine (inv_anti₀ (Nat.cast_pos.mpr (Rat.den_pos _)) (Nat.cast_le.mpr hle)).trans ?_
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast] using
    Rat.inv_den_le_abs (K := K) hne

section OrderAddMonoidHom

variable (K : Type*) [Field K] [PartialOrder K] [IsStrictOrderedRing K] [PosMulReflectLT K]

/-- The rational cast into a partially ordered strictly ordered field with `PosMulReflectLT`, as
an order-preserving additive monoid homomorphism. -/
def castOrderAddMonoidHom : ℚ →+o K :=
  .mk' Rat.cast cast_mono_of_partialOrder cast_add

@[simp]
theorem coe_castOrderAddMonoidHom : ⇑(castOrderAddMonoidHom K) = Rat.cast :=
  (rfl)

/-- Composing the standard integer-to-rational and rational casts gives the standard integer
cast into the target field. -/
@[simp]
theorem castOrderAddMonoidHom_comp_intCastOrderAddMonoidHom :
    (castOrderAddMonoidHom K).comp (Int.castOrderAddMonoidHom ℚ) =
      Int.castOrderAddMonoidHom K := by
  apply OrderAddMonoidHom.ext
  intro z
  simp

end OrderAddMonoidHom

end Rat
