/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.Parity

/-!
# Rational identities under inversion

The inversion formulas for `x / (1 - x)²` and `x² / (1 - x)³` hold in any division ring since
`x` commutes with `1 - x` and with the inverses of both. The total inverse makes the formulas
valid even at zero and one.
For nonzero `x` and `x + 1`, `TauCeti.inv_mul_add_one_eq_inv_sub_inv` expresses the inverse of
their product as a difference of reciprocals.
In a division ring, a nonzero `a` is separated from its inverse unless it is a square root of `1`:
`a - a⁻¹` vanishes exactly when `a ^ 2 = 1` (`TauCeti.sub_inv_eq_zero_iff`). In a field, two
nonzero elements have the same value of `t ↦ t + t⁻¹` exactly when they are equal or inverse to
each other (`TauCeti.add_inv_eq_add_inv_iff`), the case `q = 1` of the same statement for
`t ↦ t + q / t` (`TauCeti.add_div_eq_add_div_iff`). This sum is the coefficient `a` for which
`x² - a x + 1 = 0`, with discriminant `a² - 4 = (x - x⁻¹)²`, which vanishes exactly when
`x = x⁻¹`, that is when `x ^ 2 = 1` (`TauCeti.sq_eq_four_iff_eq_inv`,
`TauCeti.sq_eq_four_iff_sq_eq_one`). Two square roots
`x`, `u` of `-1` in a division ring are conjugate by the unit `1 - u * x` unless `u = -x`, that is
unless `u * x = 1` (`TauCeti.exists_unit_conj_of_mul_ne_one`). The rational functions
`x / (1 - x)²`, `x² / (1 - x)³` and `x / (1 - x)³` of the Tate coordinates satisfy the linear
relation `TauCeti.div_one_sub_sq_add_sq_div_one_sub_cube`. A square root in a field extension of a
non-square of the base field does not lie in the base field
(`TauCeti.notMem_range_algebraMap_of_sq_eq_of_not_isSquare`); together with `1` it is linearly
independent over the base field (`TauCeti.algebraMap_add_algebraMap_mul_eq_zero_iff`), and over a
field `p² - a q²` vanishes only at `p = q = 0` when `a` is not a square
(`TauCeti.sq_sub_mul_sq_eq_zero_iff`). For `c ≠ 0` and `d ≠ 0` in a field,
cancelling `c` in `1 - c * (x / (c * d))` yields `(d - x) / d` (`TauCeti.one_sub_mul_div_mul`) and
the nonvanishing equivalence `1 - c * (x / (c * d)) ≠ 0 ↔ x ≠ d`
(`TauCeti.one_sub_mul_div_mul_ne_zero_iff`). For `r ≠ 1` in a field, `c / (1 - r)` solves the
equation `v = c + r * v` (`TauCeti.add_mul_div_one_sub`). Away from `1`, `1 - x⁻¹` is nonzero
(`TauCeti.one_sub_inv_ne_zero`). Away from `0` and `1`, the elements `1 - 1 / x` and
`x / (x - 1)` of a division ring are mutually inverse (`TauCeti.one_sub_one_div_mul_div_sub_one`).
For `x + 1 ≠ 0`, the odds `(x + 1)⁻¹ / (1 - (x + 1)⁻¹)` of a probability `1 / (x + 1)` are
`x⁻¹` (`TauCeti.inv_add_one_div_one_sub_inv_add_one`).
The identity clearing the denominator in `a * x + b / x` holds over any semifield for nonzero `x`.
For `z ≠ 0` and `j ≤ n`, `z ^ n * (-z) ^ (-j) = (-1) ^ j * z ^ (n - j)`
(`TauCeti.pow_mul_neg_zpow_neg`). An infinite division ring contains an element `l` with
`l ^ 3 - l` a unit (`TauCeti.exists_isUnit_pow_three_sub_self`).
-/

public section

namespace TauCeti

/-- Multiplication by a nonzero denominator clears the inverse in a two-term Laurent sum. -/
theorem mul_add_mul_inv_cancel {K : Type*} [Semifield K] (a b : K) {x : K} (hx : x ≠ 0) :
    x * (a * x + b * x⁻¹) = a * x ^ 2 + b := by
  rw [mul_add, mul_left_comm _ b, mul_inv_cancel₀ hx, mul_one, sq, mul_left_comm x a x]

/-- **A nonzero element is separated from its inverse unless it squares to `1`**: in a division
ring, `a - a⁻¹` vanishes at a nonzero `a` exactly when `a ^ 2 = 1`. -/
theorem sub_inv_eq_zero_iff {K : Type*} [DivisionRing K] {a : K} (ha : a ≠ 0) :
    a - a⁻¹ = 0 ↔ a ^ 2 = 1 := by
  rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ ha, sq]

/-- **`t ↦ t + q / t` identifies exactly `t` and `q / t`.** Two nonzero elements `x`, `y` of a
field satisfy `y + q / y = x + q / x` exactly when `y = x` or `y * x = q`, since
`(y - x) (y x - q) = y x ((y + q / y) - (x + q / x))`. -/
theorem add_div_eq_add_div_iff {K : Type*} [Field K] {q x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    y + q / y = x + q / x ↔ y = x ∨ y * x = q := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hprod : (y - x) * (y * x - q) = y * x * ((y + q / y) - (x + q / x)) := by
      field_simp
      ring
    rw [h, sub_self, mul_zero] at hprod
    rcases mul_eq_zero.1 hprod with h | h
    · exact .inl (sub_eq_zero.1 h)
    · exact .inr (sub_eq_zero.1 h)
  · rintro (rfl | rfl)
    · rfl
    · rw [mul_div_cancel_left₀ _ hy, mul_div_cancel_right₀ _ hx, add_comm]

/-- **`t ↦ t + t⁻¹` identifies exactly `t` and `t⁻¹`.** Two nonzero elements `x`, `y` of a field
satisfy `y + y⁻¹ = x + x⁻¹` exactly when `y = x` or `y = x⁻¹`: the case `q = 1` of
`TauCeti.add_div_eq_add_div_iff`. -/
theorem add_inv_eq_add_inv_iff {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    y + y⁻¹ = x + x⁻¹ ↔ y = x ∨ y = x⁻¹ := by
  simpa only [one_div, mul_eq_one_iff_eq_inv₀ hx] using add_div_eq_add_div_iff (q := 1) hx hy

/-- For `q ≠ 0`, a root of `x ^ 2 - a * x + q` is a nonzero element `x` with `a = x + q / x`. -/
theorem sq_sub_mul_add_eq_zero_iff {K : Type*} [DivisionRing K] {a q x : K} (hq : q ≠ 0) :
    x ^ 2 - a * x + q = 0 ↔ x ≠ 0 ∧ a = x + q / x := by
  by_cases hx : x = 0
  · simp [hx, hq]
  rw [and_iff_right hx, ← mul_left_inj' (a := a) hx, add_mul, div_mul_cancel₀ q hx, sq,
    sub_add_eq_add_sub, sub_eq_zero, eq_comm]

/-- A root of the reciprocal quadratic with coefficient `a` is a nonzero element
whose sum with its inverse is `a`. -/
theorem sq_sub_mul_add_one_eq_zero_iff {K : Type*} [DivisionRing K] {a x : K} :
    x ^ 2 - a * x + 1 = 0 ↔ x ≠ 0 ∧ a = x + x⁻¹ := by
  rw [sq_sub_mul_add_eq_zero_iff one_ne_zero, one_div]

/-- The discriminant of a reciprocal quadratic is the squared difference of a root
and its inverse. -/
theorem sq_sub_four_eq_sub_inv_sq {K : Type*} [DivisionRing K] {a x : K}
    (h : x ^ 2 - a * x + 1 = 0) : a ^ 2 - 4 = (x - x⁻¹) ^ 2 := by
  obtain ⟨hx, rfl⟩ := sq_sub_mul_add_one_eq_zero_iff.mp h
  have hc : Commute x x⁻¹ := (mul_inv_cancel₀ hx).trans (inv_mul_cancel₀ hx).symm
  rw [hc.add_sq, hc.sub_sq, mul_assoc, mul_inv_cancel₀ hx, mul_one, ← two_add_two_eq_four]
  abel

/-- **The discriminant of a reciprocal quadratic vanishes at a self-inverse root.** For a root `x`
of `X² - a X + 1`, `a ^ 2 = 4` exactly when `x = x⁻¹`, since `a² - 4 = (x - x⁻¹)²`. -/
theorem sq_eq_four_iff_eq_inv {K : Type*} [DivisionRing K] {a x : K}
    (h : x ^ 2 - a * x + 1 = 0) : a ^ 2 = 4 ↔ x = x⁻¹ := by
  rw [← sub_eq_zero, sq_sub_four_eq_sub_inv_sq h, sq_eq_zero_iff, sub_eq_zero]

/-- **The discriminant of a reciprocal quadratic vanishes at a square root of unity.** For a root
`x` of `X² - a X + 1`, `a ^ 2 = 4` exactly when `x ^ 2 = 1`. -/
theorem sq_eq_four_iff_sq_eq_one {K : Type*} [DivisionRing K] {a x : K}
    (h : x ^ 2 - a * x + 1 = 0) : a ^ 2 = 4 ↔ x ^ 2 = 1 := by
  rw [← sub_eq_zero, sq_sub_four_eq_sub_inv_sq h, sq_eq_zero_iff,
    sub_inv_eq_zero_iff (sq_sub_mul_add_one_eq_zero_iff.mp h).1]

/-- **Two square roots of `-1` in a division ring that are not negatives of one another are
conjugate.** The conjugating element is `1 - u * x`: it satisfies
`u * (1 - u * x) = (1 - u * x) * x`, both sides being `x + u`, and it is nonzero exactly by the
hypothesis `u * x ≠ 1`, which says `u ≠ -x` because `x⁻¹ = -x`. -/
theorem exists_unit_conj_of_mul_ne_one {D : Type*} [DivisionRing D] {x u : D} (hx : x * x = -1)
    (hu : u * u = -1) (h : u * x ≠ 1) :
    ∃ w : Dˣ, u = (w : D) * x * ((w⁻¹ : Dˣ) : D) := by
  refine ⟨Units.mk0 _ (sub_ne_zero.2 (Ne.symm h)), (Units.eq_mul_inv_iff_mul_eq _).2 ?_⟩
  rw [Units.val_mk0, sub_mul, mul_sub, mul_assoc, hx, ← mul_assoc, hu]
  simp [add_comm]

/-- A square root in an extension field of an element that is not a square in `K` does not lie
in `K`. -/
theorem notMem_range_algebraMap_of_sq_eq_of_not_isSquare {K L : Type*} [Field K] [Field L]
    [Algebra K L] {u : K} (hsq : ¬IsSquare u) {x : L} (hx2 : x ^ 2 = algebraMap K L u) :
    x ∉ Set.range (algebraMap K L) := by
  rintro ⟨y, rfl⟩
  rw [← map_pow, (algebraMap K L).injective.eq_iff] at hx2
  exact hsq ⟨y, by simpa only [sq] using hx2.symm⟩

/-- `1` and a square root of a non-square are linearly independent over the base field: if
`x² = u` with `u` not a square in `K`, then `A + B x = 0` for `A, B ∈ K` only when `A = B = 0`. -/
theorem algebraMap_add_algebraMap_mul_eq_zero_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {u : K} (hsq : ¬IsSquare u) {x : L} (hx2 : x ^ 2 = algebraMap K L u) {A B : K} :
    algebraMap K L A + algebraMap K L B * x = 0 ↔ A = 0 ∧ B = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ by simp [hA, hB]⟩
  have hB : B = 0 := by
    by_contra hB
    refine notMem_range_algebraMap_of_sq_eq_of_not_isSquare hsq hx2 ⟨-A / B, ?_⟩
    have : algebraMap K L B ≠ 0 := (_root_.map_ne_zero _).mpr hB
    rw [map_div₀, map_neg]
    field_simp
    linear_combination -h
  subst hB
  exact ⟨by simpa using h, rfl⟩

/-- Over a field, `p² - a q²` vanishes only at `p = q = 0` when `a` is not a square. -/
theorem sq_sub_mul_sq_eq_zero_iff {K : Type*} [Field K] {a : K} (ha : ¬IsSquare a) {p q : K} :
    p ^ 2 - a * q ^ 2 = 0 ↔ p = 0 ∧ q = 0 := by
  refine ⟨fun h => ?_, fun ⟨hp, hq⟩ => by simp [hp, hq]⟩
  by_cases hq : q = 0
  · subst hq
    exact ⟨by simpa using h, rfl⟩
  · exact (ha ⟨p / q, by field_simp; linear_combination -h⟩).elim

/-- Cancelling a nonzero factor `c` in `1 - c * (x / (c * d))` gives `(d - x) / d` when
`d ≠ 0`. -/
theorem one_sub_mul_div_mul {K : Type*} [Field K] {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (x : K) :
    1 - c * (x / (c * d)) = (d - x) / d := by
  rw [mul_div_assoc', mul_div_mul_left _ _ hc, one_sub_div hd]

/-- For nonzero `c` and `d` in a field, `1 - c * (x / (c * d))` is nonzero if and only if
`x ≠ d`. -/
theorem one_sub_mul_div_mul_ne_zero_iff {K : Type*} [Field K] {c d : K} (hc : c ≠ 0)
    (hd : d ≠ 0) (x : K) :
    1 - c * (x / (c * d)) ≠ 0 ↔ x ≠ d := by
  rw [one_sub_mul_div_mul hc hd, div_ne_zero_iff, sub_ne_zero, ne_comm]
  exact and_iff_left hd

/-- For `r ≠ 1` in a field, `c / (1 - r)` solves the equation `v = c + r * v`. -/
theorem add_mul_div_one_sub {K : Type*} [Field K] {r : K} (hr : r ≠ 1) (c : K) :
    c + r * (c / (1 - r)) = c / (1 - r) := by
  have hr' : 1 - r ≠ 0 := sub_ne_zero.2 hr.symm
  field_simp
  ring

variable {K : Type*} [DivisionRing K]

/-- The partial fraction decomposition of `1 / (x * (x + 1))` holds in any division ring
when both factors are nonzero, since `x` commutes with `x + 1`. -/
theorem inv_mul_add_one_eq_inv_sub_inv {x : K} (hx : x ≠ 0) (hx' : x + 1 ≠ 0) :
    (x * (x + 1))⁻¹ = x⁻¹ - (x + 1)⁻¹ := by
  have hc : Commute x (x + 1) := (Commute.refl x).add_right (Commute.one_right x)
  rw [hc.inv_sub_inv hx hx', add_sub_cancel_left, one_div]

variable (K) in
/-- An infinite division ring contains an element `l` with `l ^ 3 - l` a unit, namely any element
other than `0`, `1` and `-1`. -/
theorem exists_isUnit_pow_three_sub_self [Infinite K] : ∃ l : K, IsUnit (l ^ 3 - l) := by
  classical
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  have hfactor : l ^ 3 - l = l * (l - 1) * (l + 1) := by
    simp only [pow_succ, pow_zero, one_mul, mul_sub, mul_add, sub_mul, mul_one]
    abel
  refine ⟨l, Ne.isUnit ?_⟩
  rw [hfactor]
  exact mul_ne_zero (mul_ne_zero hl.1 (sub_ne_zero.mpr hl.2.1))
    (by rw [ne_eq, add_eq_zero_iff_eq_neg]; exact hl.2.2)

/-- Away from `1`, `1 - x⁻¹` is nonzero, since `x⁻¹ = 1` only at `x = 1`. -/
theorem one_sub_inv_ne_zero {x : K} (h1 : x ≠ 1) : 1 - x⁻¹ ≠ 0 :=
  sub_ne_zero.2 (Ne.symm (inv_ne_one.2 h1))

/-- Away from `0` and `1`, `1 - 1 / x` and `x / (x - 1)` are mutually inverse. -/
theorem one_sub_one_div_mul_div_sub_one {x : K} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    (1 - 1 / x) * (x / (x - 1)) = 1 := by
  rw [← mul_div_assoc, sub_mul, one_mul, one_div, inv_mul_cancel₀ h0,
    div_self (sub_ne_zero.2 h1)]

/-- **The odds of a probability `1 / (x + 1)`.** For `x + 1 ≠ 0`, the ratio of `(x + 1)⁻¹` to
`1 - (x + 1)⁻¹` is `x⁻¹`; at `x = 0` both sides are `0`. -/
theorem inv_add_one_div_one_sub_inv_add_one {x : K} (hx : x + 1 ≠ 0) :
    (x + 1)⁻¹ / (1 - (x + 1)⁻¹) = x⁻¹ := by
  have h : 1 - (x + 1)⁻¹ = x * (x + 1)⁻¹ := by
    rw [sub_eq_iff_eq_add, ← add_one_mul, mul_inv_cancel₀ hx]
  rw [h, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_mul_cancel_left₀ hx]

/-- For `z ≠ 0` and `j ≤ n`, `z ^ n * (-z) ^ (-j) = (-1) ^ j * z ^ (n - j)`. -/
theorem pow_mul_neg_zpow_neg {n j : ℕ} (hj : j ≤ n) {z : K} (hz : z ≠ 0) :
    z ^ n * (-z) ^ (-(j : ℤ)) = (-1) ^ j * z ^ (n - j) := by
  rw [zpow_neg, zpow_natCast, neg_pow, mul_inv_rev, inv_neg_one_pow, ← mul_assoc,
    ← pow_sub₀ z hz hj]
  exact ((Commute.neg_one_left _).pow_left j).eq.symm

/-- Inversion preserves the rational function `x / (1 - x)²`, including at zero and one. -/
theorem inv_div_one_sub_inv_sq (x : K) :
    x⁻¹ / (1 - x⁻¹) ^ 2 = x / (1 - x) ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h : 1 - x⁻¹ = -((1 - x) * x⁻¹) := by
    rw [← neg_mul, neg_sub, sub_mul, mul_inv_cancel₀ hx, one_mul]
  have hc : Commute (1 - x)⁻¹ x := ((Commute.one_left x).sub_left (.refl x)).inv_left₀
  simp [h, div_eq_mul_inv, mul_inv_rev, sq, mul_assoc, hx, hc.left_comm]

/-- Inverting the argument of `x² / (1 - x)³` gives `-x / (1 - x)³`. -/
theorem inv_sq_div_one_sub_inv_cube (x : K) :
    (x⁻¹) ^ 2 / (1 - x⁻¹) ^ 3 = -x / (1 - x) ^ 3 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h : 1 - x⁻¹ = -((1 - x) * x⁻¹) := by
    rw [← neg_mul, neg_sub, sub_mul, mul_inv_cancel₀ hx, one_mul]
  have hc : Commute (1 - x)⁻¹ x := ((Commute.one_left x).sub_left (.refl x)).inv_left₀
  simp [h, div_eq_mul_inv, mul_inv_rev, pow_succ, mul_assoc, hx, hc.left_comm]

/-- The rational functions `x / (1 - x)²` and `x² / (1 - x)³` add up to `x / (1 - x)³`, including
at one. -/
theorem div_one_sub_sq_add_sq_div_one_sub_cube (x : K) :
    x / (1 - x) ^ 2 + x ^ 2 / (1 - x) ^ 3 = x / (1 - x) ^ 3 := by
  rcases eq_or_ne (1 - x) 0 with h | h
  · simp [h]
  have hx : x / (1 - x) ^ 2 = x * (1 - x) / (1 - x) ^ 3 := by
    rw [pow_succ _ 2, mul_div_mul_right _ _ h]
  rw [hx, ← add_div, mul_one_sub, sq, sub_add_cancel]

/-- The inverted cubic-denominator expression splits into two rational summands. -/
theorem inv_sq_div_one_sub_inv_cube_eq_neg_sub (x : K) :
    (x⁻¹) ^ 2 / (1 - x⁻¹) ^ 3 = -(x ^ 2 / (1 - x) ^ 3) - x / (1 - x) ^ 2 := by
  rw [inv_sq_div_one_sub_inv_cube, neg_div, ← div_one_sub_sq_add_sq_div_one_sub_cube]
  abel

/-- Factor the inverse of `1 + z * u` by pulling out the nonzero scalar `z`. -/
theorem inv_one_add_mul_eq {F : Type*} [Semifield F] {z : F} (hz : z ≠ 0) (u : F) :
    (1 + z * u)⁻¹ = z⁻¹ * (z⁻¹ + u)⁻¹ := by
  rw [← mul_inv, mul_add, mul_inv_cancel₀ hz]

end TauCeti

end
