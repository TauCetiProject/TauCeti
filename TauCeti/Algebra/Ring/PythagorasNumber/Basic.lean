/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Data.ENat.Lattice
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Semireal.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.RingTheory.Localization.SumsOfSquares

/-!
# The Pythagoras number of a ring

The *Pythagoras number* `p(R)` of a semiring `R` is the least `n` such that every sum of squares in
`R` is a sum of `n` squares, and `∞` if there is no such `n`.

It is `0` exactly for the zero ring, as `1` is not an empty sum in any other semiring. For a
nontrivial semiring it is `1` exactly when every sum of squares is a square, so `p(R) = 1` for a
real closed field `R`. Finally `p(ℚ) = 4`: four squares suffice by Lagrange's theorem, and
`7` is not a sum of three rational squares, since `7 d² = a² + b² + c²` with integers `a, b, c, d`
forces all four to be even, by reduction modulo `8`.

## Main definitions

* `TauCeti.pythagorasNumber`: the Pythagoras number, with values in `ℕ∞`.

## Main results

* `TauCeti.pythagorasNumber_le_iff`: `p(R) ≤ n` exactly when every sum of squares is a sum of `n`
  squares.
* `TauCeti.pythagorasNumber_eq_zero_iff`, `TauCeti.pythagorasNumber_eq_one_iff`: the values `0`
  and `1`.
* `TauCeti.pythagorasNumber_of_isRealClosed`: `p(R) = 1` for a real closed field `R`.
* `TauCeti.pythagorasNumber_rat`: `p(ℚ) = 4`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Definition 6.4.1 and
  Example 6.4.2, p. 114.
-/

public section

namespace TauCeti

section Semiring

variable {R : Type*} [Semiring R]

variable (R) in
/-- The **Pythagoras number** of a semiring: the least `n` such that every sum of squares is a sum
of `n` squares, and `⊤` if there is no such `n`. -/
noncomputable def pythagorasNumber : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∀ x : R, IsSumSq x → ∃ v : Fin n → R, x = ∑ i, v i ^ 2), (n : ℕ∞)

variable (R) in
/-- The Pythagoras number as an infimum in `ℕ∞`. -/
theorem pythagorasNumber_def : pythagorasNumber R =
    ⨅ (n : ℕ) (_ : ∀ x : R, IsSumSq x → ∃ v : Fin n → R, x = ∑ i, v i ^ 2), (n : ℕ∞) :=
  (rfl)

/-- The Pythagoras number is at most `n` exactly when every sum of squares is a sum of `n`
squares. -/
theorem pythagorasNumber_le_iff {n : ℕ} :
    pythagorasNumber R ≤ n ↔ ∀ x : R, IsSumSq x → ∃ v : Fin n → R, x = ∑ i, v i ^ 2 := by
  rw [pythagorasNumber_def]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ iInf₂_le (f := fun (m : ℕ) _ ↦ (m : ℕ∞)) n h⟩
  -- The infimum is attained at some `m ≤ n`; pad with zeros.
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top n)] at h
  simp only [iInf_lt_iff] at h
  obtain ⟨m, hm, hmn⟩ := h
  obtain ⟨v, rfl⟩ := hm x hx
  refine exists_sum_sq_eq_sum_sq_of_card_le ?_ v
  rw [Fintype.card_fin, Fintype.card_fin]
  exact Nat.lt_succ_iff.1 (by exact_mod_cast hmn)

/-- The Pythagoras number vanishes exactly for the zero ring. -/
@[simp]
theorem pythagorasNumber_eq_zero_iff : pythagorasNumber R = 0 ↔ Subsingleton R := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, pythagorasNumber_le_iff]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, exists_const]
  exact ⟨fun h ↦ subsingleton_of_zero_eq_one (h 1 .one).symm, fun _ x _ ↦ Subsingleton.elim x 0⟩

/-- The Pythagoras number of a nontrivial semiring is `1` exactly when every sum of squares is a
square. -/
theorem pythagorasNumber_eq_one_iff [Nontrivial R] :
    pythagorasNumber R = 1 ↔ ∀ x : R, IsSumSq x → IsSquare x := by
  have h1 : 1 ≤ pythagorasNumber R :=
    Order.one_le_iff_pos.2 <| pos_iff_ne_zero.2 fun h ↦
      not_subsingleton R (pythagorasNumber_eq_zero_iff.1 h)
  rw [← h1.ge_iff_eq', ← Nat.cast_one, pythagorasNumber_le_iff]
  refine forall₂_congr fun x _ ↦ ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, isSquare_iff_exists_sq]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨_, hv⟩, fun ⟨r, hr⟩ ↦ ⟨fun _ ↦ r, hr⟩⟩

end Semiring

/-- The Pythagoras number of a real closed field is `1`. -/
theorem pythagorasNumber_of_isRealClosed (R : Type*) [Field R] [IsRealClosed R] :
    pythagorasNumber R = 1 := by
  refine pythagorasNumber_eq_one_iff.2 fun x hx ↦ ?_
  refine (IsRealClosed.isSquare_or_isSquare_neg x).elim id fun h ↦ ?_
  rw [IsFormallyReal.eq_zero_of_isSumSq_of_isSumSq_neg hx h.isSumSq]
  exact .zero

/-- A square of an integer is `1` modulo `8`, or the integer is even. -/
private theorem exists_sq_eq_or_eq_two_mul (a : ℤ) :
    (∃ k, a ^ 2 = 8 * k + 1) ∨ ∃ k, a = 2 * k ∧ a ^ 2 = 4 * k ^ 2 := by
  rcases Int.even_or_odd a with h | h
  · obtain ⟨k, rfl⟩ := h.two_dvd
    exact .inr ⟨k, rfl, by ring⟩
  · obtain ⟨k, hk⟩ := Int.eight_dvd_sq_sub_one_of_odd h
    exact .inl ⟨k, by linear_combination hk⟩

/-- If `7 d²` is a sum of three squares of integers, then `d = 0`. -/
private theorem eq_zero_of_seven_mul_sq_eq {a b c d : ℤ} (h : 7 * d ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :
    d = 0 := by
  induction hn : d.natAbs using Nat.strong_induction_on generalizing a b c d with
  | _ n ih =>
  by_contra hd
  -- Reduction modulo `8` shows that all four integers are even.
  rcases exists_sq_eq_or_eq_two_mul a with ⟨a', ha⟩ | ⟨a', -, ha⟩ <;>
  rcases exists_sq_eq_or_eq_two_mul b with ⟨b', hb⟩ | ⟨b', -, hb⟩ <;>
  rcases exists_sq_eq_or_eq_two_mul c with ⟨c', hc⟩ | ⟨c', -, hc⟩ <;>
  rcases exists_sq_eq_or_eq_two_mul d with ⟨d', hd'⟩ | ⟨d', hd', hd''⟩ <;>
  first
  | omega
  | exact hd (by rw [hd', ih d'.natAbs (by omega) (a := a') (b := b') (c := c') (by omega) rfl,
      mul_zero])

/-- The Pythagoras number of `ℚ` is `4`: every sum of squares is a sum of four squares by Lagrange's
theorem, and `7` is not a sum of three squares. -/
theorem pythagorasNumber_rat : pythagorasNumber ℚ = 4 := by
  refine le_antisymm ?_ ?_
  · refine pythagorasNumber_le_iff.2 fun x hx ↦ ?_
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (x.num.toNat * x.den)
    have hnum : ((x.num.toNat : ℤ) : ℚ) = x.num := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hx.nonneg)]
    have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.den_ne_zero
    refine ⟨![a / x.den, b / x.den, c / x.den, d / x.den], ?_⟩
    simp only [Fin.sum_univ_four, Matrix.cons_val, div_pow, ← add_div]
    rw [eq_div_iff (pow_ne_zero 2 hden)]
    have h' : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℚ) = x.num * x.den := by
      rw [← hnum]
      exact_mod_cast h
    rw [h', sq, ← mul_assoc, Rat.mul_den_eq_num]
  · by_contra! hlt
    have hle : pythagorasNumber ℚ ≤ (3 : ℕ) := by
      rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top 3)]
      exact hlt.trans_eq (by norm_num)
    obtain ⟨d, hd, r, hr⟩ := (IsLocalization.exists_algebraMap_eq_sum_sq_iff (nonZeroDivisors ℤ)
      (p := 7)).1 (pythagorasNumber_le_iff.1 hle _ (by simpa using IsSumSq.natCast (R := ℚ) 7))
    rw [Fin.sum_univ_three] at hr
    exact nonZeroDivisors.ne_zero hd (eq_zero_of_seven_mul_sq_eq hr)

end TauCeti
