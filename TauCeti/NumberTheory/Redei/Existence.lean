/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.NumberTheory.Redei.MinimalRamification
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup
import TauCeti.NumberTheory.Redei.DyadicTwist
import TauCeti.RingTheory.Coprime.Primitive

/-!
# Existence of minimally ramified conic fields

Let `a, b ≠ 1` be squarefree integers whose conic `x² - a y² - b z² = 0` has a nonzero rational
point. The Rédei symbol `[a, b, c]` is read off from a conic field of `(a, b)` that is minimally
ramified (`TauCeti.IsMinRamified`). This file shows that such a field exists. More precisely, every
nonzero rational point of the conic can be scaled so that its conic field is minimally ramified; for
a primitive integral point, scaling by some `t ∈ {1, -1, 2, -2}` is enough.

For a primitive integral point the conditions at odd primes hold for all four of these twists
(`TauCeti.IsConicFieldOf.isMinRamifiedOf_iff`), so only the prime `2` matters. There is no condition
at `2` unless one of `a`, `b` is `1 mod 4`, and by symmetry this may be taken to be `b`.

* If `a ≡ 1 mod 4` or `b ≡ 1 mod 8`, some twist is unramified over `ℚ(√(ab))` at `2`.
* Otherwise `a ≡ 3 mod 4` and `b ≡ 5 mod 8`, exactly one of the first two coordinates is odd, and
  the conic field at the point, or at its double, is two-minimal.

## Main results

* `TauCeti.IsConicFieldOf.conicSymbol_eq_one`: over any field with `2 ≠ 0`, the conic of `(a, b)`
  has a point as soon as `(a, b)` has a conic field, for `a, b ≠ 0`.
* `Squarefree.exists_forall_isMinRamifiedOf`: for a primitive integral point, the conic field at
  one of its twists by `1, -1, 2, -2` is minimally ramified.
* `Squarefree.exists_isMinRamifiedOf`: for every nonzero rational point of the conic, the conic
  field at some nonzero rational multiple of it is minimally ramified.
* `Squarefree.exists_isMinRamified_iff`: there is a number field that is minimally ramified for
  `(a, b)` exactly when the conic of `(a, b)` has a rational point.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 7.7;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

namespace TauCeti

/-- If a pair `(a, b)` of nonzero elements of a field with `2 ≠ 0` has a conic field, then the conic
`a x² + b y² = 1` has a point. -/
theorem IsConicFieldOf.conicSymbol_eq_one {K F : Type*} [Field K] [NeZero (2 : K)] [Field F]
    [Algebra K F] {a b x y z : K} (h : IsConicFieldOf a b x y z F) (ha : a ≠ 0) (hb : b ≠ 0) :
    conicSymbol K a b = 1 := by
  obtain ⟨hne, hpt, -⟩ := isConicFieldOf_iff.mp h
  by_cases hz : z = 0
  · -- `x² = a y²` with `x ≠ 0`, so `(y / x, 0)` is a point.
    subst hz
    have hx : x ≠ 0 := by
      rintro rfl
      have hy : y = 0 := by simpa [ha] using hpt
      exact hne (by simp [hy])
    refine (conicSymbol_eq_one_iff a b).mpr ⟨y / x, 0, ?_⟩
    field_simp
    linear_combination -hpt
  · rw [conicSymbol_eq_one_iff_exists_eq_sq_sub_mul_sq two_ne_zero _ hb]
    refine ⟨x / z, y / z, ?_⟩
    field_simp
    linear_combination -hpt

variable {a b : ℤ}

/-- The conditions at `2` for `b ≡ 1 mod 4`: for an integral point `(X, Y, Z)` with coordinates that
are not all even, some twist by `t ∈ {1, -1, 2, -2}` is unramified over `ℚ(√(ab))` at `2` if
`a ≡ 1 mod 4` or `b ≡ 1 mod 8`, and two-minimal if `a ≡ 3 mod 4` and `b ≡ 5 mod 8`. -/
private theorem exists_forall_dyadic_of_mod_four_eq_one (ha : Squarefree a) (hb : Squarefree b)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hb4 : b % 4 = 1) {X Y Z : ℤ}
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hp : ¬(2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z)) :
    ∃ t ∈ ({1, -1, 2, -2} : Set ℤ), ∀ (F : Type*) [Field F] [NumberField F],
      IsConicFieldOf (a : ℚ) b (t * X) (t * Y) (t * Z) F →
        (a % 4 = 1 ∨ b % 8 = 1 → IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2) ∧
          (a % 4 = 3 → b % 8 = 5 → IsTwoMinimalAt a b F) := by
  have hne : ((X : ℚ), (Y : ℚ), (Z : ℚ)) ≠ 0 := by
    intro h
    simp only [Prod.mk_eq_zero, Int.cast_eq_zero] at h
    simp [h] at hp
  have hpt' : (X : ℚ) ^ 2 - a * (Y : ℚ) ^ 2 - b * (Z : ℚ) ^ 2 = 0 := by exact_mod_cast hpt
  by_cases ha4 : a % 4 = 1
  · obtain ⟨t, ht, h⟩ :=
      exists_forall_isUnramifiedOverQuadAt_two_of_mod_four_eq_one ha hb ha1 hb1 ha4 hb4 hne hpt'
    exact ⟨t, ht, fun F _ _ hF ↦ ⟨fun _ ↦ h F hF, by omega⟩⟩
  by_cases hb8 : b % 8 = 1
  · obtain ⟨t, ht, h⟩ :=
      exists_forall_isUnramifiedOverQuadAt_two_of_mod_eight_eq_one ha ha4 hb8 hne hpt'
    exact ⟨t, ht, fun F _ _ hF ↦ ⟨fun _ ↦ h F hF, by omega⟩⟩
  have ha3 : a % 4 = 3 := mod_four_eq_three_of_sq_sub_mul_sq_sub_mul_sq_eq_zero
    (Int.not_four_dvd_of_squarefree ha) ha4 (by omega) hne hpt'
  obtain ⟨⟨hX, hY⟩ | ⟨hX, hY⟩, -⟩ := emod_two_of_sq_sub_mul_sq_sub_mul_sq_eq_zero ha3 hb4 hpt hp
  · refine ⟨1, by simp, fun F _ _ hF ↦ ⟨by omega, fun _ _ ↦ ?_⟩⟩
    refine IsConicFieldOf.isTwoMinimalAt (u := X / 2) (v := Y / 2) (z := Z) ?_
    have hX' : (X : ℚ) = 2 * (X / 2 : ℤ) + 1 := by exact_mod_cast (by omega : X = 2 * (X / 2) + 1)
    have hY' : (Y : ℚ) = 2 * (Y / 2 : ℤ) := by exact_mod_cast (by omega : Y = 2 * (Y / 2))
    simpa [← hX', ← hY'] using hF
  · refine ⟨2, by simp, fun F _ _ hF ↦ ⟨by omega, fun _ _ ↦ ?_⟩⟩
    exact IsConicFieldOf.isTwoMinimalAt_of_two_mul (by simpa using hF) ha3 hX hY

/-- At the twist of a primitive integral point by `t ∈ {1, -1, 2, -2}` the conditions at odd primes
hold, so a conic field is minimally ramified as soon as the conditions at `2` hold. -/
private theorem isMinRamifiedOf_of_twist (ha : Squarefree a) (hb : Squarefree b) (ha1 : a ≠ 1)
    {X Y Z t : ℤ} (hprim : ∃ u v w : ℤ, u * X + v * Y + w * Z = 1)
    (ht : t ∈ ({1, -1, 2, -2} : Set ℤ)) {F : Type*} [Field F] [NumberField F]
    (hF : IsConicFieldOf (a : ℚ) b (t * X) (t * Y) (t * Z) F)
    (h2 : (a % 4 = 1 ∧ b % 4 = 1) ∨ a % 8 = 1 ∨ b % 8 = 1 →
      IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F 2)
    (hab : a % 4 = 3 → b % 8 = 5 → IsTwoMinimalAt a b F)
    (hba : b % 4 = 3 → a % 8 = 5 → IsTwoMinimalAt b a F) :
    IsMinRamifiedOf a b (t * X) (t * Y) (t * Z) F := by
  have hF' : IsConicFieldOf (a : ℚ) b (t * X : ℤ) (t * Y : ℤ) (t * Z : ℤ) F := by simpa using hF
  have key := (hF'.isMinRamifiedOf_iff ha hb ha1 fun p hp hp2 ⟨hX, hY, hZ⟩ ↦ ?_).mpr ⟨h2, hab, hba⟩
  · simpa using key
  -- A prime dividing all coordinates of the twist divides `t`, and so `2`.
  have hpt : (p : ℤ) ∣ t := dvd_of_dvd_mul_of_primitive hprim hX hY hZ
  have hpt2 : (p : ℤ) ∣ 2 := hpt.trans (by rcases ht with rfl | rfl | rfl | rfl <;> decide)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hpt2))

/-- The case `b ≡ 1 mod 4` of `Squarefree.exists_forall_isMinRamifiedOf`. -/
private theorem exists_forall_isMinRamifiedOf_of_mod_four_eq_one (ha : Squarefree a)
    (hb : Squarefree b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hb4 : b % 4 = 1) {X Y Z : ℤ}
    (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0) (hprim : ∃ u v w : ℤ, u * X + v * Y + w * Z = 1) :
    ∃ t ∈ ({1, -1, 2, -2} : Set ℤ), ∀ (F : Type*) [Field F] [NumberField F],
      IsConicFieldOf (a : ℚ) b (t * X) (t * Y) (t * Z) F →
        IsMinRamifiedOf a b (t * X) (t * Y) (t * Z) F := by
  obtain ⟨t, ht, h⟩ := exists_forall_dyadic_of_mod_four_eq_one ha hb ha1 hb1 hb4 hpt
    (not_two_dvd_and_two_dvd_and_two_dvd_of_primitive hprim)
  refine ⟨t, ht, fun F _ _ hF ↦ ?_⟩
  obtain ⟨h2, h2min⟩ := h F hF
  exact isMinRamifiedOf_of_twist ha hb ha1 hprim ht hF (fun h ↦ h2 (by omega)) h2min (by omega)

/-- **Minimally ramified twists.** Let `a, b ≠ 1` be squarefree integers and `(X, Y, Z)` a primitive
integral point of the conic `X² - a Y² - b Z² = 0`. Then for some `t ∈ {1, -1, 2, -2}`, every conic
field of `(a, b)` at the twisted point `(tX, tY, tZ)` is minimally ramified for `(a, b)`. -/
theorem _root_.Squarefree.exists_forall_isMinRamifiedOf (ha : Squarefree a) (hb : Squarefree b)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) {X Y Z : ℤ} (hpt : X ^ 2 - a * Y ^ 2 - b * Z ^ 2 = 0)
    (hprim : ∃ u v w : ℤ, u * X + v * Y + w * Z = 1) :
    ∃ t ∈ ({1, -1, 2, -2} : Set ℤ), ∀ (F : Type*) [Field F] [NumberField F],
      IsConicFieldOf (a : ℚ) b (t * X) (t * Y) (t * Z) F →
        IsMinRamifiedOf a b (t * X) (t * Y) (t * Z) F := by
  by_cases hb4 : b % 4 = 1
  · exact exists_forall_isMinRamifiedOf_of_mod_four_eq_one ha hb ha1 hb1 hb4 hpt hprim
  by_cases ha4 : a % 4 = 1
  · -- Exchange `a` and `b`: a conic field of `(a, b)` at `(x, y, z)` is one of `(b, a)` at
    -- `(2x, 2z, 2y)`, so the twist by `t` for `(a, b)` is the twist by `2t` for `(b, a)`.
    obtain ⟨t', ht', h⟩ := exists_forall_isMinRamifiedOf_of_mod_four_eq_one hb ha hb1 ha1 ha4
      (X := X) (Y := Z) (Z := Y) (by linear_combination hpt)
      (by obtain ⟨u, v, w, huvw⟩ := hprim; exact ⟨u, w, v, by linear_combination huvw⟩)
    have hnsa : ¬IsSquare a := ha.isSquare_int_iff_eq_one.not.mpr ha1
    have hnsb : ¬IsSquare b := hb.isSquare_int_iff_eq_one.not.mpr hb1
    obtain ⟨t, ht, c, hc, htc⟩ : ∃ t ∈ ({1, -1, 2, -2} : Set ℤ), ∃ c : ℚ, c ≠ 0 ∧
        (t' : ℚ) = c ^ 2 * (2 * t) := by
      rcases ht' with rfl | rfl | rfl | rfl
      exacts [⟨2, by simp, 1 / 2, by norm_num, by norm_num⟩,
        ⟨-2, by simp, 1 / 2, by norm_num, by norm_num⟩, ⟨1, by simp, 1, by norm_num, by norm_num⟩,
        ⟨-1, by simp, 1, by norm_num, by norm_num⟩]
    refine ⟨t, ht, fun F _ _ hF ↦ ?_⟩
    have hF' : IsConicFieldOf (b : ℚ) a (t' * X) (t' * Z) (t' * Y) F := by
      convert (hF.swap (Rat.isSquare_intCast_iff.not.mpr hnsa)
        (Rat.isSquare_intCast_iff.not.mpr hnsb)).sq_mul hc using 1 <;> rw [htc] <;> ring
    exact { (h F hF').swap hnsb hnsa with isConicFieldOf := hF }
  · exact ⟨1, by simp, fun F _ _ hF ↦ isMinRamifiedOf_of_twist ha hb ha1 hprim (by simp) hF
      (by omega) (by omega) (by omega)⟩

/-- **Minimally ramified fields at the multiples of a point.** Let `a, b ≠ 1` be squarefree integers
and `(x, y, z)` a nonzero rational point of the conic `x² - a y² - b z² = 0`. Then for some rational
number `t ≠ 0` there is a number field that is minimally ramified for `(a, b)` at
`(tx, ty, tz)`. -/
theorem _root_.Squarefree.exists_isMinRamifiedOf (ha : Squarefree a) (hb : Squarefree b)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) {x y z : ℚ} (hne : (x, y, z) ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) :
    ∃ t : ℚ, t ≠ 0 ∧ ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      IsMinRamifiedOf a b (t * x) (t * y) (t * z) F := by
  obtain ⟨q, X, Y, Z, hq, rfl, rfl, rfl, hpt', hprim⟩ :=
    exists_eq_mul_intCast_primitive_of_sq_sub_mul_sq_sub_mul_sq_eq_zero hne hpt
  obtain ⟨t, ht, h⟩ := ha.exists_forall_isMinRamifiedOf hb ha1 hb1 hpt' hprim
  have ht0 : (t : ℚ) ≠ 0 := by rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  have hmul (w : ℤ) : (t : ℚ) / q * (q * w) = t * w := by field_simp
  refine ⟨t / q, div_ne_zero ht0 hq, ?_⟩
  simp only [hmul]
  obtain ⟨F, _, _, hF⟩ := exists_isConicFieldOf (K := ℚ) (a := a) (b := b) (x := t * X)
    (y := t * Y) (z := t * Z) (by simpa [ht0, hq] using hne)
    (by linear_combination (t : ℚ) ^ 2 * (by exact_mod_cast hpt' :
      (X : ℚ) ^ 2 - a * (Y : ℚ) ^ 2 - b * (Z : ℚ) ^ 2 = 0))
  have : CharZero F := algebraRat.charZero F
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : NumberField F := { to_finiteDimensional := hF.finiteDimensional }
  exact ⟨F, _, this, h F hF⟩

/-- **Existence of minimally ramified fields.** For squarefree integers `a, b ≠ 1`, some number
field is minimally ramified for `(a, b)` exactly when the conic `a x² + b y² = 1` has a rational
point. -/
theorem _root_.Squarefree.exists_isMinRamified_iff (ha : Squarefree a) (hb : Squarefree b)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    (∃ (F : Type) (_ : Field F) (_ : NumberField F), IsMinRamified a b F) ↔
      conicSymbol ℚ (a : ℚ) b = 1 := by
  have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne_zero
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne_zero
  constructor
  · rintro ⟨F, _, _, h⟩
    obtain ⟨x, y, z, hF⟩ := isMinRamified_iff.mp h
    exact hF.isConicFieldOf.conicSymbol_eq_one ha0 hb0
  · rw [conicSymbol_eq_one_iff_exists_eq_sq_sub_mul_sq two_ne_zero _ hb0]
    rintro ⟨x, y, hxy⟩
    obtain ⟨t, -, F, _, _, hF⟩ := ha.exists_isMinRamifiedOf hb ha1 hb1 (x := x) (y := y) (z := 1)
      (by simp) (by linear_combination -hxy)
    exact ⟨F, ‹_›, ‹_›, hF.isMinRamified⟩

end TauCeti
