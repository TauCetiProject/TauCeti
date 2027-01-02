/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Nat.Choose.Basic

/-!
# Powers of negative one in a ground ring

This file provides the cast to a type with an integer cast (in particular, a ground ring) of
Mathlib's unit-valued sign character `Int.negOnePow : ℤ → ℤˣ`; the cast factors through `ℤ`.

## Main definitions

* `TauCeti.negOnePowCast`: the scalar `(-1) ^ e` cast via `ℤ`.

## Main results

* `TauCeti.map_val_neg_one_zpow`: ring homomorphisms preserve the integer powers of the unit `-1`.
* `TauCeti.negOnePowCast_eq_of_even_sub`: exponents of the same parity give the same sign.
* `TauCeti.negOnePowCast_mul_finsum`: multiplication by a ground-ring sign commutes with `finsum`.
* `TauCeti.negOnePowCast_sum`: the sign of a finite sum is the product of the signs of its terms.
* `TauCeti.sum_range_negOnePowCast_telescope`: an alternating sum of products, in which one
  factor is replaced by a two-term correction, telescopes.
* `TauCeti.negOnePow_smul_eq_negOnePowCast_smul`: the unit-valued sign and its ground-ring cast
  induce the same scalar action on a module.
* `TauCeti.negOnePowCast_smul_mem`: the ground-ring signs preserve every set closed under negation
  (such as an additive subgroup).
* `TauCeti.map_negOnePowCast_smul`: additive homomorphisms commute with the ground-ring signs.
* `TauCeti.negOnePow_smul_eq_self_of_neg_one_eq_one`: the signs act trivially when `-1 = 1` in
  the ground ring.
* `Int.negOnePow_smul_negOnePow_smul`, `TauCeti.neg_one_pow_smul_neg_one_pow_smul`: the
  unit-valued sign and the power `(-1) ^ n` act as involutions.
* `TauCeti.neg_one_pow_smul_eq_neg_one_pow_smul`: the sign `(-1) ^ j` acts in the same way
  whichever ring of scalars it is taken in.
* `TauCeti.neg_one_pow_mul_eq_neg_one_pow_smul`: left multiplication by `(-1) ^ n` in a ring is
  the action of the scalar sign `(-1) ^ n`.
* `TauCeti.neg_one_pow_smul_mem`: the power `(-1) ^ j` from the scalars preserves every set closed
  under negation (such as an additive subgroup).
* `TauCeti.neg_one_pow_mul_succ_div_two_succ`: the signs of successive triangular numbers, as
  natural-number powers of `-1`.
* `TauCeti.neg_one_pow_mul_succ_div_two_mul_neg_one_pow_mul_succ_div_two`: the signs of the
  triangular numbers of `a`, `b` and `a + 1 + b` combine to `(-1) ^ ((a + 1) (b + 1))`.
* `Int.negOnePow_mul_one_sub`, `Int.negOnePow_mul_two_sub`,
  `Int.negOnePow_mul_self_sub_mul_self`: signs of quadratic products.
* `Int.negOnePow_sub_sub_one`, `Int.negOnePow_eq_neg_iff`,
  `Int.negOnePow_mul_negOnePow_sub`, `Int.negOnePow_add_one_sub`,
  `Int.negOnePow_mul_negOnePow_eq_iff`: the parity identities behind the sign cancellations
  of twisted differentials.
* `Int.negOnePow_mul_negOnePow_mul_neg`: the sign `(-1) ^ (d (q - d))` of a reindexing by `d`.
* `Int.negOnePow_mul_mul_negOnePow`: the signs `(-1) ^ (n d)` and `(-1) ^ n` combine to
  `(-1) ^ (n (d + n))`.
* `TauCeti.negOnePow_smul_op_smul_negOnePow_smul_op_smul`: reassociating two right actions past
  two signs.
* `TauCeti.negOnePow_smul_algebraMap_mul_algebraMap`: an odd sign times a product of two scalars
  of an algebra is minus the scalar of the product.
-/

public section

universe uR uA uI uM

namespace TauCeti

section NegOnePowCast

section IntCast

variable {R : Type uR} [IntCast R]

variable (R) in
/-- The scalar `(-1) ^ e` cast via `ℤ`. -/
def negOnePowCast (e : ℤ) : R := ((e.negOnePow : ℤ) : R)

/-- The ground-ring sign is the cast of Mathlib's `Int.negOnePow`. -/
theorem negOnePowCast_eq_intCast (e : ℤ) : negOnePowCast R e = ((e.negOnePow : ℤ) : R) :=
  (rfl)

@[simp]
theorem negOnePowCast_neg (a : ℤ) : negOnePowCast R (-a) = negOnePowCast R a := by
  simp [negOnePowCast]

/-- Two exponents of the same parity give the same ground-ring sign. -/
theorem negOnePowCast_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    negOnePowCast R a = negOnePowCast R b := by
  rw [negOnePowCast, negOnePowCast, (Int.negOnePow_eq_iff _ _).2 h]

end IntCast

section AddGroupWithOne

variable {R : Type uR} [AddGroupWithOne R]

@[simp]
theorem negOnePowCast_zero : negOnePowCast R 0 = 1 := by simp [negOnePowCast]

@[simp]
theorem negOnePowCast_one : negOnePowCast R 1 = -1 := by simp [negOnePowCast]

@[simp]
theorem negOnePowCast_two_mul (a : ℤ) : negOnePowCast R (2 * a) = 1 := by
  simp [negOnePowCast]

theorem negOnePowCast_even {e : ℤ} (he : Even e) : negOnePowCast R e = 1 := by
  simp [negOnePowCast, Int.negOnePow_even _ he]

theorem negOnePowCast_odd {e : ℤ} (he : Odd e) : negOnePowCast R e = -1 := by
  simp [negOnePowCast, Int.negOnePow_odd _ he]

end AddGroupWithOne

section NonAssocRing

variable {R : Type uR} [NonAssocRing R]

theorem negOnePowCast_add (a b : ℤ) :
    negOnePowCast R (a + b) = negOnePowCast R a * negOnePowCast R b := by
  simp [negOnePowCast, Int.negOnePow_add]

/-- The scalar `(-1) ^ e` squares to one. -/
@[simp]
theorem negOnePowCast_mul_self (e : ℤ) : negOnePowCast R e * negOnePowCast R e = 1 := by
  rw [← negOnePowCast_add, ← two_mul, negOnePowCast_two_mul]

/-- The scalar `(-1) ^ e` is left-regular, since it is `1` or `-1`. -/
theorem isLeftRegular_negOnePowCast (e : ℤ) : IsLeftRegular (negOnePowCast R e) := by
  rcases Int.even_or_odd e with he | he
  · rw [negOnePowCast_even he]
    exact isRegular_one.left
  · rw [negOnePowCast_odd he]
    intro x y h
    simpa using h

/-- Multiplication by the scalar `(-1) ^ e` commutes with `finsum`, without any finiteness
assumption on the support. -/
theorem negOnePowCast_mul_finsum {ι : Type uI} (e : ℤ) (f : ι → R) :
    negOnePowCast R e * ∑ᶠ i, f i = ∑ᶠ i, negOnePowCast R e * f i :=
  (isLeftRegular_negOnePowCast e).mul_finsum f

end NonAssocRing

section Ring

variable {R : Type uR} [Ring R]

/-- Integer powers of the unit `-1` coerce to the ground-ring sign. -/
theorem val_neg_one_zpow_eq_negOnePowCast (k : ℤ) :
    (↑((-1 : Rˣ) ^ k) : R) = negOnePowCast R k := by
  let φ : ℤˣ →* Rˣ := Units.map (Int.castRingHom R).toMonoidHom
  have hφ : φ (-1) = -1 := by ext; simp [φ]
  have hpow : φ (k.negOnePow) = (-1 : Rˣ) ^ k := by rw [Int.negOnePow_def, map_zpow, hφ]
  rw [negOnePowCast_eq_intCast]
  exact (congrArg (fun u : Rˣ ↦ (u : R)) hpow).symm

/-- A ring homomorphism sends the integer powers of the unit `-1` to those of the unit `-1`. -/
theorem map_val_neg_one_zpow {S F : Type*} [Ring S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (k : ℤ) : f ↑((-1 : Rˣ) ^ k) = ↑((-1 : Sˣ) ^ k) := by
  simp only [val_neg_one_zpow_eq_negOnePowCast, negOnePowCast_eq_intCast, map_intCast]

section

variable {A : Type uA} [AddCommGroup A] [Module R A]

/-- A sign `(-1) ^ e`, acting through the units of `ℤ`, acts as its cast to the ground ring. -/
theorem negOnePow_smul_eq_negOnePowCast_smul (e : ℤ) (a : A) :
    e.negOnePow • a = negOnePowCast R e • a := by
  rw [negOnePowCast, Units.smul_def, ← Int.cast_smul_eq_zsmul R]

/-- A ground-ring sign `(-1) ^ e` preserves membership in any set closed under negation, such as
an additive subgroup, even one that is not closed under the scalar action. -/
theorem negOnePowCast_smul_mem {S : Type*} [SetLike S A] [NegMemClass S A] {H : S}
    (e : ℤ) {a : A} (ha : a ∈ H) : negOnePowCast R e • a ∈ H := by
  rcases Int.even_or_odd e with he | he
  · simpa [negOnePowCast_even he] using ha
  · simpa [negOnePowCast_odd he, neg_one_smul] using neg_mem ha

/-- Additive homomorphisms between modules commute with the ground-ring signs `(-1) ^ e`. -/
theorem map_negOnePowCast_smul {B F : Type*} [AddCommGroup B] [Module R B] [FunLike F A B]
    [AddMonoidHomClass F A B] (f : F) (e : ℤ) (a : A) :
    f (negOnePowCast R e • a) = negOnePowCast R e • f a := by
  simp only [← negOnePow_smul_eq_negOnePowCast_smul, Units.smul_def, map_zsmul]

/-- When `-1 = 1` in the ground ring, as in `ZMod 2`, every sign `(-1) ^ e` acts trivially on
its modules. -/
theorem negOnePow_smul_eq_self_of_neg_one_eq_one (h1 : (-1 : R) = 1) (e : ℤ) (a : A) :
    e.negOnePow • a = a := by
  rcases Int.units_eq_one_or e.negOnePow with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, ← neg_one_smul R a, h1, one_smul]

end

variable {A : Type uA}

/-- The scalar `(-1) ^ e` acts as an involution. -/
@[simp]
theorem negOnePowCast_smul_negOnePowCast_smul [MulAction R A] (e : ℤ) (a : A) :
    negOnePowCast R e • (negOnePowCast R e • a) = a := by
  rw [smul_smul, ← negOnePowCast_add, ← two_mul, negOnePowCast_two_mul, one_smul]

@[simp]
theorem negOnePowCast_smul_eq_zero_iff [AddMonoid A] [DistribMulAction R A] (e : ℤ) (a : A) :
    negOnePowCast R e • a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← negOnePowCast_smul_negOnePowCast_smul (R := R) e a, h, smul_zero]

end Ring

end NegOnePowCast

section NegOnePowSMul

/-- The sign `(-1) ^ e`, acting through the units of `ℤ`, acts as an involution. -/
@[simp]
theorem _root_.Int.negOnePow_smul_negOnePow_smul {A : Type uA} [MulAction ℤˣ A] (e : ℤ) (a : A) :
    e.negOnePow • e.negOnePow • a = a := by
  rw [smul_smul, Int.units_mul_self, one_smul]

/-- The sign `(-1) ^ n`, acting through any monoid with a distributive negation, acts as an
involution. -/
@[simp]
theorem neg_one_pow_smul_neg_one_pow_smul {R : Type uR} [Monoid R] [HasDistribNeg R]
    {B : Type uA} [MulAction R B] (n : ℕ) (b : B) :
    (-1 : R) ^ n • (-1 : R) ^ n • b = b := by
  rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_smul]

/-- The sign `(-1) ^ j` acts on a module in the same way whichever ring of scalars it is taken in,
for instance as a complex and as a real scalar on a complex vector space. No compatibility between
the two actions is needed, since both send `a` to itself or to its additive inverse. -/
theorem neg_one_pow_smul_eq_neg_one_pow_smul (R : Type uR) {S A : Type*} [Ring R] [Ring S]
    [AddCommMonoid A] [Module R A] [Module S A] (j : ℕ) (a : A) :
    (-1 : S) ^ j • a = (-1 : R) ^ j • a := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup R
  rcases j.even_or_odd with h | h <;> simp [h.neg_one_pow]

/-- Left multiplication by the sign `(-1) ^ n` in a ring `B` is the action of the sign
`(-1) ^ n` of the scalars `R`. -/
theorem neg_one_pow_mul_eq_neg_one_pow_smul (R : Type uR) {B : Type uA} [Ring R] [Ring B]
    [Module R B] (n : ℕ) (x : B) :
    (-1 : B) ^ n * x = (-1 : R) ^ n • x := by
  rw [← smul_eq_mul, neg_one_pow_smul_eq_neg_one_pow_smul R]

/-- A sign `(-1) ^ j` from the scalars preserves membership in any set closed under negation, such
as an additive subgroup, even one that is not closed under the scalar action. -/
theorem neg_one_pow_smul_mem {R M S : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [SetLike S M] [NegMemClass S M] {H : S} {x : M} (hx : x ∈ H) (j : ℕ) :
    ((-1 : R) ^ j) • x ∈ H := by
  simpa only [negOnePowCast_eq_intCast, Int.cast_negOnePow_natCast] using
    negOnePowCast_smul_mem (R := R) (j : ℤ) hx

end NegOnePowSMul

section Parity

/-- The signs of successive triangular numbers differ by the sign of the new summand.
This identity holds in all integer degrees, including negative degrees. -/
theorem _root_.Int.negOnePow_mul_succ_div_two_succ (k : ℤ) :
    ((k + 1) * (k + 1 + 1) / 2).negOnePow =
      (k + 1).negOnePow * (k * (k + 1) / 2).negOnePow := by
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by decide), Int.negOnePow_add, mul_comm]

/-- Multiplying the sign of the triangular number `(k + 1)(k + 2)/2` by `(-1)^(k + 1)` gives the
sign of the previous triangular number `k(k + 1)/2`, in all integer degrees. -/
theorem _root_.Int.negOnePow_mul_succ_div_two_succ_mul (k : ℤ) :
    ((k + 1) * (k + 1 + 1) / 2).negOnePow * (k + 1).negOnePow = (k * (k + 1) / 2).negOnePow := by
  rw [Int.negOnePow_mul_succ_div_two_succ, mul_comm, ← mul_assoc, Int.units_mul_self, one_mul]

/-- The signs `(-1) ^ (n * (n + 1) / 2)` of successive triangular numbers differ by the sign of
the new summand. This is the natural-number-exponent form of `Int.negOnePow_mul_succ_div_two_succ`,
for powers of `-1` in any monoid with a distributive negation. -/
theorem neg_one_pow_mul_succ_div_two_succ {M : Type uM} [Monoid M] [HasDistribNeg M] (n : ℕ) :
    (-1 : M) ^ ((n + 1) * (n + 1 + 1) / 2) = (-1) ^ (n + 1) * (-1) ^ (n * (n + 1) / 2) := by
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos, pow_add, pow_mul_comm]

/-- The signs `(-1) ^ T(n)` of the triangular numbers `T(n) = n (n + 1) / 2` satisfy
`(-1) ^ T(a) * (-1) ^ T(b) = (-1) ^ ((a + 1) (b + 1)) * (-1) ^ T(a + 1 + b)`, since
`T(a + 1 + b) = T(a) + T(b) + (a + 1) (b + 1)`. -/
theorem neg_one_pow_mul_succ_div_two_mul_neg_one_pow_mul_succ_div_two {M : Type uM} [Monoid M]
    [HasDistribNeg M] (a b : ℕ) :
    (-1 : M) ^ (a * (a + 1) / 2) * (-1) ^ (b * (b + 1) / 2) =
      (-1) ^ ((a + 1) * (b + 1)) * (-1) ^ ((a + 1 + b) * (a + 1 + b + 1) / 2) := by
  have htri (n : ℕ) : n * (n + 1) / 2 = (n + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  rw [htri, htri, htri, add_assoc (a + 1), Nat.add_choose_two (a + 1) (b + 1), ← pow_add, ← pow_add]
  exact neg_one_pow_congr (by simp only [Nat.even_iff]; omega)

/-- The product of an integer and one minus that integer is even, so its sign is one. -/
@[simp]
theorem _root_.Int.negOnePow_mul_one_sub (n : ℤ) :
    (n * (1 - n)).negOnePow = 1 := by
  rw [Int.negOnePow_eq_one_iff]
  simpa only [← mul_neg, neg_sub] using n.even_mul_pred_self.neg

/-- The product of an integer and two minus that integer has the same parity as the integer. -/
@[simp]
theorem _root_.Int.negOnePow_mul_two_sub (n : ℤ) :
    (n * (2 - n)).negOnePow = n.negOnePow := by
  simp only [mul_sub, mul_comm n 2, Int.negOnePow_sub, Int.negOnePow_two_mul,
    Int.negOnePow_mul_self, one_mul]

/-- A difference of squares has the sign of the sum of the integers squared:
`(-1) ^ (a * a - b * b) = (-1) ^ (a + b)`. -/
theorem _root_.Int.negOnePow_mul_self_sub_mul_self (a b : ℤ) :
    (a * a - b * b).negOnePow = (a + b).negOnePow := by
  rw [Int.negOnePow_sub, Int.negOnePow_mul_self, Int.negOnePow_mul_self, Int.negOnePow_add]

/-- Two signs are opposite if and only if their exponents differ by an odd integer. -/
theorem _root_.Int.negOnePow_eq_neg_iff (a b : ℤ) :
    a.negOnePow = -b.negOnePow ↔ Odd (a - b) := by
  rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff, sub_add_eq_sub_sub, even_sub_one]

/-- Reversing a difference and shifting it by one flips the sign:
`(-1) ^ (a - b - 1) = -(-1) ^ (b - a)`. -/
theorem _root_.Int.negOnePow_sub_sub_one (a b : ℤ) :
    (a - b - 1).negOnePow = -(b - a).negOnePow :=
  (Int.negOnePow_eq_neg_iff _ _).2 ⟨a - b - 1, by omega⟩

/-- Multiplying the sign of `i - j` by the sign of `i` gives the sign of `j`. -/
theorem _root_.Int.negOnePow_mul_negOnePow_sub (i j : ℤ) :
    i.negOnePow * (i - j).negOnePow = j.negOnePow := by
  rw [Int.negOnePow_sub, ← mul_assoc, Int.units_mul_self, one_mul]

/-- Shifting a difference up or down by one gives the same sign:
`(-1) ^ (i + 1 - j) = (-1) ^ (i - j - 1)`. -/
theorem _root_.Int.negOnePow_add_one_sub (i j : ℤ) :
    (i + 1 - j).negOnePow = (i - j - 1).negOnePow := by
  rw [Int.negOnePow_eq_iff]
  exact ⟨1, by ring⟩

/-- A product of two signs equals a third sign if and only if the sum of the first two exponents
has the same parity as the third. -/
theorem _root_.Int.negOnePow_mul_negOnePow_eq_iff (a b c : ℤ) :
    a.negOnePow * b.negOnePow = c.negOnePow ↔ Even (a + b - c) := by
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]

/-- The signs `(-1) ^ d` and `(-1) ^ (q (-d))` combine to `(-1) ^ (d (q - d))`: the exponents
differ by `d (d + 1) - 2 d q`, which is even. -/
theorem _root_.Int.negOnePow_mul_negOnePow_mul_neg (d q : ℤ) :
    d.negOnePow * (q * -d).negOnePow = (d * (q - d)).negOnePow := by
  rw [mul_sub, Int.negOnePow_sub, Int.negOnePow_mul_self, mul_neg, Int.negOnePow_neg,
    mul_comm q d, mul_comm]

/-- The signs `(-1) ^ (n d)` and `(-1) ^ n` combine to `(-1) ^ (n (d + n))`, since
`(-1) ^ (n n) = (-1) ^ n`. -/
theorem _root_.Int.negOnePow_mul_mul_negOnePow (n d : ℤ) :
    (n * d).negOnePow * n.negOnePow = (n * (d + n)).negOnePow := by
  rw [mul_add, Int.negOnePow_add, Int.negOnePow_mul_self]

end Parity

section OppositeAction

variable {A : Type uA} {M : Type uM} [Semigroup A] [SubtractionMonoid M] [SemigroupAction Aᵐᵒᵖ M]
  [SMulCommClass Aᵐᵒᵖ ℤˣ M]

/-- Reassociating two right actions past two signs: when the shifts `n` and `m` add up to an odd
integer, the two signs combine to a single opposite sign. -/
theorem negOnePow_smul_op_smul_negOnePow_smul_op_smul {q n m : ℤ} (hnm : Odd (n + m))
    (a b : A) (α : M) :
    (q + n).negOnePow • (MulOpposite.op a • (q.negOnePow • (MulOpposite.op b • α))) =
      -(m.negOnePow • (MulOpposite.op (b * a) • α)) := by
  have hsign : (q + n).negOnePow * q.negOnePow = -m.negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_neg_iff]
    obtain ⟨k, hk⟩ := hnm
    exact ⟨q + k - m, by omega⟩
  rw [smul_comm (MulOpposite.op a) q.negOnePow, MulOpposite.op_mul, mul_smul]
  simp only [Units.smul_def]
  rw [← mul_zsmul, ← Units.val_mul, hsign, Units.val_neg, neg_zsmul]

end OppositeAction

section Algebra

/-- A product of two scalars of an `R`-algebra with the sign `(-1) ^ k` is minus the scalar of the
product, if `k` is odd whenever the first scalar is nonzero. -/
theorem negOnePow_smul_algebraMap_mul_algebraMap {R : Type uR} {A : Type uA} [CommSemiring R]
    [Ring A] [Algebra R A] {r : R} {k : ℤ} (hk : algebraMap R A r ≠ 0 → Odd k) (s : R) :
    k.negOnePow • (algebraMap R A r * algebraMap R A s) = -algebraMap R A (r * s) := by
  by_cases hr : algebraMap R A r = 0
  · simp [hr]
  · rw [Int.negOnePow_odd k (hk hr), Units.neg_smul, one_smul, map_mul]

end Algebra

section CommRing

variable {R : Type uR} [CommRing R]

/-- The sign of a finite sum is the product of the signs of its terms: the sign character turns
addition into multiplication, so it distributes over `Finset.sum`. -/
theorem negOnePowCast_sum {ι : Type uI} (s : Finset ι) (f : ι → ℤ) :
    negOnePowCast R (∑ i ∈ s, f i) = ∏ i ∈ s, negOnePowCast R (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons, negOnePowCast_add, ih]

/-- **Telescoping an alternating sum of products.** The `p`-th summand is
`α 0 ⋯ α (p - 1) · (ε p · β p + α p · ε (p + 1)) · β (p + 1) ⋯ β (n - 1)`, that is, the factor
`β p` of `α 0 ⋯ α (p - 1) · β p ⋯ β (n - 1)` is replaced by `ε p · β p + α p · ε (p + 1)`.
Writing `u q = (-1) ^ q · α 0 ⋯ α (q - 1) · ε q · β q ⋯ β (n - 1)`, the signed `p`-th summand
is `u p - u (p + 1)`, so the alternating sum over `p < n` telescopes to `u 0 - u n`. -/
theorem sum_range_negOnePowCast_telescope (n : ℕ) (α β ε : ℕ → R) :
    ∑ p ∈ Finset.range n, negOnePowCast R (p : ℤ) * ((∏ i ∈ Finset.range p, α i) *
        (ε p * β p + α p * ε (p + 1)) * ∏ i ∈ Finset.Ico (p + 1) n, β i) =
      ε 0 * ∏ i ∈ Finset.range n, β i -
        negOnePowCast R (n : ℤ) * ((∏ i ∈ Finset.range n, α i) * ε n) := by
  set u : ℕ → R := fun q ↦ negOnePowCast R (q : ℤ) *
    ((∏ i ∈ Finset.range q, α i) * ε q * ∏ i ∈ Finset.Ico q n, β i) with hu
  have hterm : ∀ p ∈ Finset.range n, negOnePowCast R (p : ℤ) * ((∏ i ∈ Finset.range p, α i) *
      (ε p * β p + α p * ε (p + 1)) * ∏ i ∈ Finset.Ico (p + 1) n, β i) = u p - u (p + 1) := by
    intro p hp
    simp only [hu, Finset.prod_eq_prod_Ico_succ_bot (Finset.mem_range.1 hp),
      Finset.prod_range_succ, Nat.cast_succ, negOnePowCast_add, negOnePowCast_one]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
  simp only [hu, Nat.Ico_zero_eq_range, Finset.prod_range_zero, Finset.Ico_self,
    Finset.prod_empty, Nat.cast_zero, negOnePowCast_zero]
  ring

end CommRing

end TauCeti
