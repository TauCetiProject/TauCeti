/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel

/-!
# Square-zero elements: powers of `x + y` and the inverse of `1 + x`

In any semiring, if `x * x = 0` and `x` commutes with `y`, then only the terms of degree at most
one in `x` survive in the binomial expansion:
`(x + y) ^ (n + 1) = y ^ (n + 1) + (n + 1) • (x * y ^ n)`. In particular an element `x` with
`x ^ 2 = 0` satisfies `(1 + x) ^ n = 1 + n • x`. Hence, in a ring, `1 + x` has order dividing `n`
only when `n • x = 0`, so `x = 0` whenever `n` is invertible. For an endomorphism `1 + N` with
`N ∘ N = 0`, this says that a unipotent element of order invertible in the base field is the
identity.

Also, in a ring, `1 + x` is a unit with inverse `1 - x` when `x * x = 0`, and its integer powers
are `(1 + x) ^ n = 1 + n • x`. For scalars `s` and `t` of square zero, the factors `1 + s • X` and
`1 + t • Y` commute up to the factor `1 + (s * t) • (X * Y - Y * X)`.

## Main results

* `Commute.add_pow_succ_of_mul_self_eq_zero`: if `x` commutes with `y` and `x * x = 0`, then
  `(x + y) ^ (n + 1) = y ^ (n + 1) + (n + 1) • (x * y ^ n)`.
* `TauCeti.one_add_pow_of_sq_eq_zero`: `(1 + x) ^ n = 1 + n • x` when `x ^ 2 = 0`.
* `TauCeti.one_sub_pow_of_sq_eq_zero`: `(1 - x) ^ n = 1 - n • x` when `x ^ 2 = 0`.
* `TauCeti.semiconjBy_one_add_one_add_pow_iff_of_sq_eq_zero`: `y` intertwines `1 + x` and
  `(1 + x) ^ n` exactly when `y * x = n • (x * y)`.
* `TauCeti.eq_zero_of_one_add_pow_eq_one_of_sq_eq_zero`: if `x ^ 2 = 0`, `(1 + x) ^ n = 1` and
  `n` is a unit, then `x = 0`.
* `TauCeti.one_sub_mul_one_add_of_mul_self_eq_zero`,
  `TauCeti.one_add_mul_one_sub_of_mul_self_eq_zero`: `(1 ∓ x) (1 ± x) = 1` when `x * x = 0`, so
  `1 + x` is a unit with inverse `1 - x`.
* `TauCeti.oneAddSmulUnit`: for a square-zero scalar `e`, the units `1 + e • b` multiply
  by adding their parameters (`TauCeti.oneAddSmulUnit_mul_oneAddSmulUnit`), and homomorphisms
  compatible with the scalars act on the parameters (`TauCeti.map_val_oneAddSmulUnit`).
* `Units.oneAddSMul`: for a square-zero element `n`, the homomorphism `t ↦ 1 + t • n` from the
  additive group of scalars to the units. For matrices or quaternions these are unipotent
  one-parameter subgroups. A semilinear ring homomorphism carries one to another
  (`Units.map_oneAddSMul`).
* `TauCeti.one_add_smul_mul_one_add_smul_of_mul_self_eq_zero`: for scalars `s` and `t` of square
  zero, exchanging the factors of `(1 + s • X) * (1 + t • Y)` costs the factor
  `1 + (s * t) • (X * Y - Y * X)`.
* `TauCeti.val_zpow_of_val_eq_one_add_of_sq_eq_zero`: a unit `u = 1 + x` with `x ^ 2 = 0` has
  integer powers `u ^ n = 1 + n • x`.
-/

public section

variable {A : Type*}

namespace Commute

variable [Semiring A] {x y : A}

/-- If `x` commutes with `y` and `x * x = 0`, then only the terms of degree at most one in `x`
survive in the binomial expansion of `(x + y) ^ (n + 1)`. -/
theorem add_pow_succ_of_mul_self_eq_zero (h : Commute x y) (hx : x * x = 0) (n : ℕ) :
    (x + y) ^ (n + 1) = y ^ (n + 1) + (n + 1) • (x * y ^ n) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    have hxy : y * (x * y ^ n) = x * y ^ (n + 1) := by
      rw [← mul_assoc, ← h.eq, mul_assoc, pow_succ']
    have hxx : x * (x * y ^ n) = 0 := by rw [← mul_assoc, hx, zero_mul]
    rw [pow_succ', ih]
    simp only [add_mul, mul_add, mul_smul_comm, hxx, hxy, zero_add, ← pow_succ']
    rw [succ_nsmul _ (n + 1)]
    ac_rfl

end Commute

namespace TauCeti

/-- If `x ^ 2 = 0`, then `(1 + x) ^ n = 1 + n • x`. -/
theorem one_add_pow_of_sq_eq_zero [Semiring A] {x : A} (hx : x ^ 2 = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + n • x := by
  cases n with
  | zero => simp
  | succ n =>
    rw [add_comm, (Commute.one_right x).add_pow_succ_of_mul_self_eq_zero (by rw [← sq, hx])]
    simp

/-- If `x ^ 2 = 0`, then `(1 - x) ^ n = 1 - n • x`. -/
theorem one_sub_pow_of_sq_eq_zero [Ring A] {x : A} (hx : x ^ 2 = 0) (n : ℕ) :
    (1 - x) ^ n = 1 - n • x := by
  simpa only [← sub_eq_add_neg, smul_neg] using
    one_add_pow_of_sq_eq_zero (x := -x) (by rw [neg_sq, hx]) n

/-- If `x ^ 2 = 0`, then `y` intertwines `1 + x` and `(1 + x) ^ n` exactly when
`y * x = n • (x * y)`. -/
theorem semiconjBy_one_add_one_add_pow_iff_of_sq_eq_zero [Ring A] {x : A} (hx : x ^ 2 = 0) (y : A)
    (n : ℕ) : SemiconjBy y (1 + x) ((1 + x) ^ n) ↔ y * x = n • (x * y) := by
  rw [SemiconjBy, one_add_pow_of_sq_eq_zero hx, mul_add, add_mul, mul_one, one_mul,
    add_right_inj, smul_mul_assoc]

/-- If `x ^ 2 = 0` and `(1 + x) ^ n = 1` for some `n` invertible in `A`, then `x = 0`. -/
theorem eq_zero_of_one_add_pow_eq_one_of_sq_eq_zero [Ring A] {x : A} (hx : x ^ 2 = 0) {n : ℕ}
    (hn : IsUnit (n : A)) (h : (1 + x) ^ n = 1) : x = 0 := by
  rw [one_add_pow_of_sq_eq_zero hx, add_eq_left, nsmul_eq_mul] at h
  exact hn.mul_right_eq_zero.1 h

/-- `1 - x` is a left inverse of `1 + x` when `x * x = 0`. -/
theorem one_sub_mul_one_add_of_mul_self_eq_zero [Ring A] {x : A} (hx : x * x = 0) :
    (1 - x) * (1 + x) = 1 := by
  rw [← (Commute.one_left x).mul_self_sub_mul_self_eq', one_mul, hx, sub_zero]

/-- `1 - x` is a right inverse of `1 + x` when `x * x = 0`. -/
theorem one_add_mul_one_sub_of_mul_self_eq_zero [Ring A] {x : A} (hx : x * x = 0) :
    (1 + x) * (1 - x) = 1 := by
  rw [← (Commute.one_left x).mul_self_sub_mul_self_eq, one_mul, hx, sub_zero]

/-- **Exchanging two first-order factors.** If the scalars `s` and `t` satisfy `s * s = 0` and
`t * t = 0`, then exchanging `1 + s • X` and `1 + t • Y` costs the factor
`1 + (s * t) • (X * Y - Y * X)`. -/
theorem one_add_smul_mul_one_add_smul_of_mul_self_eq_zero {C : Type*} [CommSemiring C] [Ring A]
    [Algebra C A] {s t : C} (hs : s * s = 0) (ht : t * t = 0) (X Y : A) :
    (1 + s • X) * (1 + t • Y) =
      (1 + (s * t) • (X * Y - Y * X)) * ((1 + t • Y) * (1 + s • X)) := by
  have h₁ : s * t * s = 0 := by rw [mul_right_comm, hs, zero_mul]
  have h₂ : s * t * t = 0 := by rw [mul_assoc, ht, mul_zero]
  have h₃ : s * t * (t * s) = 0 := by rw [← mul_assoc, h₂, zero_mul]
  have h : (s * t) • (X * Y) = (s * t) • (X * Y - Y * X) + (t * s) • (Y * X) := by
    rw [smul_sub, mul_comm t s, sub_add_cancel]
  -- The products of `(s * t) • (X * Y - Y * X)` with the terms divisible by `s` or `t` vanish.
  simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul, h₁, h₂, h₃, zero_smul]
  rw [h]
  abel

/-- If a unit `u` is `1 + x` with `x ^ 2 = 0`, then `u ^ n = 1 + n • x` for every integer `n`. -/
theorem val_zpow_of_val_eq_one_add_of_sq_eq_zero [Ring A] {u : Aˣ} {x : A}
    (hu : (u : A) = 1 + x) (hx : x ^ 2 = 0) (n : ℤ) : ((u ^ n : Aˣ) : A) = 1 + n • x := by
  have hinv : ((u⁻¹ : Aˣ) : A) = 1 + -x :=
    Units.inv_eq_of_mul_eq_one_right <| by
      rw [hu, ← sub_eq_add_neg, one_add_mul_one_sub_of_mul_self_eq_zero (by rw [← sq, hx])]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hu,
      one_add_pow_of_sq_eq_zero hx, natCast_zsmul]
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hinv,
      one_add_pow_of_sq_eq_zero (by rw [neg_sq, hx]), negSucc_zsmul, smul_neg]

section

variable {K : Type*} [Mul K] [Zero K] [Ring A] [SMulWithZero K A]
  [IsScalarTower K K A] [IsScalarTower K A A] [SMulCommClass K A A] {e : K} (he : e * e = 0)

/-- The unit `1 + e • b` with inverse `1 - e • b` for a square-zero scalar `e`. -/
def oneAddSmulUnit (b : A) : Aˣ :=
  have hs : (e • b) * (e • b) = 0 := by rw [smul_mul_smul_comm, he, zero_smul]
  ⟨1 + e • b, 1 - e • b, one_add_mul_one_sub_of_mul_self_eq_zero hs,
    one_sub_mul_one_add_of_mul_self_eq_zero hs⟩

@[simp]
theorem val_oneAddSmulUnit (b : A) : (oneAddSmulUnit he b : A) = 1 + e • b := by
  simp [oneAddSmulUnit]

@[simp]
theorem val_inv_oneAddSmulUnit (b : A) : (↑(oneAddSmulUnit he b)⁻¹ : A) = 1 - e • b := by
  simp [oneAddSmulUnit]

@[simp]
theorem oneAddSmulUnit_zero : oneAddSmulUnit he (0 : A) = 1 := by
  apply Units.ext
  simp

/-- Multiplication adds the parameters in reverse order, as in composition of left actions. -/
@[simp]
theorem oneAddSmulUnit_mul_oneAddSmulUnit (b c : A) :
    oneAddSmulUnit he c * oneAddSmulUnit he b = oneAddSmulUnit he (b + c) := by
  apply Units.ext
  -- SMulWithZero lacks smul_add, so distribute left multiplication by e • 1 instead.
  have hadd : e • (b + c) = e • b + e • c := by
    simpa only [smul_mul_assoc, one_mul] using mul_add (e • (1 : A)) b c
  simp only [Units.val_mul, val_oneAddSmulUnit, add_mul, mul_add, mul_one, one_mul,
    smul_mul_smul_comm, he, zero_smul, add_zero, hadd]
  abel

/-- Negating the parameter inverts the square-zero unit. -/
@[simp]
theorem oneAddSmulUnit_neg (b : A) : oneAddSmulUnit he (-b) = (oneAddSmulUnit he b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [oneAddSmulUnit_mul_oneAddSmulUnit, add_neg_cancel, oneAddSmulUnit_zero]

end

/-- A ring homomorphism which is compatible with the scalars carries the unit `1 + e • b` to the
unit `1 + e • f b`. -/
theorem map_val_oneAddSmulUnit {K B F : Type*} [CommSemiring K] [Ring A] [Ring B] [Algebra K A]
    [Algebra K B] [FunLike F A B] [RingHomClass F A B] {e : K} (he : e * e = 0) (f : F)
    (hf : ∀ r, f (algebraMap K A r) = algebraMap K B r) (b : A) :
    f (oneAddSmulUnit he b : A) = oneAddSmulUnit he (f b) := by
  rw [val_oneAddSmulUnit, val_oneAddSmulUnit, map_add, map_one,
    map_smul_of_commutes f (map_mul f) hf]

end TauCeti

namespace Units

variable (R : Type*) [Semiring R] [Ring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] {n : A}

/-- For an element `n` of square zero, the homomorphism `t ↦ 1 + t n` from the additive group of `R`
to the units of `A`. For a scalar of square zero see `TauCeti.oneAddSmulUnit`. -/
def oneAddSMul (hn : n * n = 0) : Multiplicative R →* Aˣ :=
  have hs (t : R) : (t • n) * (t • n) = 0 := by rw [smul_mul_smul_comm, hn, smul_zero]
  { toFun t := ⟨1 + t.toAdd • n, 1 - t.toAdd • n,
      TauCeti.one_add_mul_one_sub_of_mul_self_eq_zero (hs _),
      TauCeti.one_sub_mul_one_add_of_mul_self_eq_zero (hs _)⟩
    map_one' := by ext; simp
    map_mul' s t := by
      ext
      simp [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hn, add_smul, add_assoc] }

variable {R}

@[simp]
theorem val_oneAddSMul (hn : n * n = 0) (t : Multiplicative R) :
    (oneAddSMul R hn t : A) = 1 + t.toAdd • n := (rfl)

@[simp]
theorem val_inv_oneAddSMul (hn : n * n = 0) (t : Multiplicative R) :
    ((oneAddSMul R hn t)⁻¹ : Aˣ).val = 1 - t.toAdd • n := (rfl)

/-- A ring homomorphism `f` that is semilinear over `φ` carries the unit `1 + t n` to
`1 + φ(t) f(n)`. -/
theorem map_oneAddSMul {S B : Type*} [Semiring S] [Ring B] [Module S B] [IsScalarTower S B B]
    [SMulCommClass S B B] (hn : n * n = 0) (f : A →+* B) (hfn : f n * f n = 0) {φ : R → S}
    (hf : ∀ (r : R) (x : A), f (r • x) = φ r • f x) (t : Multiplicative R) :
    Units.map f.toMonoidHom (oneAddSMul R hn t) = oneAddSMul S hfn (.ofAdd (φ t.toAdd)) := by
  ext
  simp [hf]

end Units
