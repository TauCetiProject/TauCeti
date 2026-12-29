/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Ring.Semiconj

/-!
# Commutators in semirings and rings

This file records identities for translating a commutator eigenvector relation, moving elements
past powers when the two elements almost commute, and commuting successive correction terms.
Integer translation needs only a nonassociative ring; the other results use associativity.

Over a semiring the hypothesis is written as a relation, `x * y = y * x + z`, since there is no
subtraction to form a commutator with: the power identities need only that `z` commutes with the
element being powered. Over a ring the same `z` is the commutator `x * y - y * x`. Iterating the
commutator with `y` gives nilpotency bounds when the relevant factorial acts injectively.
In particular, over a ring without additive torsion, if `x` is nilpotent and `y` commutes with `z`,
then `z` is nilpotent.

For elements `a`, `b`, `c` of a non-unital ring, the double commutator of a square is
`⁅⁅a * a, b⁆, c⁆ = a * ⁅⁅a, b⁆, c⁆ + ⁅a, c⁆ * ⁅a, b⁆ + ⁅a, b⁆ * ⁅a, c⁆ + ⁅⁅a, b⁆, c⁆ * a`.
When `a` is a first-order differential operator and `b`, `c` are multiplication operators, the
outer terms vanish, so this computes the second-order symbol of `a²` from the first-order symbol
of `a`.

The last section computes the group commutator of two units of the form `1 + A` and `1 + B` with
square-zero `A`, `B` and vanishing product `A * B * A`: it is
`1 + ⁅A, B⁆ + B * A * B`. If `B * A * B` also vanishes, this reduces to `1 + ⁅A, B⁆`, for the
Lie bracket `⁅A, B⁆ = A * B - B * A` of the ring.

## Main results

* `TauCeti.mul_mul_eq_mul_mul_add_mul`: a commutator relation multiplied by a further factor on the
  right, for products associated to the right.
* `TauCeti.add_intCast_mul_eq_mul_add_intCast`: translating the first argument of an
  integer-eigenvector commutator relation preserves its eigenvalue.
* `TauCeti.Associative.mul_pow_eq_pow_mul_add_zsmul`: moving an element past a power of an
  integer-eigenvector for its commutator.
* `TauCeti.Associative.mul_pow_eq_pow_mul_add_intCast`: the same identity in shifted-factor form.
* `TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq`: moving an element across a
  power releases that many copies of the correction term, when that term commutes with the element
  being powered.
* `TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul`: the shifted-factor form for an
  additive shift commuting with the element being powered.
* `TauCeti.Associative.pow_mul_eq_mul_pow_add_nsmul_of_commutator_eq`: the mirrored orientation,
  moving an element across a power standing to its left.
* `TauCeti.Associative.pow_mul_eq_add_nsmul_mul_pow`: the mirrored shifted-factor form.
* `TauCeti.Associative.mul_pow_succ_sub_pow_succ_mul`: the commutator of `x` with `y ^ (n + 1)` is
  `∑_{a + b = n} y ^ a * (x * y - y * x) * y ^ b`, with no commutation hypothesis.
* `TauCeti.Associative.iterate_commutator_pow_mul`: the factorial term and next vanishing
  iterate of a repeated right commutator.
* `TauCeti.Associative.pow_eq_zero_of_commutator_eq`: the same power kills the first argument
  and the commutator when the second argument commutes with the commutator.
* `TauCeti.Associative.pow_eq_zero_of_commutator_eq_smul`: the same bound for an element
  whose multiple by a regular scalar equals the commutator.
* `TauCeti.Associative.isNilpotent_of_commutator_eq`: a commutator commuting with its second
  argument is nilpotent if the first argument is nilpotent and the ring has no additive torsion.
* `TauCeti.Associative.isNilpotent_of_commutator_eq_smul`: the same conclusion for an element
  whose multiple by a regular scalar equals the commutator.
* `TauCeti.Associative.pow_eq_zero_of_commutator_eq_of_commutator_eq`: a nilpotency bound
  when the second commutator is central and nilpotent.
* `Commute.of_commutator_eq_smul`: commutation after cancelling a regular scalar.
* `Commute.of_commutator_eq_smul_of_commute_lie`: the corresponding Jacobi criterion.
* `Commute.of_commutator_eq_of_commutator_eq_smul_left`: commutation with the second
  correction term, deduced from commutation with the first.
* `Commute.of_commutator_eq_of_commutator_eq_smul`: commutation of the two successive
  correction terms when the second coefficient acts injectively.
* `TauCeti.lie_lie_mul_self`: the double commutator of a square.
* `TauCeti.mul_comm_of_forall_commutator_commute`: a ring without zero divisors whose additive
  commutators commute with every element is commutative.
* `TauCeti.commutator_eq_mul_commutator_mul_of_mul_eq_one`: for a two-sided inverse `S` of `T`,
  the commutator `S * p - p * S` is `S * (p * T - T * p) * S`.
* `Units.val_inv_eq_one_sub`: a unit `1 + A` with `A * A = 0` has inverse `1 - A`.
* `Units.val_commutatorElement_sub_one_eq_mul_sub_mul`: the commutator minus one factors through the
  difference of products of the two increments.
* `Units.val_commutatorElement_eq_one_add_lie_add`: the group commutator of two such units is
  `1 + ⁅A, B⁆ + B * A * B` when `A * B * A` vanishes.
* `Units.val_commutatorElement_eq_one_add_lie`: the group commutator of two such units is
  `1 + ⁅A, B⁆` once the products `A * B * A` and `B * A * B` vanish.
-/

public section

/-- A commutator relation written additively identifies the Lie bracket of the two factors. -/
theorem TauCeti.lie_eq_iff_mul_eq_mul_add {A : Type*} [NonUnitalNonAssocRing A] {p q r : A} :
    ⁅p, q⁆ = r ↔ p * q = q * p + r := by
  rw [Ring.lie_def, sub_eq_iff_eq_add']

/-- The Jacobi identity for associative commutators, without requiring a unit. -/
theorem TauCeti.lie_lie_eq_sub {A : Type*} [NonUnitalRing A] (p q t : A) :
    ⁅⁅p, q⁆, t⁆ = ⁅p, ⁅q, t⁆⁆ - ⁅q, ⁅p, t⁆⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

namespace Commute

/-- An element commuting with both factors of a commutator commutes with the commutator. -/
theorem of_commutator_eq {A : Type*} [NonUnitalSemiring A] [IsCancelAdd A]
    {p q r t : A} (hp : Commute p t) (hq : Commute q t)
    (hpq : p * q = q * p + r) : Commute r t := by
  have h := (hp.mul_left hq).eq
  rw [hpq, add_mul, mul_add, (hq.mul_left hp).eq] at h
  exact add_left_cancel h

/-- An element commuting with both factors of a commutator commutes with any element
whose multiple by a regular scalar equals that commutator. -/
theorem of_commutator_eq_smul {R A : Type*} [NonUnitalSemiring A] [IsCancelAdd A]
    [SMul R A] [IsScalarTower R A A] [SMulCommClass R A A] {p q r t : A} {c : R}
    (hp : Commute p t) (hq : Commute q t) (hpq : p * q = q * p + c • r)
    (hc : IsSMulRegular A c) : Commute r t :=
  (hp.of_commutator_eq hq hpq).of_smul_left hc

section Jacobi

variable {R A : Type*} [NonUnitalRing A] [SMul R A] [IsScalarTower R A A]
  [SMulCommClass R A A] {c : R}

/-- If the two other terms in Jacobi vanish, an element commutes with a commutator,
even after cancelling a regular scalar. -/
theorem of_commutator_eq_smul_of_commute_lie {p q r t : A}
    (hp : Commute p ⁅q, t⁆) (hq : Commute q ⁅p, t⁆)
    (hpq : p * q = q * p + c • r) (hc : IsSMulRegular A c) : Commute r t := by
  have h : Commute (c • r) t := by
    rw [commute_iff_lie_eq, ← TauCeti.lie_eq_iff_mul_eq_mul_add.mpr hpq, TauCeti.lie_lie_eq_sub]
    simp only [commute_iff_lie_eq.mp hp, commute_iff_lie_eq.mp hq, sub_zero]
  exact h.of_smul_left hc

/-- If `z` is the commutator of `x` and `y`, `y` commutes with `z`, and the commutator
of `x` and `z` is a regular scalar multiple of `w`, then `y` commutes with `w`. -/
theorem of_commutator_eq_of_commutator_eq_smul_left {x y z w : A}
    (hyz : Commute y z) (hxy : x * y = y * x + z) (hxz : x * z = z * x + c • w)
    (hc : IsSMulRegular A c) : Commute y w := by
  refine Commute.symm (.of_commutator_eq_smul_of_commute_lie ?_ ?_ hxz hc)
  · rw [commute_iff_lie_eq.mp hyz.symm]
    exact Commute.zero_right _
  · rw [TauCeti.lie_eq_iff_mul_eq_mul_add.mpr hxy]

/-- If `x * y = y * x + z` and `x * z = z * x + c • w`, where `c` acts injectively,
`x` commutes with `w`, and `y` commutes with `z`, then `z` commutes with `w`. -/
theorem of_commutator_eq_of_commutator_eq_smul {x y z w : A}
    (hxw : Commute x w) (hxy : x * y = y * x + z) (hxz : x * z = z * x + c • w)
    (hyz : Commute y z) (hc : IsSMulRegular A c) : Commute z w :=
  hxw.of_commutator_eq (hyz.of_commutator_eq_of_commutator_eq_smul_left hxy hxz hc) hxy

end Jacobi

end Commute

namespace TauCeti

/-- If `x * y = y * x + z`, then `x` moves past `y` inside a product associated to the right, at the
cost of the correction term `z * w`. -/
theorem mul_mul_eq_mul_mul_add_mul {A : Type*} [NonUnitalSemiring A] {x y z : A}
    (hxy : x * y = y * x + z) (w : A) : x * (y * w) = y * (x * w) + z * w := by
  rw [← mul_assoc, hxy, add_mul, mul_assoc]

/-- Translating by an integer preserves the eigenvalue of a commutator relation. -/
theorem add_intCast_mul_eq_mul_add_intCast {A : Type*} [NonAssocRing A]
    {x y : A} {c : ℤ} (hxy : x * y - y * x = c • y) (z : ℤ) :
    (x + (z : A)) * y = y * (x + (z : A) + (c : A)) := by
  have h : SemiconjBy y (x + (c : A)) x := by
    simpa only [SemiconjBy, mul_add, zsmul_eq_mul'] using
      ((sub_eq_iff_eq_add').mp hxy).symm
  simpa only [add_right_comm] using (h.add_right (Int.cast_commute z y).symm).eq.symm

namespace Associative

section PowerCommutator

variable {A : Type*} [Semiring A]

/-- **Moving an element across a power releases that many copies of the correction term.** If
`x * y = y * x + z` and `z` commutes with `y`, then `x * y ^ n` is `y ^ n * x` plus `n` copies of
`y ^ (n - 1) * z`. -/
theorem mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq {x y z : A} (hxy : x * y = y * x + z)
    (hyz : Commute y z) (n : ℕ) :
    x * y ^ n = y ^ n * x + n • (y ^ (n - 1) * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
      cases n with
      | zero => simpa using hxy
      | succ n =>
          simp only [Nat.add_sub_cancel] at ih ⊢
          rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc (y ^ (n + 1)) x y,
            hxy, mul_add]
          -- Expose the final successor separately: rewriting `add_nsmul` on `n + 2` directly
          -- would split the coefficient as `n` and `2`, rather than the required `n + 1` and `1`.
          rw [show n + 2 = (n + 1) + 1 by omega, add_nsmul, one_nsmul]
          noncomm_ring [hyz.eq, pow_succ]
          simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, mul_one]
          noncomm_ring


/-- Moving an element across a power accumulates the additive shift, provided that shift
commutes with the element being powered. -/
theorem mul_pow_eq_pow_mul_add_nsmul {a x c : A} (h : a * x = x * (a + c))
    (hc : Commute c x) (n : ℕ) :
    a * x ^ n = x ^ n * (a + n • c) := by
  cases n with
  | zero => simp
  | succ n =>
      have hax : a * x = x * a + x * c := by simpa only [mul_add] using h
      rw [mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hax
        ((Commute.refl x).mul_right hc.symm), Nat.add_sub_cancel, mul_add,
        mul_smul_comm, ← mul_assoc, ← pow_succ]


/-- **Moving `y` past a power of `x` releases that many copies of the correction term.** If
`x * y = y * x + z` and `z` commutes with `x`, then `x ^ n * y` is `y * x ^ n` plus `n` copies of
`x ^ (n - 1) * z`. -/
theorem pow_mul_eq_mul_pow_add_nsmul_of_commutator_eq {x y z : A}
    (hxy : x * y = y * x + z)
    (hxz : Commute x z) (n : ℕ) :
    x ^ n * y = y * x ^ n + n • (x ^ (n - 1) * z) := by
  -- the same identity read in the opposite semiring, where `x` and `y` exchange roles; going
  -- through `MulOpposite` rather than negating `z` is what keeps this off `Ring`
  have hop : MulOpposite.op y * MulOpposite.op x
      = MulOpposite.op x * MulOpposite.op y + MulOpposite.op z := by
    simpa [MulOpposite.op_mul] using congrArg MulOpposite.op hxy
  have hcop : Commute (MulOpposite.op x) (MulOpposite.op z) := by
    simpa [Commute, SemiconjBy, ← MulOpposite.op_mul] using congrArg MulOpposite.op hxz.eq.symm
  have h := congrArg MulOpposite.unop
    (mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hop hcop n)
  simp only [MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_add,
    MulOpposite.unop_op, MulOpposite.unop_smul] at h
  rwa [← (hxz.pow_left (n - 1)).eq] at h

/-- Moving an element past a power standing to its left accumulates the additive shift,
provided that shift commutes with the element being powered. -/
theorem pow_mul_eq_add_nsmul_mul_pow {a x c : A} (h : x * a = (a + c) * x)
    (hc : Commute c x) (n : ℕ) :
    x ^ n * a = (a + n • c) * x ^ n := by
  cases n with
  | zero => simp
  | succ n =>
      have hxa : x * a = a * x + c * x := by simpa only [add_mul] using h
      rw [pow_mul_eq_mul_pow_add_nsmul_of_commutator_eq hxa
        (hc.symm.mul_right (Commute.refl x)), Nat.add_sub_cancel, add_mul,
        smul_mul_assoc, ← mul_assoc, (hc.symm.pow_left n).eq, mul_assoc, ← pow_succ]

/-- **The commutator with a power** in a noncommutative ring:
`x y^(n+1) - y^(n+1) x = ∑_{a + b = n} y^a (x y - y x) y^b`. -/
theorem mul_pow_succ_sub_pow_succ_mul {A : Type*} [Ring A] (x y : A) (n : ℕ) :
    x * y ^ (n + 1) - y ^ (n + 1) * x =
      ∑ p ∈ Finset.antidiagonal n, y ^ p.1 * (x * y - y * x) * y ^ p.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ p ∈ Finset.antidiagonal (n + 1), y ^ p.1 * (x * y - y * x) * y ^ p.2 =
        (x * y - y * x) * y ^ (n + 1) +
          y * ∑ p ∈ Finset.antidiagonal n, y ^ p.1 * (x * y - y * x) * y ^ p.2 := by
      simp [Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum, pow_succ' y, mul_assoc]
    rw [h, ← ih, pow_succ' y (n + 1)]
    noncomm_ring

end PowerCommutator

section IntegerShift

variable {A : Type*} [Ring A] {x y : A} {c : ℤ}

/-- Moving an element past a power of an integer-eigenvector for its commutator shifts
that element by the eigenvalue times the exponent. -/
theorem mul_pow_eq_pow_mul_add_intCast (hxy : x * y - y * x = c • y) (n : ℕ) :
    x * y ^ n = y ^ n * (x + (c : A) * (n : A)) := by
  have h : x * y = y * (x + (c : A)) := by
    simpa only [Int.cast_zero, add_zero] using add_intCast_mul_eq_mul_add_intCast hxy 0
  simpa only [nsmul_eq_mul'] using
    mul_pow_eq_pow_mul_add_nsmul h (Int.cast_commute c y) n

/-- If `y` has integer eigenvalue `c` for commutation with `x`, then moving `x` past `yⁿ`
adds `n * c` copies of `yⁿ`. -/
theorem mul_pow_eq_pow_mul_add_zsmul (hxy : x * y - y * x = c • y) (n : ℕ) :
    x * y ^ n = y ^ n * x + ((n : ℤ) * c) • y ^ n := by
  rw [mul_pow_eq_pow_mul_add_intCast hxy, zsmul_eq_mul', mul_add, Int.cast_mul,
    Int.cast_natCast, (Nat.cast_commute n (c : A)).eq]

end IntegerShift

section IteratedCommutator

variable {A : Type*} [Ring A] {x y z s b : A}

/-- Let `D(a) = [a,y]` with `D(x) = z` and `D(z) = s`, where `s` commutes with `x` and `y`.
If `b` commutes with `y` and is annihilated by `s`, the `n`-th iterate of `D` on `x ^ n * b`
is `n! • (z ^ n * b)` and the next iterate vanishes. -/
theorem iterate_commutator_pow_mul
    (hxy : x * y = y * x + z) (hzy : z * y = y * z + s)
    (hxs : Commute x s) (hys : Commute y s) (hyb : Commute y b)
    (hs : s * b = 0) (n : ℕ) :
    (AddMonoidHom.mulRight y - AddMonoidHom.mulLeft y)^[n] (x ^ n * b) =
        n.factorial • (z ^ n * b) ∧
      (AddMonoidHom.mulRight y - AddMonoidHom.mulLeft y)^[n + 1] (x ^ n * b) = 0 := by
  set D := AddMonoidHom.mulRight y - AddMonoidHom.mulLeft y
  have prod (a c : A) : D (a * c) = a * D c + D a * c := by
    simp only [D, sub_apply, AddMonoidHom.mulRight_apply,
      AddMonoidHom.coe_mulLeft, mul_sub, sub_mul, mul_assoc]
    abel
  have dx : D x = z := sub_eq_iff_eq_add'.mpr hxy
  have dz : D z = s := sub_eq_iff_eq_add'.mpr hzy
  have db : D b = 0 := sub_eq_zero.mpr hyb.symm.eq
  have ds : D s = 0 := sub_eq_zero.mpr hys.symm.eq
  have kill {a : A} (ha : s * a = 0) (m : ℕ) : s * D^[m] a = 0 := by
    induction m with
    | zero => exact ha
    | succ m ih =>
      simpa only [Function.iterate_succ_apply', prod, ds, zero_mul, add_zero, map_zero]
        using congrArg D ih
  -- Once s kills a, only the first derivative of the left factor contributes.
  have step {a : A} (ha : s * a = 0) (m : ℕ) :
      D^[m + 1] (x * a) = x * D^[m + 1] a + (m + 1) • (z * D^[m] a) := by
    induction m with
    | zero => simp [prod, dx]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' D (m + 1)]
      simp only [map_add, map_nsmul, prod, dx, dz, kill ha, add_zero]
      rw [← Function.iterate_succ_apply' D m, succ_nsmul _ (m + 1)]
      abel
  induction n with
  | zero => simp [db]
  | succ n ih =>
    have h : s * (x ^ n * b) = 0 := by rw [(hxs.symm.pow_right _).left_comm, hs, mul_zero]
    rw [pow_succ', mul_assoc, step h n, step h (n + 1), Function.iterate_succ_apply' D (n + 1)]
    simp only [ih.1, ih.2, map_zero, mul_zero, zero_add, smul_zero, Nat.factorial_succ,
      mul_smul, mul_smul_comm, pow_succ', mul_assoc, and_self]

/-- Suppose `[x,y] = z` and `[z,y] = s`, with `s` commuting with `x` and `y`.
If `b` commutes with `y` and is annihilated by `s`, then `x ^ k * b = 0` implies `z ^ k * b = 0`
whenever multiplication by `k!` is injective. -/
theorem pow_mul_eq_zero_of_commutator_eq_of_commutator_eq
    (hxy : x * y = y * x + z) (hzy : z * y = y * z + s)
    (hxs : Commute x s) (hys : Commute y s) (hyb : Commute y b)
    (hs : s * b = 0) {k : ℕ} (hk : x ^ k * b = 0)
    (hreg : IsSMulRegular A k.factorial) :
    z ^ k * b = 0 := by
  have h := (iterate_commutator_pow_mul hxy hzy hxs hys hyb hs k).1
  apply hreg
  simpa only [hk, iterate_map_zero, smul_zero] using h.symm

/-- If `[x,y] = z` commutes with `y`, then any power killing `x` also kills `z`
provided its factorial acts injectively. No commutation of `x` with `z` is required. -/
theorem pow_eq_zero_of_commutator_eq (hxy : x * y = y * x + z)
    (hyz : Commute y z) {k : ℕ} (hk : x ^ k = 0) (hreg : IsSMulRegular A k.factorial) :
    z ^ k = 0 := by
  have hzy : z * y = y * z + 0 := by rw [add_zero, hyz.eq]
  simpa only [mul_one] using pow_mul_eq_zero_of_commutator_eq_of_commutator_eq
    hxy hzy (Commute.zero_right _) (Commute.zero_right _) (Commute.one_right _)
    (zero_mul _) (by rw [hk, zero_mul]) hreg

/-- If `[x,y] = c • z` and `y` commutes with `z`, then a power killing `x` also kills `z`
provided the scalar and the factorial of the exponent act injectively. -/
theorem pow_eq_zero_of_commutator_eq_smul {R : Type*} [SMul R A] [IsScalarTower R A A]
    [SMulCommClass R A A] {c : R} (hxy : x * y = y * x + c • z)
    (hyz : Commute y z) {k : ℕ} (hk : x ^ k = 0) (hc : IsSMulRegular A c)
    (hreg : IsSMulRegular A k.factorial) : z ^ k = 0 := by
  -- Realize the scalar as a central element so powers need only be taken in A.
  have hr : IsSMulRegular A (c • (1 : A)) := hc.smul (.one A)
  have h := pow_eq_zero_of_commutator_eq hxy (hyz.smul_right c) hk hreg
  rw [← smul_one_mul c z, ((Commute.one_left z).smul_left c).mul_pow] at h
  exact (hr.pow k).isLeftRegular (h.trans (mul_zero _).symm)

/-- In a ring without additive torsion, if `[x,y] = c • z` and `y` commutes with `z`, then
nilpotence of `x` implies nilpotence of `z` whenever `c` acts injectively. -/
theorem isNilpotent_of_commutator_eq_smul [HasUniqueDiv A] {R : Type*} [SMul R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {c : R} (hxy : x * y = y * x + c • z)
    (hyz : Commute y z) (hx : IsNilpotent x) (hc : IsSMulRegular A c) : IsNilpotent z := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, pow_eq_zero_of_commutator_eq_smul hxy hyz hn hc
    (.nat_of_hasUniqueDiv n.factorial_ne_zero)⟩

/-- In a ring without additive torsion, the commutator of a nilpotent element `x` with
`y` is nilpotent if it commutes with `y`. -/
theorem isNilpotent_of_commutator_eq [HasUniqueDiv A] (hxy : x * y = y * x + z)
    (hyz : Commute y z) (hx : IsNilpotent x) : IsNilpotent z :=
  isNilpotent_of_commutator_eq_smul (c := (1 : ℕ)) (by rw [one_smul, hxy]) hyz hx (.one A)

/-- If `[x,y] = z` and `[z,y] = s` with `s` commuting with `x` and `y`, nilpotency bounds
`k` for `x` and `i` for `s` give the bound `i * (k + 1)` for `z` if `k!` acts injectively. -/
theorem pow_eq_zero_of_commutator_eq_of_commutator_eq
    (hxy : x * y = y * x + z) (hzy : z * y = y * z + s)
    (hxs : Commute x s) (hys : Commute y s)
    {k i : ℕ} (hk : x ^ k = 0) (hi : s ^ i = 0)
    (hreg : IsSMulRegular A k.factorial) : z ^ (i * (k + 1)) = 0 := by
  have hzs := hxs.of_commutator_eq hys hxy
  have aux (j : ℕ) {b : A} (hyb : Commute y b) (hs : s ^ j * b = 0) :
      z ^ (j * (k + 1)) * b = 0 := by
    induction j generalizing b with
    | zero =>
      have hb : b = 0 := by simpa using hs
      simp [hb]
    | succ j ih =>
      -- The induction hypothesis makes z ^ (n + 1) * b commute with y and kills
      -- its product with s. The preceding lemma then removes k more copies of z.
      let n := j * (k + 1)
      have hsb : z ^ n * (s * b) = 0 :=
        ih (hys.mul_right hyb) (by rw [← mul_assoc, ← pow_succ, hs])
      have hy : Commute y (z ^ (n + 1) * b) := by
        have hcorr : (n + 1) • (z ^ n * s) * b = 0 := by
          rw [smul_mul_assoc, mul_assoc, hsb, smul_zero]
        apply Commute.symm
        calc
          z ^ (n + 1) * b * y = z ^ (n + 1) * y * b := hyb.symm.right_comm _
          _ = y * z ^ (n + 1) * b := by
            rw [pow_mul_eq_mul_pow_add_nsmul_of_commutator_eq hzy hzs, Nat.add_sub_cancel,
              add_mul, hcorr, add_zero]
          _ = y * (z ^ (n + 1) * b) := mul_assoc _ _ _
      have h : s * (z ^ (n + 1) * b) = 0 := by
        rw [(hzs.symm.pow_right _).left_comm, pow_succ', mul_assoc, hsb, mul_zero]
      have hexp : j.succ * (k + 1) = k + (n + 1) := by
        rw [Nat.succ_mul]
        omega
      rw [hexp, pow_add, mul_assoc]
      exact pow_mul_eq_zero_of_commutator_eq_of_commutator_eq hxy hzy hxs hys hy h
        (by rw [hk, zero_mul]) hreg
  simpa using aux i (Commute.one_right _) (by rw [hi, zero_mul])

end IteratedCommutator

end Associative

/-- **The double commutator of a square**: in any non-unital ring,
`⁅⁅a * a, b⁆, c⁆ = a * ⁅⁅a, b⁆, c⁆ + ⁅a, c⁆ * ⁅a, b⁆ + ⁅a, b⁆ * ⁅a, c⁆ + ⁅⁅a, b⁆, c⁆ * a`. In
particular, if `⁅⁅a, b⁆, c⁆ = 0`, then `⁅⁅a * a, b⁆, c⁆` is the anticommutator of `⁅a, b⁆` and
`⁅a, c⁆`. -/
theorem lie_lie_mul_self {A : Type*} [NonUnitalRing A] (a b c : A) :
    ⁅⁅a * a, b⁆, c⁆ = a * ⁅⁅a, b⁆, c⁆ + ⁅a, c⁆ * ⁅a, b⁆ + ⁅a, b⁆ * ⁅a, c⁆ + ⁅⁅a, b⁆, c⁆ * a := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- A non-unital ring without zero divisors in which every additive commutator `x * y - y * x`
commutes with every element is commutative. -/
theorem mul_comm_of_forall_commutator_commute {D : Type*} [NonUnitalRing D] [NoZeroDivisors D]
    (h : ∀ x y z : D, (x * y - y * x) * z = z * (x * y - y * x)) : ∀ x y : D, x * y = y * x := by
  intro a b
  -- The commutator of `a` and `a * b` is `a * (a * b - b * a)`, so it commutes with `b`.
  have e : a * (a * b) - a * b * a = a * (a * b - b * a) := by noncomm_ring
  have hb : a * (a * b - b * a) * b = b * (a * (a * b - b * a)) := by
    rw [← e]
    exact h a (a * b) b
  -- Since `a * b - b * a` also commutes with `b`, its square is zero.
  have hsq : (a * b - b * a) * (a * b - b * a) = 0 := by
    calc (a * b - b * a) * (a * b - b * a)
        = a * (b * (a * b - b * a)) - b * (a * (a * b - b * a)) := by
          rw [sub_mul, mul_assoc, mul_assoc]
      _ = a * (a * b - b * a) * b - b * (a * (a * b - b * a)) := by
          rw [← h a b b, mul_assoc]
      _ = 0 := by rw [hb, sub_self]
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)

/-- **The commutator with an inverse.** If `S` is a two-sided inverse of `T` in a ring, then the
commutator `S * p - p * S` of `S` with any `p` is `S * (p * T - T * p) * S`. -/
theorem commutator_eq_mul_commutator_mul_of_mul_eq_one {R : Type*} [Ring R] {p S T : R}
    (hST : S * T = 1) (hTS : T * S = 1) : S * p - p * S = S * (p * T - T * p) * S :=
  calc S * p - p * S = S * p * (T * S) - S * T * p * S := by rw [hST, hTS, one_mul, mul_one]
    _ = S * (p * T - T * p) * S := by noncomm_ring

open scoped commutatorElement in
/-- Subtracting one from a commutator of units gives the difference of the two ordered products
of their increments, multiplied on the right by the two inverses. -/
theorem _root_.Units.val_commutatorElement_sub_one_eq_mul_sub_mul {R : Type*} [Ring R] (g h : Rˣ) :
    (↑⁅g, h⁆ : R) - 1 =
      (((g : R) - 1) * ((h : R) - 1) - ((h : R) - 1) * ((g : R) - 1)) *
        (↑g⁻¹ : R) * (↑h⁻¹ : R) := by
  have hc : ((g : R) - 1) * ((h : R) - 1) - ((h : R) - 1) * ((g : R) - 1) =
      (g : R) * (h : R) - (h : R) * (g : R) := by
    simp only [sub_one_mul, mul_sub_one]
    abel
  rw [hc]
  simp only [commutatorElement_def, Units.val_mul, sub_mul]
  rw [mul_assoc (h : R) (g : R), Units.mul_inv, mul_one, Units.mul_inv]

section SquareZeroUnits

open scoped commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {S : Type*} [Ring S]

/-- A unit of the form `1 + A` with `A * A = 0` has inverse `1 - A`. -/
theorem _root_.Units.val_inv_eq_one_sub (u : Sˣ) (A : S) (hu : (u : S) = 1 + A)
    (hA : A * A = 0) : (↑u⁻¹ : S) = 1 - A := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [hu]
  calc
    (1 + A) * (1 - A) = 1 - A * A := by noncomm_ring
    _ = 1 := by rw [hA, sub_zero]

/-- The commutator of square-zero unipotents with `A * B * A = 0` retains the cubic correction
`B * A * B`. This is the term needed for a double root string, without division by two. -/
theorem _root_.Units.val_commutatorElement_eq_one_add_lie_add (u v : Sˣ) (A B : S)
    (hu : (u : S) = 1 + A) (hv : (v : S) = 1 + B)
    (hA : A * A = 0) (hB : B * B = 0) (hABA : A * B * A = 0) :
    (↑⁅u, v⁆ : S) = 1 + ⁅A, B⁆ + B * A * B := by
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul,
    Units.val_inv_eq_one_sub u A hu hA, Units.val_inv_eq_one_sub v B hv hB, hu, hv, Ring.lie_def]
  calc
    (1 + A) * (1 + B) * (1 - A) * (1 - B) =
        1 + A * B - B * A - A * A - B * B - A * (B * B) + (A * A) * B -
          A * B * A + B * A * B + (A * B * A) * B := by noncomm_ring
    _ = 1 + (A * B - B * A) + B * A * B := by
      rw [hA, hB, hABA]
      simp [sub_eq_add_neg, add_assoc]

/-- **The group commutator of two square-zero unipotent units is `1` plus the Lie bracket of
their nilpotent parts**: if `u = 1 + A` and `v = 1 + B` with `A * A = 0`, `B * B = 0`,
`A * B * A = 0` and `B * A * B = 0`, then `⁅u, v⁆ = 1 + ⁅A, B⁆`, in every ring. -/
theorem _root_.Units.val_commutatorElement_eq_one_add_lie (u v : Sˣ) (A B : S)
    (hu : (u : S) = 1 + A) (hv : (v : S) = 1 + B)
    (hA : A * A = 0) (hB : B * B = 0) (hABA : A * B * A = 0)
    (hBAB : B * A * B = 0) : (↑⁅u, v⁆ : S) = 1 + ⁅A, B⁆ := by
  rw [Units.val_commutatorElement_eq_one_add_lie_add u v A B hu hv hA hB hABA,
    hBAB, add_zero]

end SquareZeroUnits

end TauCeti
