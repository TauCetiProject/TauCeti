/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Ring.Semiconj

/-!
# Commutators in semirings and rings

This file records identities for translating a commutator eigenvector relation, moving elements
past powers when the two elements almost commute, and commuting successive correction terms.
Integer translation needs only a nonassociative ring; the other results use associativity.

Over a semiring the hypothesis is written as a relation, `x * y = y * x + z`, since there is no
subtraction to form a commutator with: the power identities need only that `z` commutes with the
element being powered, and the nilpotency results additionally need a `ℚ`-algebra structure, to
divide by the multiplicity a power releases. Over a ring the same `z` is the commutator
`x * y - y * x`, which is the form the integer-eigenvector results take.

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
* `TauCeti.Associative.pow_mul_eq_sum_antidiagonal`: the general binomial expansion of
  `x ^ n * y` in iterated commutators `(fun z ↦ ⁅x, z⁆)^[i] y` and powers `x ^ j`.
* `TauCeti.Associative.isNilpotent_of_commutator_eq`: a commutator commuting with both of its
  arguments is nilpotent as soon as one of them is.
* `TauCeti.Associative.isNilpotent_of_commutator_eq_nsmul`: the same conclusion when the
  commutator is a nonzero natural multiple of the element.
* `Commute.of_commutator_eq_of_commutator_eq_smul_left`: commutation with the second
  correction term, deduced from commutation with the first.
* `Commute.of_commutator_eq_of_commutator_eq_smul`: commutation of the two successive
  correction terms when the second coefficient is a unit.
* `TauCeti.lie_lie_mul_self`: the double commutator of a square.
* `Units.val_inv_eq_one_sub`: a unit `1 + A` with `A * A = 0` has inverse `1 - A`.
* `Units.val_commutatorElement_eq_one_add_lie_add`: the group commutator of two such units is
  `1 + ⁅A, B⁆ + B * A * B` when `A * B * A` vanishes.
* `Units.val_commutatorElement_eq_one_add_lie`: the group commutator of two such units is
  `1 + ⁅A, B⁆` once the products `A * B * A` and `B * A * B` vanish.
-/

public section

namespace Commute

/-- If `z` is the commutator of `x` and `y`, `y` commutes with `z`, and the commutator
of `x` and `z` is a unit scalar multiple of `w`, then `y` commutes with `w`. -/
theorem of_commutator_eq_of_commutator_eq_smul_left
    {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {x y z w : A} {c : R}
    (hyz : Commute y z) (hxy : x * y = y * x + z) (hxz : x * z = z * x + c • w)
    (hc : IsUnit c) : Commute y w := by
  let : Ring A := Algebra.semiringToRing R
  let : LieRing A := LieRing.ofAssociativeRing
  have hxy' : ⁅x, y⁆ = z := by
    simpa only [Ring.lie_def, add_sub_cancel_left] using congrArg (fun a => a - y * x) hxy
  have hxz' : ⁅x, z⁆ = c • w := by
    simpa only [Ring.lie_def, add_sub_cancel_left] using congrArg (fun a => a - z * x) hxz
  have h : c • ⁅y, w⁆ = 0 := by
    simpa [hxy', hxz', commute_iff_lie_eq.mp hyz] using (lie_lie x y z).symm
  exact commute_iff_lie_eq.mpr (hc.smul_eq_zero.mp h)

/-- If `x * y = y * x + z` and `x * z = z * x + c • w`, where `c` is a unit scalar,
`x` commutes with `w`, and `y` commutes with `z`, then `z` commutes with `w`. -/
theorem of_commutator_eq_of_commutator_eq_smul
    {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {x y z w : A} {c : R}
    (hxw : Commute x w) (hxy : x * y = y * x + z) (hxz : x * z = z * x + c • w)
    (hyz : Commute y z) (hc : IsUnit c) : Commute z w := by
  -- The scalar ring supplies subtraction even when `A` is presented as a semiring.
  let : Ring A := Algebra.semiringToRing R
  let : LieRing A := LieRing.ofAssociativeRing
  have hxy' : ⁅x, y⁆ = z := by
    simpa only [Ring.lie_def, add_sub_cancel_left] using congrArg (fun a => a - y * x) hxy
  have hyw := hyz.of_commutator_eq_of_commutator_eq_smul_left hxy hxz hc
  rw [commute_iff_lie_eq, ← hxy', lie_lie]
  simp [commute_iff_lie_eq.mp hyw, commute_iff_lie_eq.mp hxw]

end Commute

namespace TauCeti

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

variable {A : Type*} [Ring A]

/-- **Power–commutator expansion in an associative ring.** Moving `x ^ n` past `y` expands as a
binomial sum over `i + j = n` of `n.choose i • ((fun z ↦ ⁅x, z⁆)^[i] y * x ^ j)`. -/
theorem pow_mul_eq_sum_antidiagonal (x y : A) (n : ℕ) :
    x ^ n * y =
      ∑ ij ∈ Finset.antidiagonal n,
        n.choose ij.fst • ((fun z ↦ ⁅x, z⁆)^[ij.fst] y * x ^ ij.snd) := by
  let : LieRing A := LieRing.ofAssociativeRing
  have hbr (u v : A) :
      @Bracket.bracket A A LieRingModule.ofAssociativeModule.toBracket u v = u * v := by
    rw [@lie_eq_smul A _ A _ _ u v, smul_eq_mul]
  have htoEnd_eq :
      @LieModule.toEnd ℤ A A _ _ _ _ _ LieRingModule.ofAssociativeModule
        LieModule.ofAssociativeModule x = Algebra.lmul ℤ A x := by
    ext z
    rw [@LieModule.toEnd_apply_apply ℤ A A _ _ _ _ _ LieRingModule.ofAssociativeModule
      LieModule.ofAssociativeModule x z, hbr, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
  have htoEnd (k : ℕ) (z : A) :
      ((@LieModule.toEnd ℤ A A _ _ _ _ _ LieRingModule.ofAssociativeModule
        LieModule.ofAssociativeModule x) ^ k) z = x ^ k * z := by
    rw [htoEnd_eq, ← map_pow, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
  have had_eq : ⇑(LieAlgebra.ad ℤ A x) = fun w ↦ ⁅x, w⁆ :=
    funext (LieAlgebra.ad_apply ℤ A x)
  have had (k : ℕ) (z : A) :
      ((LieAlgebra.ad ℤ A x) ^ k) z = (fun w ↦ ⁅x, w⁆)^[k] z := by
    rw [pow_apply_eq_iterate, had_eq]
  simpa only [htoEnd, had, hbr, mul_one] using
    @LieModule.toEnd_pow_lie ℤ A A _ _ _ _ _ LieRingModule.ofAssociativeModule
      LieModule.ofAssociativeModule x y 1 n

end IteratedCommutator

section CentralCommutator

variable {A : Type*} [Semiring A] [Algebra ℚ A] {x y z : A}

/-- **Extracting one copy of a central commutator trades a power of `x` for a power of `z`.** If
`x ^ (m + 1)` annihilates `z ^ k` on the left, then `x ^ m` annihilates `z ^ (k + 1)`. -/
private theorem pow_mul_pow_succ_eq_zero_of_pow_succ_mul_pow_eq_zero (hxy : x * y = y * x + z)
    (hxz : Commute x z) (hyz : Commute y z) {m k : ℕ} (h : x ^ (m + 1) * z ^ k = 0) :
    x ^ m * z ^ (k + 1) = 0 := by
  -- Pushing `y` to the right kills the product outright.
  have hA : x ^ (m + 1) * y * z ^ k = 0 := by
    rw [mul_assoc, ← (hyz.symm.pow_left k).eq, ← mul_assoc, h, zero_mul]
  -- Pushing it to the left leaves the released copies of `z`.
  have hB : x ^ (m + 1) * y * z ^ k = (m + 1) • (x ^ m * z ^ (k + 1)) := by
    rw [pow_mul_eq_mul_pow_add_nsmul_of_commutator_eq hxy hxz (m + 1), Nat.add_sub_cancel, add_mul,
      mul_assoc, h, mul_zero, zero_add, smul_mul_assoc, mul_assoc, ← pow_succ']
  have hkey : ((m + 1 : ℕ) : ℚ) • (x ^ m * z ^ (k + 1)) = 0 := by
    rw [Nat.cast_smul_eq_nsmul ℚ, ← hB]
    exact hA
  have hc : (((m + 1 : ℕ) : ℚ))⁻¹ • (((m + 1 : ℕ) : ℚ) • (x ^ m * z ^ (k + 1))) = 0 := by
    rw [hkey, smul_zero]
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr m.succ_ne_zero)] at hc

/-- **Nilpotency of a central commutator.** If `x * y = y * x + z` with `z` commuting with both `x`
and `y`, then `z` is nilpotent as soon as `x` is, with the same nilpotency exponent. -/
theorem isNilpotent_of_commutator_eq (hxy : x * y = y * x + z) (hxz : Commute x z)
    (hyz : Commute y z) (hx : IsNilpotent x) : IsNilpotent z := by
  obtain ⟨n, hn⟩ := hx
  -- Peel the powers of `x` off one at a time, trading each for a power of `z`.
  have hpeel : ∀ k ≤ n, x ^ (n - k) * z ^ k = 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hn
    | succ k ih =>
      intro hk
      have heq : n - k = n - (k + 1) + 1 := by omega
      exact pow_mul_pow_succ_eq_zero_of_pow_succ_mul_pow_eq_zero hxy hxz hyz
        (by rw [← heq]; exact ih (by omega))
  exact ⟨n, by simpa using hpeel n le_rfl⟩

/-- If `x * y = y * x + n • z` for a nonzero natural number `n`, with `z` commuting with `x`
and `y`, then `z` is nilpotent whenever `x` is. -/
theorem isNilpotent_of_commutator_eq_nsmul {n : ℕ} (hn : n ≠ 0)
    (hxy : x * y = y * x + n • z) (hxz : Commute x z) (hyz : Commute y z)
    (hx : IsNilpotent x) : IsNilpotent z := by
  have hnQ : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnil := (isNilpotent_of_commutator_eq hxy (hxz.smul_right n)
    (hyz.smul_right n) hx).smul ((n : ℚ)⁻¹)
  simpa only [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hnQ] using hnil

end CentralCommutator

end Associative

/-- **The double commutator of a square**: in any non-unital ring,
`⁅⁅a * a, b⁆, c⁆ = a * ⁅⁅a, b⁆, c⁆ + ⁅a, c⁆ * ⁅a, b⁆ + ⁅a, b⁆ * ⁅a, c⁆ + ⁅⁅a, b⁆, c⁆ * a`. In
particular, if `⁅⁅a, b⁆, c⁆ = 0`, then `⁅⁅a * a, b⁆, c⁆` is the anticommutator of `⁅a, b⁆` and
`⁅a, c⁆`. -/
theorem lie_lie_mul_self {A : Type*} [NonUnitalRing A] (a b c : A) :
    ⁅⁅a * a, b⁆, c⁆ = a * ⁅⁅a, b⁆, c⁆ + ⁅a, c⁆ * ⁅a, b⁆ + ⁅a, b⁆ * ⁅a, c⁆ + ⁅⁅a, b⁆, c⁆ * a := by
  simp only [Ring.lie_def]
  noncomm_ring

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
