/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Ring.Associator

/-!
# Alternative rings, the associative nucleus, and the Moufang identities

An **alternative ring** is a not necessarily associative ring satisfying the left and right
alternative laws `x * x * y = x * (x * y)` and `y * x * x = y * (x * x)`. In any such ring,
the associator `associator x y z = x * y * z - x * (y * z)` is alternating: it vanishes whenever
two of its arguments coincide and changes sign when two arguments are swapped.

This file provides the basic definitions and identities for alternative rings and the associative
nucleus of a magma or non-associative ring.

## Main definitions

* `TauCeti.AlternativeLaws`: the left and right alternative laws `x * x * y = x * (x * y)` and
  `y * x * x = y * (x * x)`.
* `TauCeti.associativeNucleus`: the set of elements `n` that associate with every pair of
  elements in all three positions.
* `TauCeti.associativeNucleusSubring`: the associative nucleus as a bundled `Subring R`.

## Main results

* `TauCeti.AlternativeLaws.mulOpposite`: the opposite magma of an alternative magma is
  alternative.
* `TauCeti.AlternativeLaws.associator_swap_left`, `TauCeti.AlternativeLaws.associator_swap_right`,
  `TauCeti.AlternativeLaws.associator_self_outer`, `TauCeti.AlternativeLaws.flexible`,
  `TauCeti.AlternativeLaws.associator_rev`, `TauCeti.AlternativeLaws.associator_cyclic`:
  alternating properties of the associator and the flexible law in an alternative ring.
* `TauCeti.AlternativeLaws.associator_self_mul_middle`,
  `TauCeti.AlternativeLaws.associator_mul_self_middle_of_eq_zero`,
  `TauCeti.AlternativeLaws.mul_associator_add_associator_mul_middle_eq_zero`,
  `TauCeti.AlternativeLaws.mul_associator_add_mul_associator_add_associator_mul_middle_eq_zero`:
  linearization identities in an alternative ring.
* `TauCeti.AlternativeLaws.associator_mul_left_outer_of_mem_associativeNucleus`,
  `TauCeti.AlternativeLaws.associator_mul_right_outer_of_mem_associativeNucleus`,
  `TauCeti.AlternativeLaws.associator_mul_middle_self_of_mem_associativeNucleus`:
  vanishing of associators pairing repeated elements with a product by the associative nucleus.
* `TauCeti.AlternativeLaws.moufang_left`, `TauCeti.AlternativeLaws.moufang_right`,
  `TauCeti.AlternativeLaws.moufang_middle`:
  the left, right, and middle Moufang identities.

## References

* T. Banakh, *Linear Geometry and Algebra*, arXiv:2506.14060v16, §30.2.
* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Academic Press (1966), Chapter III.
-/

public section

namespace TauCeti

/-! ### Alternative laws and the associative nucleus -/

/-- A magma satisfies the **alternative laws** if `x * x * y = x * (x * y)` and
`y * x * x = y * (x * x)` for all `x, y`. -/
def AlternativeLaws (R : Type*) [Mul R] : Prop :=
  ∀ x y : R, x * x * y = x * (x * y) ∧ y * x * x = y * (x * x)

/-- Characterization of `AlternativeLaws`. -/
theorem alternativeLaws_iff {R : Type*} [Mul R] :
    AlternativeLaws R ↔ ∀ x y : R, x * x * y = x * (x * y) ∧ y * x * x = y * (x * x) :=
  (Iff.rfl)

/-- The opposite magma of an alternative magma satisfies the alternative laws. -/
theorem AlternativeLaws.mulOpposite {R : Type*} [Mul R] (hR : AlternativeLaws R) :
    AlternativeLaws Rᵐᵒᵖ := by
  intro x y
  refine ⟨?_, ?_⟩
  · apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul]
    exact (hR x.unop y.unop).2.symm
  · apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul]
    exact (hR x.unop y.unop).1.symm

/-- The **associative nucleus** of a magma `R` is the set of elements `n` that associate with
every pair of elements of `R` in all three positions. -/
def associativeNucleus (R : Type*) [Mul R] : Set R :=
  {n | ∀ x y : R,
    n * x * y = n * (x * y) ∧ x * n * y = x * (n * y) ∧ x * y * n = x * (y * n)}

section Nucleus

/-- In a magma, `n` belongs to the associative nucleus iff it associates with every pair of
elements in all three positions. -/
theorem mem_associativeNucleus {R : Type*} [Mul R] {n : R} :
    n ∈ associativeNucleus R ↔
      ∀ x y : R, n * x * y = n * (x * y) ∧ x * n * y = x * (n * y) ∧ x * y * n = x * (y * n) :=
  (Iff.rfl)

/-- In a non-unital non-associative ring, `n` belongs to the associative nucleus iff the
associator vanishes whenever `n` appears in any of the three positions. -/
theorem mem_associativeNucleus_iff_associator {R : Type*} [NonUnitalNonAssocRing R] {n : R} :
    n ∈ associativeNucleus R ↔
      ∀ x y : R, associator n x y = 0 ∧ associator x n y = 0 ∧ associator x y n = 0 := by
  simp only [associativeNucleus, Set.mem_ofPred_eq, associator_apply, sub_eq_zero]

/-- `0` lies in the associative nucleus. -/
theorem zero_mem_associativeNucleus {R : Type*} [MulZeroClass R] :
    (0 : R) ∈ associativeNucleus R := by
  intro x y
  simp

/-- `1` lies in the associative nucleus. -/
theorem one_mem_associativeNucleus {R : Type*} [MulOneClass R] :
    (1 : R) ∈ associativeNucleus R := by
  intro x y
  simp [one_mul, mul_one]

/-- Scalar multiples of `1` lie in the associative nucleus. -/
theorem smul_one_mem_associativeNucleus {R A : Type*} [SMul R A] [MulOneClass A]
    [IsScalarTower R A A] [SMulCommClass R A A] (r : R) :
    r • (1 : A) ∈ associativeNucleus A := by
  intro x y
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, and_self]

/-- The associative nucleus is closed under negation. -/
theorem neg_mem_associativeNucleus {R : Type*} [Mul R] [HasDistribNeg R] {n : R}
    (hn : n ∈ associativeNucleus R) : -n ∈ associativeNucleus R := by
  intro x y
  obtain ⟨h₁, h₂, h₃⟩ := hn x y
  exact ⟨by simp only [neg_mul, h₁], by simp only [neg_mul, mul_neg, h₂],
    by simp only [mul_neg, h₃]⟩

/-- The associative nucleus is closed under addition. -/
theorem add_mem_associativeNucleus {R : Type*} [Distrib R] {m n : R}
    (hm : m ∈ associativeNucleus R) (hn : n ∈ associativeNucleus R) :
    m + n ∈ associativeNucleus R := by
  intro x y
  obtain ⟨hm₁, hm₂, hm₃⟩ := hm x y
  obtain ⟨hn₁, hn₂, hn₃⟩ := hn x y
  exact ⟨by simp only [add_mul, hm₁, hn₁],
    by simp only [mul_add, add_mul, hm₂, hn₂],
    by simp only [mul_add, hm₃, hn₃]⟩

/-- The associative nucleus is closed under multiplication. -/
theorem mul_mem_associativeNucleus {R : Type*} [Mul R] {m n : R}
    (hm : m ∈ associativeNucleus R) (hn : n ∈ associativeNucleus R) :
    m * n ∈ associativeNucleus R := by
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · rw [(hm n x).1, (hm (n * x) y).1, (hn x y).1, ← (hm n (x * y)).1]
  · rw [← (hm x n).2.1, (hn (x * m) y).2.1, (hm x (n * y)).2.1, ← (hm n y).1]
  · rw [← (hm (x * y) n).2.1, (hm x y).2.2, (hn x (y * m)).2.2, (hm y n).2.1]

/-- The associative nucleus of a non-associative ring as a bundled `Subring`. -/
def associativeNucleusSubring (R : Type*) [NonAssocRing R] : Subring R where
  carrier := associativeNucleus R
  zero_mem' := zero_mem_associativeNucleus
  one_mem' := one_mem_associativeNucleus
  add_mem' := add_mem_associativeNucleus
  neg_mem' := neg_mem_associativeNucleus
  mul_mem' := mul_mem_associativeNucleus

/-- The underlying set of `associativeNucleusSubring R` is `associativeNucleus R`. -/
@[simp]
theorem coe_associativeNucleusSubring {R : Type*} [NonAssocRing R] :
    (associativeNucleusSubring R : Set R) = associativeNucleus R :=
  (rfl)

/-- Membership in `associativeNucleusSubring R` agrees with `associativeNucleus R`. -/
@[simp]
theorem mem_associativeNucleusSubring {R : Type*} [NonAssocRing R] {n : R} :
    n ∈ associativeNucleusSubring R ↔ n ∈ associativeNucleus R :=
  (Iff.rfl)

/-- Shifting an element of the associative nucleus across the middle multiplication of an
associator: `associator x (y * n) z = associator x y (n * z)`. -/
theorem associator_mul_middle_of_mem_associativeNucleus {R : Type*} [NonUnitalNonAssocRing R]
    {n : R} (hn : n ∈ associativeNucleus R) (x y z : R) :
    associator x (y * n) z = associator x y (n * z) := by
  rw [mem_associativeNucleus_iff_associator] at hn
  have hc := associator_cocycle x y n z
  rw [(hn y z).2.1, (hn (x * y) z).2.1, (hn x y).2.2] at hc
  exact sub_eq_zero.1 (by simpa using hc)

end Nucleus

/-! ### Alternativity, the Moufang identities, and linearizations -/

section Alternativity

variable {R : Type*} [NonUnitalNonAssocRing R]

namespace AlternativeLaws

/-- The associator vanishes when its first two arguments agree. -/
theorem associator_self_left (hR : AlternativeLaws R) (x y : R) :
    associator x x y = 0 :=
  sub_eq_zero.2 (hR x y).1

/-- The associator vanishes when its last two arguments agree. -/
theorem associator_self_right (hR : AlternativeLaws R) (x y : R) :
    associator x y y = 0 :=
  sub_eq_zero.2 (hR y x).2

/-- The associator changes sign when its first two arguments are swapped. -/
theorem associator_swap_left (hR : AlternativeLaws R) (x y z : R) :
    associator y x z = -associator x y z := by
  have h := hR.associator_self_left (x + y) z
  rw [associator_add_left, associator_add_middle, associator_add_middle,
    hR.associator_self_left, hR.associator_self_left] at h
  exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)

/-- The associator changes sign when its last two arguments are swapped. -/
theorem associator_swap_right (hR : AlternativeLaws R) (x y z : R) :
    associator x z y = -associator x y z := by
  have h := hR.associator_self_right x (y + z)
  rw [associator_add_middle, associator_add_right, associator_add_right,
    hR.associator_self_right, hR.associator_self_right] at h
  exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)

/-- The associator vanishes when its first and third arguments agree (the flexible law). -/
theorem associator_self_outer (hR : AlternativeLaws R) (x y : R) :
    associator x y x = 0 := by
  rw [hR.associator_swap_right, hR.associator_self_left, neg_zero]

/-- **The flexible law**: `x * y * x = x * (y * x)`. -/
theorem flexible (hR : AlternativeLaws R) (x y : R) : x * y * x = x * (y * x) :=
  sub_eq_zero.1 (hR.associator_self_outer x y)

/-- Reversing all three arguments of the associator changes its sign. -/
theorem associator_rev (hR : AlternativeLaws R) (x y z : R) :
    associator x y z = -associator z y x := by
  rw [hR.associator_swap_left y x z, hR.associator_swap_right y z x,
    hR.associator_swap_left z y x, neg_neg]

/-- Cyclic permutation of all three arguments preserves the associator. -/
theorem associator_cyclic (hR : AlternativeLaws R) (x y z : R) :
    associator x y z = associator y z x := by
  rw [hR.associator_swap_left y x z, hR.associator_swap_right y z x, neg_neg]

/-- Left multiplication identity for the associator in an alternative ring:
`associator a (a * b) d = associator (a * a) b d - a * associator a b d`. -/
theorem associator_self_mul_middle (hR : AlternativeLaws R) (a b d : R) :
    associator a (a * b) d = associator (a * a) b d - a * associator a b d := by
  have hc := associator_cocycle a a b d
  simp only [hR.associator_self_left, zero_mul, sub_zero] at hc
  apply eq_of_sub_eq_zero
  rw [← hc]
  abel

/-- **First linearization identity**: `a * associator b a d + associator a (b * a) d = 0`. -/
theorem mul_associator_add_associator_mul_middle_eq_zero (hR : AlternativeLaws R) (a b d : R) :
    a * associator b a d + associator a (b * a) d = 0 := by
  -- In `associator_cocycle a b a d`, `associator a b a = 0` by the flexible law; swapping `(a * b)`
  -- and `(a * d)` past `a` exposes `associator a (a * b) d` and `associator a (a * d) b`, whose
  -- `associator (a * a)` terms cancel by antisymmetry, leaving `a * associator b a d + ... = 0`.
  have hc := associator_cocycle a b a d
  rw [hR.associator_self_outer, zero_mul, add_zero, hR.associator_swap_left a (a * b) d,
    sub_neg_eq_add, hR.associator_swap_right a (a * d) b, sub_neg_eq_add,
    hR.associator_self_mul_middle a b d, hR.associator_self_mul_middle a d b,
    hR.associator_swap_right (a * a) b d, hR.associator_swap_right a b d] at hc
  rw [← hc]
  simp only [mul_neg]
  abel

/-- From `mul_associator_add_associator_mul_middle_eq_zero`, if `associator s m d = 0` then
`associator m (s * m) d = 0`. -/
theorem associator_mul_self_middle_of_eq_zero (hR : AlternativeLaws R) {s m d : R}
    (h : associator s m d = 0) : associator m (s * m) d = 0 := by
  have hlin := hR.mul_associator_add_associator_mul_middle_eq_zero m s d
  rwa [h, mul_zero, zero_add] at hlin

/-- **The left Moufang identity**: `x * y * x * z = x * (y * (x * z))`. -/
theorem moufang_left (hR : AlternativeLaws R) (x y z : R) :
    x * y * x * z = x * (y * (x * z)) := by
  have hlin := hR.mul_associator_add_associator_mul_middle_eq_zero x y z
  rw [hR.flexible x y]
  apply eq_of_sub_eq_zero
  have h : x * (y * x) * z - x * (y * (x * z)) =
      x * associator y x z + associator x (y * x) z := by
    simp only [associator_apply, mul_sub]; abel
  rw [h, hlin]

/-- **The right Moufang identity**: `x * (y * z * y) = x * y * z * y`. -/
theorem moufang_right (hR : AlternativeLaws R) (x y z : R) :
    x * (y * z * y) = x * y * z * y := by
  have h := hR.mulOpposite.moufang_left (MulOpposite.op y) (MulOpposite.op z) (MulOpposite.op x)
  apply MulOpposite.op_injective
  rw [hR.flexible y z]
  simp only [MulOpposite.op_mul]
  exact h

/-- **The middle Moufang identity**: `x * y * (z * x) = x * (y * z) * x`. -/
theorem moufang_middle (hR : AlternativeLaws R) (x y z : R) :
    x * y * (z * x) = x * (y * z) * x := by
  rw [hR.flexible x (y * z)]
  apply eq_of_sub_eq_zero
  have hdiff : x * y * (z * x) - x * ((y * z) * x) =
      associator x y (z * x) - x * associator y z x := by
    simp only [associator_apply, mul_sub]
    abel
  rw [hdiff, hR.associator_cyclic y z x, hR.associator_swap_right x (z * x) y,
    ← neg_eq_zero.2 (hR.mul_associator_add_associator_mul_middle_eq_zero x z y)]
  abel

/-- **Second linearization identity**:
`a * associator b c d + c * associator b a d + associator a (b * c) d + associator c (b * a) d = 0`,
the linearization of `mul_associator_add_associator_mul_middle_eq_zero` in `a`. -/
theorem mul_associator_add_mul_associator_add_associator_mul_middle_eq_zero
    (hR : AlternativeLaws R) (a b c d : R) :
    a * associator b c d + c * associator b a d +
      associator a (b * c) d + associator c (b * a) d = 0 := by
  have h := hR.mul_associator_add_associator_mul_middle_eq_zero (a + c) b d
  have ha := hR.mul_associator_add_associator_mul_middle_eq_zero a b d
  have hc := hR.mul_associator_add_associator_mul_middle_eq_zero c b d
  rw [add_mul, mul_add, associator_add_middle, mul_add, mul_add, associator_add_left,
    associator_add_middle, associator_add_middle] at h
  have h' : (a * associator b a d + associator a (b * a) d) +
      (c * associator b c d + associator c (b * c) d) +
      (a * associator b c d + c * associator b a d +
        associator a (b * c) d + associator c (b * a) d) = 0 := by
    rw [← h]; abel
  rw [ha, hc, zero_add, zero_add] at h'
  exact h'

/-- An element of the form `x * n` (`n` in the associative nucleus) in an alternative ring
satisfies `associator (x * n) y x = 0`. -/
theorem associator_mul_left_outer_of_mem_associativeNucleus (hR : AlternativeLaws R) {n : R}
    (hn : n ∈ associativeNucleus R) (x y : R) : associator (x * n) y x = 0 := by
  rw [mem_associativeNucleus_iff_associator] at hn
  have hc := associator_cocycle x n y x
  rw [(hn y x).1, (hn x (y * x)).2.1, (hn x y).2.1, hR.associator_self_outer x (n * y)] at hc
  simpa using hc

/-- An element of the form `n * x` (`n` in the associative nucleus) in an alternative ring
satisfies `associator x y (n * x) = 0`. -/
theorem associator_mul_right_outer_of_mem_associativeNucleus (hR : AlternativeLaws R) {n : R}
    (hn : n ∈ associativeNucleus R) (x y : R) : associator x y (n * x) = 0 :=
  (associator_mul_middle_of_mem_associativeNucleus hn x y x).symm.trans
    (hR.associator_self_outer x (y * n))

/-- An element of the form `x * n` (`n` in the associative nucleus) in an alternative ring
satisfies `associator x (x * n) y = 0`. -/
theorem associator_mul_middle_self_of_mem_associativeNucleus (hR : AlternativeLaws R) {n : R}
    (hn : n ∈ associativeNucleus R) (x y : R) : associator x (x * n) y = 0 :=
  (associator_mul_middle_of_mem_associativeNucleus hn x x y).trans
    (hR.associator_self_left x (n * y))

end AlternativeLaws

end Alternativity

end TauCeti
