/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Algebra.Order.Ring.Cone

import Mathlib.Tactic.Ring

/-! # Basic constructions for ring preorderings

We describe adjoining one element to a preordering and its least-extension property. The
underlying subsemiring `P + a P` (`Subsemiring.adjoinOfSqMem`) only needs `a ^ 2 ∈ P`.
If a subsemiring contains the squares of elements of a submonoid, adding its elements to
those squares gives a submonoid (`Submonoid.sqAddCone`). Nonempty directed suprema preserve
preorderings.
The nonnegative cone of a linearly ordered strict ordered commutative ring is an ordering.
At an ordering of a commutative ring, the
support is a prime ideal, so products of elements outside it stay outside it, and multiplication
by a nonnegative element outside the support preserves and reflects membership. Over a field, a
preordering that contains one sign of every element is an ordering, an ordering is maximal among
pointed subsemirings, and membership at an ordering is compatible with inverses, negation and
products of nonzero elements.

The one-element construction is part of the classical preordering extension
argument; see Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 3](https://www.math.uni-konstanz.de/algebra/WS0910/Notes03.pdf),
Lemma 2.1. The proper extension to an ordering is proved in
`TauCeti.Algebra.Order.Ring.Ordering.Extension`.
-/

public section

namespace Submonoid

variable {A : Type*} [CommSemiring A] {T : Subsemiring A}

/-- The submonoid of elements `b ^ 2 + t` with `b ∈ M` and `t ∈ T`, where the subsemiring `T`
contains the square of each element of `M`. -/
def sqAddCone (M : Submonoid A) (hT : ∀ b ∈ M, b ^ 2 ∈ T) : Submonoid A where
  carrier := {x | ∃ b ∈ M, ∃ t ∈ T, b ^ 2 + t = x}
  one_mem' := ⟨1, M.one_mem, 0, T.zero_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨b, hb, s, hs, rfl⟩ ⟨c, hc, t, ht, rfl⟩
    exact ⟨b * c, M.mul_mem hb hc, b ^ 2 * t + (c ^ 2 + t) * s,
      T.add_mem (T.mul_mem (hT b hb) ht)
        (T.mul_mem (T.add_mem (hT c hc) ht) hs), by ring⟩

/-- Membership in the multiplicative set of squares from `M` plus elements of `T`. -/
@[simp] theorem mem_sqAddCone {M : Submonoid A} {hT : ∀ b ∈ M, b ^ 2 ∈ T} {x : A} :
    x ∈ M.sqAddCone hT ↔ ∃ b ∈ M, ∃ t ∈ T, b ^ 2 + t = x := .rfl

end Submonoid

namespace Subsemiring

variable {R : Type*} [CommSemiring R]

/-- The subsemiring `P + a P` of expressions `u + a * v` with `u, v ∈ P`. It is closed under
multiplication because `a ^ 2 ∈ P`. -/
def adjoinOfSqMem (P : Subsemiring R) (a : R) (ha : a ^ 2 ∈ P) : Subsemiring R where
  carrier := {x | ∃ u ∈ P, ∃ v ∈ P, x = u + a * v}
  zero_mem' := ⟨0, P.zero_mem, 0, P.zero_mem, by simp⟩
  one_mem' := ⟨1, P.one_mem, 0, P.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu, v, hv, rfl⟩ ⟨w, hw, z, hz, rfl⟩
    exact ⟨u + w, P.add_mem hu hw, v + z, P.add_mem hv hz, by ring⟩
  mul_mem' := by
    rintro x y ⟨u, hu, v, hv, rfl⟩ ⟨w, hw, z, hz, rfl⟩
    exact ⟨u * w + a ^ 2 * (v * z), P.add_mem (P.mul_mem hu hw) (P.mul_mem ha (P.mul_mem hv hz)),
      u * z + v * w, P.add_mem (P.mul_mem hu hz) (P.mul_mem hv hw), by ring⟩

/-- Membership in `P + a P` is a linear expression with coefficients in `P`. -/
@[simp] theorem mem_adjoinOfSqMem {P : Subsemiring R} {a : R} {ha : a ^ 2 ∈ P} {x : R} :
    x ∈ P.adjoinOfSqMem a ha ↔ ∃ u ∈ P, ∃ v ∈ P, x = u + a * v := Iff.rfl

/-- `P + a P` contains `P`. -/
@[simp] theorem le_adjoinOfSqMem (P : Subsemiring R) (a : R) (ha : a ^ 2 ∈ P) :
    P ≤ P.adjoinOfSqMem a ha :=
  fun x hx => ⟨x, hx, 0, P.zero_mem, by simp⟩

/-- The adjoined element belongs to `P + a P`. -/
-- Apply this before `mem_adjoinOfSqMem` expands membership into an existential formula.
@[simp↓] theorem self_mem_adjoinOfSqMem (P : Subsemiring R) (a : R) (ha : a ^ 2 ∈ P) :
    a ∈ P.adjoinOfSqMem a ha :=
  ⟨0, P.zero_mem, 1, P.one_mem, by simp⟩

/-- `P + a P` is the least subsemiring containing `P` and `a`. -/
@[simp] theorem adjoinOfSqMem_le_iff (P : Subsemiring R) (a : R) (ha : a ^ 2 ∈ P)
    {Q : Subsemiring R} : P.adjoinOfSqMem a ha ≤ Q ↔ P ≤ Q ∧ a ∈ Q := by
  refine ⟨fun h ↦ ⟨(P.le_adjoinOfSqMem a ha).trans h, h (P.self_mem_adjoinOfSqMem a ha)⟩, ?_⟩
  rintro ⟨hPQ, haQ⟩ x ⟨u, hu, v, hv, rfl⟩
  exact Q.add_mem (hPQ hu) (Q.mul_mem haQ (hPQ hv))

/-- The nonnegative elements of a linearly ordered strict ordered commutative ring, such as an
ordered field, form an ordering. -/
theorem isOrdering_nonneg (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    (nonneg R).IsOrdering := by
  have hP : (nonneg R).IsPreordering := .of_isSpanning (.nonneg R) fun h ↦
    (neg_one_lt_zero (R := R)).not_ge (mem_nonneg.mp (h ▸ mem_top (-1)))
  refine hP.isOrdering_iff.2 fun a b hab ↦ ?_
  simp only [mem_nonneg, neg_nonneg] at hab ⊢
  by_contra! h
  exact (mul_pos_of_neg_of_neg h.1 h.2).not_ge hab

end Subsemiring

namespace Subsemiring.IsPreordering

section CommRing

variable {R : Type*} [CommRing R] {P : Subsemiring R}

/-- Adjoin an element to a preordering using expressions `u + a * v`.
The resulting subsemiring need not remain a proper preordering. -/
def adjoin (hP : P.IsPreordering) (a : R) : Subsemiring R :=
  P.adjoinOfSqMem a (hP.pow_two_mem a)

/-- Membership in the extension is a linear expression with coefficients in the cone. -/
@[simp] theorem mem_adjoin (hP : P.IsPreordering) (a x : R) :
    x ∈ hP.adjoin a ↔ ∃ u ∈ P, ∃ v ∈ P, x = u + a * v := Iff.rfl

/-- The one-element extension contains the original preordering. -/
@[simp] theorem le_adjoin (hP : P.IsPreordering) (a : R) : P ≤ hP.adjoin a :=
  P.le_adjoinOfSqMem a (hP.pow_two_mem a)

/-- The adjoined element belongs to the extension. -/
-- Apply this before `mem_adjoin` expands membership into an existential formula.
@[simp↓] theorem self_mem_adjoin (hP : P.IsPreordering) (a : R) : a ∈ hP.adjoin a :=
  P.self_mem_adjoinOfSqMem a (hP.pow_two_mem a)

/-- The extension is the least subsemiring containing the cone and the adjoined element. -/
@[simp] theorem adjoin_le_iff (hP : P.IsPreordering) (a : R) {Q : Subsemiring R} :
    hP.adjoin a ≤ Q ↔ P ≤ Q ∧ a ∈ Q :=
  P.adjoinOfSqMem_le_iff a (hP.pow_two_mem a)

/-- A nonempty directed supremum of preorderings is a preordering. -/
theorem iSup {ι : Type*} [Nonempty ι] {S : ι → Subsemiring R}
    (hS : ∀ i, (S i).IsPreordering) (hd : Directed (· ≤ ·) S) :
    (⨆ i, S i).IsPreordering where
  mem_of_isSquare := by
    intro x hx
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact le_iSup S i ((hS i).mem_of_isSquare hx)
  neg_one_notMem := by
    intro hx
    obtain ⟨i, hi⟩ := (Subsemiring.mem_iSup_of_directed hd).mp hx
    exact (hS i).neg_one_notMem hi

end CommRing

/-- A field preordering that contains one sign of every element is an ordering. -/
theorem isOrdering_of_isSpanning {K : Type*} [Field K] {P : Subsemiring K}
    (hP : P.IsPreordering) (hs : P.IsSpanning) : P.IsOrdering := by
  have hbot : P.supportIdeal hs = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [Subsemiring.mem_supportIdeal, Subsemiring.mem_support] at hx
    exact Ideal.mem_bot.mpr (hP.isPointed.eq_zero_of_mem_of_neg_mem hx.1 hx.2)
  apply Subsemiring.IsOrdering.of_isPrime_supportIdeal hs
  rw [hbot]
  infer_instance

/-- Over a field, a preordering contains the inverse of an element exactly when it contains the
element. -/
@[simp] theorem inv_mem_iff {K : Type*} [Field K] {P : Subsemiring K} (hP : P.IsPreordering)
    {a : K} : a⁻¹ ∈ P ↔ a ∈ P :=
  ⟨fun h ↦ inv_inv a ▸ hP.inv_mem h, hP.inv_mem⟩

end Subsemiring.IsPreordering

namespace Subsemiring.IsOrdering

section CommRing

variable {A : Type*} [CommRing A] {P : Subsemiring A}

/-- The support of an ordering is prime: a product of elements outside it is outside it. -/
theorem mul_notMem_support (hP : P.IsOrdering) {a b : A} (ha : a ∉ P.support)
    (hb : b ∉ P.support) : a * b ∉ P.support := fun h ↦
  (hP.mem_support_or_mem_support h).elim ha hb

/-- Adding a cone element to a square outside the support keeps it outside the support. -/
theorem sq_add_notMem_supportIdeal (hP : P.IsOrdering) (t : A) (ht : t ∈ P)
    (u : A) (hu : u ∉ P.supportIdeal hP.isSpanning) :
    u ^ 2 + t ∉ P.supportIdeal hP.isSpanning := by
  intro hut
  refine hu (hP.isPrime_supportIdeal.mem_of_pow_mem 2 ((mem_supportIdeal hP.isSpanning).2
    (mem_support.2 ⟨hP.isPreordering.pow_two_mem u, ?_⟩)))
  rw [show -u ^ 2 = -(u ^ 2 + t) + t by ring]
  exact P.add_mem (mem_support.1 ((mem_supportIdeal hP.isSpanning).1 hut)).2 ht

/-- Multiplying by an element that is nonnegative and outside the support does not change
membership in an ordering: if `d ∈ P` and `-d ∉ P`, then `d * a ∈ P` exactly when `a ∈ P`. -/
theorem mul_mem_iff_of_mem_of_notMem_support (hP : P.IsOrdering) {a d : A} (hd : d ∈ P)
    (hd' : d ∉ P.support) : d * a ∈ P ↔ a ∈ P := by
  refine ⟨fun h ↦ ?_, P.mul_mem hd⟩
  by_contra ha
  have hna : -a ∈ P := (isSpanning_def.mp hP.isSpanning a).resolve_left ha
  -- `d * a` lies in the support, which is prime and contains neither `d` nor `a`.
  exact hP.mul_notMem_support hd' (fun h' ↦ ha (mem_support.mp h').1)
    (mem_support.mpr ⟨h, by simpa using P.mul_mem hd hna⟩)

end CommRing

variable {K : Type*} [Field K] {P : Subsemiring K} {a b : K}

/-- A nonzero element of a field is negative at an ordering exactly when it is not
nonnegative. -/
theorem neg_mem_iff_notMem (hP : P.IsOrdering) (ha : a ≠ 0) : -a ∈ P ↔ a ∉ P :=
  ⟨fun h h' ↦ ha (hP.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem h' h),
    (isSpanning_def.mp hP.isSpanning a).resolve_left⟩

/-- A product of nonzero elements of a field is nonnegative at an ordering exactly when its
factors have the same sign. -/
theorem mul_mem_iff (hP : P.IsOrdering) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ∈ P ↔ (a ∈ P ↔ b ∈ P) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hs := isSpanning_def.mp hP.isSpanning
  rcases hs a with ha' | ha' <;> rcases hs b with hb' | hb'
  · simp [ha', hb', P.mul_mem ha' hb']
  · have : -(a * b) ∈ P := by simpa using P.mul_mem ha' hb'
    simp [ha', (hP.neg_mem_iff_notMem hb).mp hb', (hP.neg_mem_iff_notMem hab).mp this]
  · have : -(a * b) ∈ P := by simpa using P.mul_mem ha' hb'
    simp [hb', (hP.neg_mem_iff_notMem ha).mp ha', (hP.neg_mem_iff_notMem hab).mp this]
  · have : a * b ∈ P := by simpa using P.mul_mem ha' hb'
    simp [this, (hP.neg_mem_iff_notMem ha).mp ha', (hP.neg_mem_iff_notMem hb).mp hb']

/-- An ordering of a field is maximal among pointed subsemirings: any pointed subsemiring
containing it is equal to it. -/
theorem eq_of_le (hP : P.IsOrdering) {Q : Subsemiring K} (hQ : Q.IsPointed) (h : P ≤ Q) :
    P = Q :=
  le_antisymm h <| (AddSubmonoid.IsSpanning.maximal_isPointed hP.isPreordering.isPointed
    hP.isSpanning).2 hQ h

end Subsemiring.IsOrdering
