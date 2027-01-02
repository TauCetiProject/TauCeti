/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Tactic.NoncommRing

/-!
# Pairs of idempotents

Let `p` and `q` be idempotents in a ring. The square `(p - q) ^ 2 = p - p * q - q * p + q` of their
difference commutes with both `p` and `q`, and their intertwiner
`TauCeti.intertwiner p q = q * p + (1 - q) * (1 - p)` carries `p` to `q`:
`intertwiner p q * p = q * intertwiner p q`. For star projections the polar decomposition of the
intertwiner conjugates `p` to `q` when `‖p - q‖ < 1`; see `TauCeti.Algebra.Star.Projection.Pair`.

## Main definitions

* `TauCeti.intertwiner p q`: the element `q * p + (1 - q) * (1 - p)`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Chapter I, §4.6.
-/

public section

/-- A multiplicative map preserving zero and reflecting zero on idempotents
distinguishes commuting idempotents.

This generalizes the absorption argument of `IsIdempotentElem.eq_of_commute_of_sub_mem_jacobson`,
adapted from T. Dupuy, T. Tucker and Z. Wang's
[pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization),
`Pcf.Stacks.eq_of_isIdempotentElem_of_sub_mem_of_le_jacobson`. -/
theorem IsIdempotentElem.map_inj_of_commute {A B F : Type*} [NonUnitalRing A] [Mul B] [Zero B]
    [FunLike F A B] [MulHomClass F A B] [ZeroHomClass F A B] (f : F)
    (hf : ∀ z, IsIdempotentElem z → f z = 0 → z = 0) {x y : A}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) (hxy : Commute x y) :
    f x = f y ↔ x = y := by
  -- The difference a - a * b is an idempotent fixed on the left by a and killed by b.
  have absorb {a b : A} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
      (hab : Commute a b) (h : f a = f b) : a = a * b := by
    have ha' : a * (a - a * b) = a - a * b := by rw [mul_sub, ← mul_assoc, ha.eq]
    have hb' : b * (a - a * b) = 0 := by
      rw [mul_sub, hab.symm.left_comm, hb.eq, hab.eq, sub_self]
    apply sub_eq_zero.mp
    apply hf
    · rw [IsIdempotentElem, sub_mul, mul_assoc, ha', hb', mul_zero, sub_zero]
    · calc
        _ = f a * f (a - a * b) := by rw [← map_mul, ha']
        _ = 0 := by rw [h, ← map_mul, hb', map_zero]
  exact ⟨fun h ↦ (absorb hx hy hxy h).trans (hxy.eq.trans (absorb hy hx hxy.symm h.symm).symm),
    congrArg f⟩

namespace TauCeti

/-- The intertwiner `q * p + (1 - q) * (1 - p)` of two elements `p` and `q` of a ring. When `p` and
`q` are idempotents it carries `p` to `q`, `intertwiner p q * p = q * intertwiner p q`
(`IsIdempotentElem.intertwiner_mul`). -/
def intertwiner {R : Type*} [Ring R] (p q : R) : R :=
  q * p + (1 - q) * (1 - p)

/-- The defining formula of the intertwiner. -/
theorem intertwiner_def {R : Type*} [Ring R] (p q : R) :
    intertwiner p q = q * p + (1 - q) * (1 - p) :=
  (rfl)

end TauCeti

open TauCeti

namespace IsIdempotentElem

variable {R : Type*} [Ring R] {p q : R}

/-- The square of the difference of two idempotents is `p - p * q - q * p + q`. -/
theorem sub_sq (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    (p - q) ^ 2 = p - p * q - q * p + q := by
  rw [sq, mul_sub, sub_mul, sub_mul, hp.eq, hq.eq]
  abel

/-- The square of the difference of two idempotents is a polynomial in their sum. -/
theorem sub_sq_eq_add_mul_two_sub (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    (p - q) ^ 2 = (p + q) * (2 - (p + q)) := by
  noncomm_ring [hp.eq, hq.eq]

/-- The difference of two idempotents intertwines their sum with its reflection about one. -/
theorem sub_mul_add_eq_two_sub_mul (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    (p - q) * (p + q) = (2 - (p + q)) * (p - q) := by
  noncomm_ring [hp.eq, hq.eq]

/-- Left multiplication of `(p - q) ^ 2` by the idempotent `p` gives `p - p * q * p`. -/
theorem mul_sub_sq (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    p * (p - q) ^ 2 = p - p * q * p := by
  rw [hp.sub_sq hq, mul_add, mul_sub, mul_sub, hp.eq, ← mul_assoc, ← mul_assoc, hp.eq]
  abel

/-- Right multiplication of `(p - q) ^ 2` by the idempotent `p` gives `p - p * q * p`. -/
theorem sub_sq_mul (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    (p - q) ^ 2 * p = p - p * q * p := by
  rw [hp.sub_sq hq, add_mul, sub_mul, sub_mul, hp.eq, mul_assoc, mul_assoc, hp.eq]
  noncomm_ring

/-- The square of the difference of two idempotents commutes with the first. -/
theorem commute_sub_sq_left (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    Commute p ((p - q) ^ 2) :=
  (hp.mul_sub_sq hq).trans (hp.sub_sq_mul hq).symm

/-- The square of the difference of two idempotents commutes with the second. -/
theorem commute_sub_sq_right (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    Commute q ((p - q) ^ 2) := by
  rw [← neg_sub, neg_sq]
  exact hq.commute_sub_sq_left hp

/-- The intertwiner of an idempotent with itself is `1`. -/
@[simp]
theorem intertwiner_self (hp : IsIdempotentElem p) : intertwiner p p = 1 := by
  rw [intertwiner_def, hp.eq, hp.one_sub.eq, add_sub_cancel]

/-- The intertwiner of an idempotent with itself is invertible. -/
theorem isUnit_intertwiner_self (hp : IsIdempotentElem p) : IsUnit (intertwiner p p) :=
  hp.intertwiner_self ▸ isUnit_one

/-- **Intertwining.** The intertwiner `q * p + (1 - q) * (1 - p)` carries the idempotent `p` to the
idempotent `q`. -/
theorem intertwiner_mul (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    intertwiner p q * p = q * intertwiner p q := by
  rw [intertwiner_def, add_mul, mul_add, mul_assoc, hp.eq, mul_assoc, hp.one_sub_mul_self,
    ← mul_assoc, hq.eq, ← mul_assoc, hq.mul_one_sub_self, mul_zero, zero_mul]

/-- The intertwiner composed with the reverse intertwiner is `1 - (p - q) ^ 2`. -/
theorem intertwiner_swap_mul_intertwiner (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    intertwiner q p * intertwiner p q = 1 - (p - q) ^ 2 := by
  calc
    intertwiner q p * intertwiner p q =
        p * (q * q) * p + p * (q * (1 - q)) * (1 - p) +
          (1 - p) * ((1 - q) * q) * p + (1 - p) * ((1 - q) * (1 - q)) * (1 - p) := by
      simp only [intertwiner_def]
      noncomm_ring
    _ = p * q * p + (1 - p) * (1 - q) * (1 - p) := by
      simp only [hq.eq, hq.mul_one_sub_self, hq.one_sub_mul_self, hq.one_sub.eq,
        mul_zero, zero_mul, add_zero]
    _ = 1 - (p - q) ^ 2 := by
      rw [hp.sub_sq hq]
      simp only [sub_mul, mul_sub, one_mul, mul_one, hp.eq]
      noncomm_ring

end IsIdempotentElem
