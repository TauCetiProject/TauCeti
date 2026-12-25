/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# Weights on a monoid with zero

A weight on a monoid with zero `P`, with values in an additive monoid `W`, is a function `w` on the
nonzero elements of `P` with `w 1 = 0` and `w (a b) = w a + w b` whenever `a b ≠ 0`. For example,
the nonzero elements `1, x, …, x^(e-1)` of the monoid with `x^e = 0` have weights `0, 1, …, e - 1`.
This is not a homomorphism of monoids with zero, since `x^i x^j` may vanish.

To have a function on `P` we give `0` the weight `0`.

## Main definitions

* `TauCeti.PointedMonoidWeight P W`: the type of weights.
* `TauCeti.PointedMonoidWeight.withZero φ`: the weight on `M₊` given by a homomorphism `φ` from a
  monoid `M` to `W`.

## Main results

* `TauCeti.PointedMonoidWeight.map_list_prod`: the weight of a nonzero product of a list.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.2.
-/

public section

namespace TauCeti

/-- A weight on a monoid with zero `P` with values in an additive monoid `W`: a function which
vanishes at `1` and is additive on the nonzero products. Its value at `0`, which plays no role, is
`0`. -/
structure PointedMonoidWeight (P W : Type*) [MulZeroOneClass P] [AddZeroClass W] where
  /-- The underlying function. -/
  toFun : P → W
  /-- The element zero is given weight zero. -/
  map_zero' : toFun 0 = 0
  /-- The unit has weight zero. -/
  map_one' : toFun 1 = 0
  /-- Weights add in nonzero products. -/
  map_mul' {a b : P} (h : a * b ≠ 0) : toFun (a * b) = toFun a + toFun b

namespace PointedMonoidWeight

variable {P W : Type*} [MulZeroOneClass P] [AddZeroClass W]

instance : FunLike (PointedMonoidWeight P W) P W where
  coe := toFun
  coe_injective w w' h := by cases w; cases w'; congr

@[simp]
lemma coe_mk (f : P → W) (h₀ h₁ h) : ⇑(⟨f, h₀, h₁, h⟩ : PointedMonoidWeight P W) = f := rfl

@[simp]
lemma toFun_eq_coe (w : PointedMonoidWeight P W) : w.toFun = ⇑w := rfl

@[ext]
lemma ext {w w' : PointedMonoidWeight P W} (h : ∀ a, w a = w' a) : w = w' :=
  DFunLike.ext _ _ h

variable (w : PointedMonoidWeight P W)

@[simp]
protected lemma map_zero : w 0 = 0 := w.map_zero'

@[simp]
protected lemma map_one : w 1 = 0 := w.map_one'

protected lemma map_mul {a b : P} (h : a * b ≠ 0) : w (a * b) = w a + w b := w.map_mul' h

/-- The weight of a nonzero product of a list is the sum of the weights of its entries. -/
lemma map_list_prod {l : List P} (h : l.prod ≠ 0) : w l.prod = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons] at h
    rw [List.prod_cons, w.map_mul h, ih (right_ne_zero_of_mul h), List.map_cons, List.sum_cons]

/-- A homomorphism from a monoid `M` to `W` gives a weight on the monoid with zero `M₊`. -/
def withZero {M : Type*} [MulOneClass M] (φ : M →* Multiplicative W) :
    PointedMonoidWeight (WithZero M) W where
  toFun a := a.recZeroCoe 0 fun x ↦ (φ x).toAdd
  map_zero' := rfl
  map_one' := by
    rw [← WithZero.coe_one, WithZero.recZeroCoe_coe, map_one, toAdd_one]
  map_mul' {a b} h := by
    induction a with
    | zero => simp at h
    | coe a =>
      induction b with
      | zero => simp at h
      | coe b => rw [← WithZero.coe_mul]; simp only [WithZero.recZeroCoe_coe, map_mul, toAdd_mul]

@[simp]
lemma withZero_coe {M : Type*} [MulOneClass M] (φ : M →* Multiplicative W) (x : M) :
    withZero φ (x : WithZero M) = (φ x).toAdd :=
  (rfl)

end PointedMonoidWeight

end TauCeti
