/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Unramified Asai Euler denominators

At a split place the denominator uses all products of the two Satake spectra.
At an inert place the Asai plus denominator at X has a linear factor for each
eigenvalue and a quadratic factor for each pair of distinct indices. The minus
denominator is obtained by replacing X by -X. In particular the two signs together
give the Rankin–Selberg denominator at X², reflecting the residue degree two.

These are identities before taking reciprocals, so they apply also at poles.
See Flicker, *Twisted tensors and Euler products*, for the Asai Euler product.
-/

public section

namespace TauCeti.Asai

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]

/-- Tensor product Euler denominator, giving either Asai sign at a split place. -/
def splitDenom (a : ι → R) (b : κ → R) (X : R) : R :=
  ∏ i, ∏ j, (1 - a i * b j * X)

/-- Twisting the two spectra by reciprocal scalars preserves the split factor. -/
theorem splitDenom_twist (a : ι → R) (b : κ → R) (X : R) {u v : R} (h : u * v = 1) :
    splitDenom (fun i => u * a i) (fun j => v * b j) X = splitDenom a b X := by
  simp only [splitDenom, mul_mul_mul_comm u _ v, h, one_mul]

variable [LinearOrder ι]

/-- Inert Asai plus denominator. The order selects each unordered pair once. -/
def inertDenom (a : ι → R) (X : R) : R :=
  ∏ i, (1 - a i * X) * ∏ j, if i < j then 1 - a i * a j * X ^ 2 else 1

/-- At an inert place the unramified twist taking the uniformizer to -1
interchanges the two Asai signs. -/
theorem inertDenom_neg (a : ι → R) (X : R) :
    inertDenom (-a) X = inertDenom a (-X) := by
  simp [inertDenom]

/-- Multiplying the two inert denominators gives the tensor product denominator
over the quadratic extension. Repeated eigenvalues retain their multiplicities. -/
theorem inertDenom_mul_neg (a : ι → R) (X : R) :
    inertDenom a X * inertDenom a (-X) = splitDenom a a (X ^ 2) := by
  simp only [inertDenom, neg_sq, Finset.prod_mul_distrib, splitDenom]
  rw [mul_mul_mul_comm]
  conv_lhs =>
    rhs
    rhs
    rw [Finset.prod_comm]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have diag : (1 - a i * X) * (1 - a i * -X) =
      ∏ j, if i = j then 1 - a i * a j * X ^ 2 else 1 := by
    rw [Fintype.prod_ite_eq]
    ring
  rw [diag, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt, mul_comm (a j) (a i)]

end TauCeti.Asai
