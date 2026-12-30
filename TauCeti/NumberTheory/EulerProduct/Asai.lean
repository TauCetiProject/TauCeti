/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import TauCeti.Algebra.BigOperators.Finset.Pairs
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

/-- The split denominator as a product over both spectra. -/
theorem splitDenom_def (a : ι → R) (b : κ → R) (X : R) :
    splitDenom a b X = ∏ i, ∏ j, (1 - a i * b j * X) := (rfl)

/-- Exchanging the two places above a split place preserves the denominator. -/
theorem splitDenom_comm (a : ι → R) (b : κ → R) (X : R) :
    splitDenom a b X = splitDenom b a X := by
  rw [splitDenom_def, splitDenom_def, Finset.prod_comm]
  simp only [mul_comm (a _) (b _)]

/-- Twisting the two spectra by reciprocal scalars preserves the split factor. -/
theorem splitDenom_twist (a : ι → R) (b : κ → R) (X : R) {u v : R} (h : u * v = 1) :
    splitDenom (fun i => u * a i) (fun j => v * b j) X = splitDenom a b X := by
  simp only [splitDenom, mul_mul_mul_comm u _ v, h, one_mul]

variable [LinearOrder ι]

/-- Inert Asai plus denominator. The order selects each unordered pair once. -/
def inertDenom (a : ι → R) (X : R) : R :=
  (∏ i, (1 - a i * X)) *
    ∏ p : {p : ι × ι // p.1 < p.2}, (1 - a p.val.1 * a p.val.2 * X ^ 2)

/-- The inert denominator separates the linear factors from the increasing pairs. -/
theorem inertDenom_def (a : ι → R) (X : R) :
    inertDenom a X = (∏ i, (1 - a i * X)) *
      ∏ p : {p : ι × ι // p.1 < p.2}, (1 - a p.val.1 * a p.val.2 * X ^ 2) := (rfl)

/-- At an inert place the unramified twist taking the uniformizer to -1
interchanges the two Asai signs. -/
@[simp] theorem inertDenom_neg (a : ι → R) (X : R) :
    inertDenom (-a) X = inertDenom a (-X) := by
  simp [inertDenom]

/-- Multiplying the two inert denominators gives the tensor product denominator
over the quadratic extension. Repeated eigenvalues retain their multiplicities. -/
theorem inertDenom_mul_neg (a : ι → R) (X : R) :
    inertDenom a X * inertDenom a (-X) = splitDenom a a (X ^ 2) := by
  have pairs := congrArg Additive.toMul (TauCeti.sum_symmetric_pairs
    (fun i j => Additive.ofMul (1 - a i * a j * X ^ 2))
    (fun i j => by rw [mul_comm (a i) (a j)]))
  simp only [toMul_sum, toMul_add, toMul_nsmul, toMul_ofMul] at pairs
  rw [splitDenom_def, pairs, inertDenom_def, inertDenom_def, mul_mul_mul_comm]
  simp only [neg_sq]
  rw [pow_two (∏ p : {p : ι × ι // p.1 < p.2}, (1 - a p.val.1 * a p.val.2 * X ^ 2))]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

end TauCeti.Asai
