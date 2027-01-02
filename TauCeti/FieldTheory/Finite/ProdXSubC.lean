/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The product of the linear factors over a finite field

Over a finite field `K` with `q` elements, the polynomial `X ^ q - X` is monic of degree `q` and
has every element of `K` as a simple root (`FiniteField.roots_X_pow_card_sub_X`), so it is the
product of the linear factors `X - a` over all `a : K`.

## Main results

* `TauCeti.FiniteField.prod_X_sub_C_eq_X_pow_card_sub_X`: `∏ a : K, (X - a) = X ^ q - X`.
* `TauCeti.FiniteField.prod_sub_algebraMap_eq_pow_card_sub`: `∏ c : K, (x - c) = x ^ q - x` for `x`
  in a commutative `K`-algebra; `Polynomial.prod_sub_C_eq_pow_card_sub` is the case of `K[X]`.
* `Polynomial.card_roots_toFinset_eq_natDegree_gcd`: for `f ≠ 0`, the number of distinct roots
  of `f` in `K` is the degree of `gcd (X ^ q - X) f`.
-/

public section

open Polynomial

namespace TauCeti.FiniteField

variable (K : Type*) [Field K] [Fintype K]

/-- Over a finite field `K` with `q` elements, `X ^ q - X` is the product of the linear factors
`X - a` over all `a : K`. -/
theorem prod_X_sub_C_eq_X_pow_card_sub_X :
    ∏ a : K, (X - C a) = (X ^ Fintype.card K - X : K[X]) := by
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card
  have hroots := _root_.FiniteField.roots_X_pow_card_sub_X K
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub (p := (X : K[X])) (by rw [degree_X]; exact_mod_cast hcard))
    (by rw [natDegree_X_pow_sub_X hcard, hroots]; simp)
  rwa [hroots] at h

/-- For an element `x` of a commutative algebra over a finite field `K` with `q` elements,
`∏ c : K, (x - c)` is `x ^ q - x`. -/
theorem prod_sub_algebraMap_eq_pow_card_sub {A : Type*} [CommRing A] [Algebra K A] (x : A) :
    ∏ c : K, (x - algebraMap K A c) = x ^ Fintype.card K - x := by
  simpa only [map_prod, map_sub, map_pow, aeval_X, aeval_C] using
    congrArg (aeval x) (prod_X_sub_C_eq_X_pow_card_sub_X K)

variable {K} in
/-- For `h : K[X]`, with `K` a finite field of `q` elements, `∏ c : K, (h - C c) = h ^ q - h`. -/
theorem _root_.Polynomial.prod_sub_C_eq_pow_card_sub (h : K[X]) :
    ∏ c : K, (h - C c) = h ^ Fintype.card K - h := by
  simpa only [algebraMap_eq] using prod_sub_algebraMap_eq_pow_card_sub K h

end TauCeti.FiniteField

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Finite K]

/-- For `f ≠ 0` over a finite field `K` with `q` elements, the number of distinct roots of `f` in
`K` is the degree of `gcd (X ^ q - X) f`. The proof combines Mathlib's
`FiniteField.roots_X_pow_card_sub_X` with
`Polynomial.natDegree_gcd_eq_card_roots_inter_of_splits`. -/
theorem card_roots_toFinset_eq_natDegree_gcd {f : K[X]} (hf : f ≠ 0) :
    f.roots.toFinset.card = (gcd (X ^ Nat.card K - X) f).natDegree := by
  let _ : Fintype K := Fintype.ofFinite K
  have hX : (X ^ Nat.card K - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero Finite.one_lt_card
  have hroots : (X ^ Nat.card K - X : K[X]).roots = Finset.univ.val := by
    rw [Nat.card_eq_fintype_card]
    exact _root_.FiniteField.roots_X_pow_card_sub_X K
  -- The gcd of `GCDMonoid` is the normalization of the Euclidean gcd.
  have hgcd : gcd (X ^ Nat.card K - X) f =
      normalize (EuclideanDomain.gcd (X ^ Nat.card K - X) f) :=
    gcd_greatest (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
      fun _ ↦ EuclideanDomain.dvd_gcd
  rw [hgcd, natDegree_normalize,
    natDegree_gcd_eq_card_roots_inter_of_splits hX hf splits_X_pow_nat_card_sub_X, hroots,
    ← Multiset.toFinset_card_of_nodup (Finset.univ.nodup.inter_left f.roots)]
  simp

end Polynomial
