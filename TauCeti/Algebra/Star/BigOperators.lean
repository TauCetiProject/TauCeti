/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Finset.NoncommProd

/-!
# Adjoints of list and noncommutative finset products

In a monoid with a product-reversing involution (`StarMul`), taking `star` of a list product gives
the product of the adjoints in reversed order, and `star` distributes over an unordered product of
commuting elements (`Finset.noncommProd`). Mathlib's `Mathlib.Algebra.Star.BigOperators` covers
commutative `Finset` products; this file supplies the ordered `List.prod` and noncommutative
commuting `Finset.noncommProd` counterparts.

## Main results

* `TauCeti.star_list_prod`: `star l.prod = (l.map star).reverse.prod`.
* `Finset.star_noncommProd`: `star` distributes over a commuting `Finset.noncommProd`.
-/

public section

namespace TauCeti

/-- In a star monoid, the adjoint of a list product is the product of the adjoints in reversed
order. -/
theorem star_list_prod {M : Type*} [Monoid M] [StarMul M] (l : List M) :
    star l.prod = (l.map star).reverse.prod :=
  unop_map_list_prod (starMulEquiv : M ≃* Mᵐᵒᵖ) l

end TauCeti

/-- In a star monoid, `star` distributes over an unordered product of commuting elements. -/
theorem Finset.star_noncommProd {ι M : Type*} [Monoid M] [StarMul M] (s : Finset ι)
    (f : ι → M) (comm : (s : Set ι).Pairwise (Function.onFun Commute f)) :
    star (s.noncommProd f comm) =
      s.noncommProd (fun i => star (f i))
        (fun _ hi _ hj hij => (comm hi hj hij).star_star) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact (congrArg star (Finset.noncommProd_empty f comm)).trans
      ((star_one M).trans (Finset.noncommProd_empty (fun i => star (f i)) _).symm)
  | cons a s ha ih =>
    have hL := Finset.noncommProd_cons s a f ha comm
    have hR := Finset.noncommProd_cons' s a (fun i => star (f i)) ha
      (fun _ hi _ hj hij => (comm hi hj hij).star_star)
    rw [hL, hR, star_mul, ih]
