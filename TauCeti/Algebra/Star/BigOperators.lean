/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Adjoints of list products

In a monoid with a product-reversing involution (`StarMul`), taking `star` of a list product gives
the product of the adjoints in reversed order. Mathlib's `Mathlib.Algebra.Star.BigOperators` covers
commutative `Finset` products; this file supplies the ordered `List.prod` counterpart.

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
  let g : ι → M := fun i => star (f i)
  induction s using Finset.cons_induction with
  | empty =>
    exact (congrArg star (Finset.noncommProd_empty f comm)).trans
      ((star_one M).trans (Finset.noncommProd_empty g _).symm)
  | cons a s ha ih =>
    have hc : (s : Set ι).Pairwise (Function.onFun Commute f) :=
      fun _ hi _ hj hij => comm (Finset.mem_cons_of_mem hi) (Finset.mem_cons_of_mem hj) hij
    have hL : (Finset.cons a s ha).noncommProd f comm = f a * s.noncommProd f hc :=
      Finset.noncommProd_cons s a f ha comm
    have hR : (Finset.cons a s ha).noncommProd g
        (fun _ hi _ hj hij => (comm hi hj hij).star_star) =
        g a * s.noncommProd g (fun _ hi _ hj hij => (hc hi hj hij).star_star) :=
      Finset.noncommProd_cons s a g ha _
    calc star ((Finset.cons a s ha).noncommProd f comm)
        = star (s.noncommProd f hc) * g a := by rw [hL, star_mul]
      _ = s.noncommProd g (fun _ hi _ hj hij => (hc hi hj hij).star_star) * g a := by
          rw [ih hc]
      _ = g a * s.noncommProd g (fun _ hi _ hj hij => (hc hi hj hij).star_star) :=
          (Finset.noncommProd_commute s g _ (g a) fun i hi =>
            (comm (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi)
              (fun h => ha (h ▸ hi))).star_star).symm.eq
      _ = (Finset.cons a s ha).noncommProd g
            (fun _ hi _ hj hij => (comm hi hj hij).star_star) := hR.symm
