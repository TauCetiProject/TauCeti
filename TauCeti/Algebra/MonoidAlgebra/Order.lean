/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Finsupp.Order

/-!
# Elements of a monoid algebra with nonnegative coefficients

Over an ordered semiring `R`, the elements of the monoid algebra `R[M]` with nonnegative
coefficients are closed under products and powers, and under pushing forward along a map of the
index types.

## Main results

* `MonoidAlgebra.coeff_mul_nonneg`, `MonoidAlgebra.coeff_pow_nonneg`: products and powers of
  elements with nonnegative coefficients have nonnegative coefficients.
* `MonoidAlgebra.coeff_mapDomain_nonneg`: so does the image under `MonoidAlgebra.mapDomain f`.

Each has an additive form in the namespace `AddMonoidAlgebra`.
-/

public section

namespace MonoidAlgebra

variable {R M N : Type*} [Semiring R] [PartialOrder R]

/-- The product of two elements with nonnegative coefficients has nonnegative coefficients. -/
@[to_additive (dont_translate := R) coeff_mul_nonneg
/-- The product of two elements with nonnegative coefficients has nonnegative coefficients. -/]
theorem coeff_mul_nonneg [IsOrderedRing R] [Mul M] {x y : MonoidAlgebra R M}
    (hx : ∀ m, 0 ≤ x.coeff m) (hy : ∀ m, 0 ≤ y.coeff m) (m : M) : 0 ≤ (x * y).coeff m := by
  classical
  rw [coeff_mul]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  dsimp only
  split_ifs
  exacts [mul_nonneg (hx a) (hy b), le_rfl]

/-- The powers of an element with nonnegative coefficients have nonnegative coefficients. -/
@[to_additive (dont_translate := R) coeff_pow_nonneg
/-- The powers of an element with nonnegative coefficients have nonnegative coefficients. -/]
theorem coeff_pow_nonneg [IsOrderedRing R] [Monoid M] {x : MonoidAlgebra R M}
    (hx : ∀ m, 0 ≤ x.coeff m) (n : ℕ) (m : M) : 0 ≤ (x ^ n).coeff m := by
  classical
  induction n generalizing m with
  | zero =>
    rw [pow_zero, one_def, coeff_single, Finsupp.single_apply]
    split_ifs
    exacts [zero_le_one, le_rfl]
  | succ n ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg ih hx m

/-- Pushing an element with nonnegative coefficients forward along a map of the index types gives
an element with nonnegative coefficients. -/
@[to_additive (dont_translate := R)
/-- Pushing an element with nonnegative coefficients forward along a map of the index types gives
an element with nonnegative coefficients. -/]
theorem coeff_mapDomain_nonneg [IsOrderedAddMonoid R] {x : MonoidAlgebra R M}
    (hx : ∀ m, 0 ≤ x.coeff m) (f : M → N) (n : N) : 0 ≤ (mapDomain f x).coeff n := by
  rw [coeff_mapDomain]
  exact Finsupp.mapDomain_nonneg (fun m ↦ hx m) n

end MonoidAlgebra
