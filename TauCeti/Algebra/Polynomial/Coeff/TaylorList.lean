/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Truncated Taylor expansions, computably

The Taylor expansion of a polynomial `p` at `z` is `p(X + z)`, Mathlib's `Polynomial.taylor z p`.
This file computes its coefficients below a fixed degree `k` by a recursion on lists that reduces
in the kernel.

A polynomial `f` is represented modulo `X ^ k` by the list `(List.range k).map f.coeff` of its
first `k` coefficients, the constant one first. Multiplication by `X + z` is a map of such lists,
`TauCeti.Polynomial.mulXAddCList z`: the coefficient of `X ^ i` in `(X + z) f` only involves the
coefficients of `X ^ i` and `X ^ (i - 1)` in `f`, so the truncation is exact and no coefficient of
degree `k` or more is ever computed. Horner's rule for `p(X + z)` then gives
`TauCeti.Polynomial.taylorList z k b`, the first `k` coefficients of the Taylor expansion at `z` of
the polynomial with coefficients `b`.

The definitions are `@[expose]`d, since a consumer computing with them in another module reduces
them in the kernel.

## Main definitions

* `TauCeti.Polynomial.mulXAddCList z l`: multiplication by `X + z` on truncated coefficient lists.
* `TauCeti.Polynomial.taylorList z k b`: the first `k` coefficients of the Taylor expansion at `z`
  of `Polynomial.ofCoeffList b`.

## Main results

* `TauCeti.Polynomial.mulXAddCList_map_coeff`, `TauCeti.Polynomial.iterate_mulXAddCList_map_coeff`:
  on the first `k` coefficients of `f` they give those of `(X + z) f` and `(X + z) ^ n f`.
* `TauCeti.Polynomial.taylorList_eq_map_coeff`: `taylorList` computes the Taylor coefficients.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- Multiplication by `X + z` on constant-first coefficient lists, truncated at the length of the
list. -/
@[expose] def mulXAddCList (z : R) (l : List R) : List R :=
  List.zipWith (fun a b ↦ z * a + b) l (0 :: l)

/-- Truncated multiplication by `X + z` keeps the length of a list. -/
@[simp]
theorem length_mulXAddCList (z : R) (l : List R) : (mulXAddCList z l).length = l.length := by
  simp [mulXAddCList]

/-- On the first `k` coefficients of `f`, `mulXAddCList z` gives the first `k` coefficients of
`(X + z) f`. -/
theorem mulXAddCList_map_coeff (z : R) (k : ℕ) (f : R[X]) :
    mulXAddCList z ((List.range k).map f.coeff) = (List.range k).map ((X + C z) * f).coeff := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  cases i <;> simp [mulXAddCList, add_mul, add_comm]

/-- On the first `k` coefficients of `f`, the `n`-fold iterate of `mulXAddCList z` gives the first
`k` coefficients of `(X + z) ^ n f`. -/
theorem iterate_mulXAddCList_map_coeff (z : R) (k n : ℕ) (f : R[X]) :
    (mulXAddCList z)^[n] ((List.range k).map f.coeff) =
      (List.range k).map ((X + C z) ^ n * f).coeff := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, mulXAddCList_map_coeff, pow_succ', mul_assoc]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- The first `k` coefficients, constant one first, of the Taylor expansion at `z` of the
polynomial with constant-first coefficient list `b`, by Horner's rule. -/
@[expose] def taylorList (z : R) (k : ℕ) (b : List R) : List R :=
  b.foldr (fun a l ↦ List.zipWith (· + ·) (a :: List.replicate k 0) (mulXAddCList z l))
    (List.replicate k 0)

/-- **`taylorList` computes Taylor coefficients.** It lists the first `k` coefficients of the
Taylor expansion at `z` of `ofCoeffList b`. -/
theorem taylorList_eq_map_coeff (z : R) (k : ℕ) (b : List R) :
    taylorList z k b = (List.range k).map (taylor z (ofCoeffList b)).coeff := by
  induction b with
  | nil => exact List.ext_getElem (by simp [taylorList]) (by simp [taylorList])
  | cons a b ih =>
    rw [taylorList, List.foldr_cons, ← taylorList, ih, mulXAddCList_map_coeff, ofCoeffList_cons,
      map_add, taylor_C, taylor_mul, taylor_X]
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    cases i <;> simp [coeff_C]

/-- `taylorList z k b` has length `k`. -/
@[simp]
theorem length_taylorList (z : R) (k : ℕ) (b : List R) : (taylorList z k b).length = k := by
  simp [taylorList_eq_map_coeff]

end CommSemiring

end TauCeti.Polynomial
