/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Families of multilinear maps on tuples of equal lengths

For a family `f n` of multilinear maps in `n` arguments, such as the operations of an `A∞` module
or the coefficients of a type `DA` bimodule, the values `f m b` and `f n a` agree when `m = n` and
the tuples `b` and `a` have equal entries after the cast of indices along `m = n`
(`TauCeti.multilinearFamily_apply_congr`). This rewrites an operation evaluated on a tuple whose
length is only propositionally equal to the expected one.

## Main results

* `TauCeti.multilinearFamily_apply_congr`: `f m b = f n a` for `m = n` and
  `b l = a (Fin.cast h l)`.
-/

public section

namespace TauCeti

variable {R A V : Type*} [Semiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid V] [Module R V]

/-- Two evaluations of a family of multilinear maps on tuples of equal lengths with equal entries
agree. -/
theorem multilinearFamily_apply_congr
    (f : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V) {m n : ℕ} (h : m = n)
    {b : Fin m → A} {a : Fin n → A} (hab : ∀ l, b l = a (Fin.cast h l)) : f m b = f n a := by
  subst h
  exact congrArg _ (funext hab)

end TauCeti
