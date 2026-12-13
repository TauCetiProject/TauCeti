/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Families of multilinear maps indexed by the number of arguments

A family `act n : MultilinearMap σ (fun _ : Fin n => A) V`, one multilinear map in `n` arguments for
every `n`, such as the operations of an `A∞` module or the coefficient matrices of a type `DA`
bimodule, is applied to tuples whose length is often only propositionally equal to the expected
one. This file records that two such applications agree when the lengths are equal and the entries
agree along `Fin.cast` (`TauCeti.multilinearFamily_congr`).
-/

public section

namespace TauCeti

variable {R S A V : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [AddCommMonoid A] [Module R A]
  [AddCommMonoid V] [Module S V]

/-- A family of multilinear maps indexed by the length takes the same value on two tuples of equal
lengths with equal entries. -/
theorem multilinearFamily_congr (act : (n : ℕ) → MultilinearMap σ (fun _ : Fin n => A) V)
    {m n : ℕ} (h : m = n) {b : Fin m → A} {a : Fin n → A} (hab : ∀ l, b l = a (Fin.cast h l)) :
    act m b = act n a := by
  subst h
  exact congrArg _ (funext hab)

end TauCeti
