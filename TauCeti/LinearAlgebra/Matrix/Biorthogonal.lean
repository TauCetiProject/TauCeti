/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Completeness of biorthogonal families

Let `φ` and `ψ` be families of functions on a finite type `n`, indexed by a type with as many
members. Then `φ` and `ψ` are biorthogonal, `∑ z, φ j z * ψ l z = δ j l`, exactly when they are
complete, `∑ j, φ j w * ψ j z = δ w z`. Both say that the matrices with these rows are inverse to
each other, up to a transpose.

## Main results

* `TauCeti.sum_mul_eq_ite_iff_of_card_eq`: biorthogonality is equivalent to completeness.
-/

public section

open Matrix

namespace TauCeti

/-- **Biorthogonal families of full size are complete, and conversely.** For families `φ` and `ψ`
of functions on `n`, indexed by a type `m` with as many members, `∑ z, φ j z * ψ l z` is `1` for
`j = l` and `0` otherwise exactly when `∑ j, φ j w * ψ j z` is `1` for `w = z` and `0`
otherwise. -/
theorem sum_mul_eq_ite_iff_of_card_eq {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (hmn : Fintype.card m = Fintype.card n) {φ ψ : m → n → R} :
    (∀ j l, ∑ z, φ j z * ψ l z = if j = l then 1 else 0) ↔
      ∀ w z, ∑ j, φ j w * ψ j z = if w = z then 1 else 0 := by
  have h₁ : (of φ * (of ψ)ᵀ = 1) ↔ ∀ j l, ∑ z, φ j z * ψ l z = if j = l then 1 else 0 := by
    simp [← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
  have h₂ : ((of ψ)ᵀ * of φ = 1) ↔ ∀ w z, ∑ j, φ j w * ψ j z = if w = z then 1 else 0 := by
    rw [forall_comm]
    simp [← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
  rw [← h₁, ← h₂]
  exact mul_eq_one_comm_of_card_eq _ _ _ hmn

end TauCeti
