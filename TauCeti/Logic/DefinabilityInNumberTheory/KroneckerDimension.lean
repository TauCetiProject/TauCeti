/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Kronecker dimension of a field

`TauCeti.kroneckerDimension` uses `Algebra.trdeg` over the bottom subfield, which is the
prime field, and `ringChar` to account for the characteristic-zero contribution.
-/

public section

namespace TauCeti

/-- The Kronecker dimension of a field `K` is its transcendence degree over its prime
subfield, plus one in characteristic zero (Dittmann–Pop, §1; Poonen, Definition 2.1). -/
noncomputable def kroneckerDimension (K : Type*) [Field K] : Cardinal :=
  Algebra.trdeg ↥(⊥ : Subfield K) K + (if ringChar K = 0 then 1 else 0)

/-- The Kronecker dimension of `K` adds the characteristic-zero term to the
transcendence degree of `K` over its prime subfield. -/
@[simp low] theorem kroneckerDimension_eq_trdeg_add (K : Type*) [Field K] :
    kroneckerDimension K =
      Algebra.trdeg ↥(⊥ : Subfield K) K + (if ringChar K = 0 then 1 else 0) := by rfl

/-- In characteristic zero, `kroneckerDimension` is one more than the transcendence degree
over the prime subfield. -/
@[simp] theorem kroneckerDimension_of_ringChar_eq_zero {K : Type*} [Field K]
    (h : ringChar K = 0) :
    kroneckerDimension K = Algebra.trdeg ↥(⊥ : Subfield K) K + 1 := by
  rw [kroneckerDimension_eq_trdeg_add, ite_eq_left h]

/-- In positive characteristic, `kroneckerDimension` is the transcendence degree over the
prime subfield. -/
@[simp] theorem kroneckerDimension_of_ringChar_ne_zero {K : Type*} [Field K]
    (h : ringChar K ≠ 0) :
    kroneckerDimension K = Algebra.trdeg ↥(⊥ : Subfield K) K := by
  simp only [kroneckerDimension_eq_trdeg_add, ite_eq_right h, add_zero]

end TauCeti
