/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basic

import TauCeti.Algebra.Lie.Subalgebra.Automorphism

/-!
# Negative transpose on the matrix Lie algebra

Negative transpose `X ↦ -Xᵀ` preserves the commutator bracket over any commutative ring `R` and is
its own inverse, giving an `S`-Lie algebra automorphism `TauCeti.negTransposeLieEquiv n S R` of
`Matrix n n R` for every commutative `S`-algebra `R`. It restricts to every `S`-Lie subalgebra
closed under transpose (`LieSubalgebra.restrictNegTranspose`).

## Main definitions

* `TauCeti.negTransposeLieEquiv`: negative transpose `X ↦ -Xᵀ` as an `S`-Lie algebra automorphism
  of `Matrix n n R`.
* `LieSubalgebra.restrictNegTranspose`: its restriction to an `S`-Lie subalgebra of `Matrix n n R`
  closed under transpose.

## Main results

* `TauCeti.negTransposeLieEquiv_involutive` and `TauCeti.negTransposeLieEquiv_symm`: negative
  transpose is an involution, equal to its own inverse.
* `LieSubalgebra.restrictNegTranspose_involutive`, `LieSubalgebra.restrictNegTranspose_symm`,
  `LieSubalgebra.restrictNegTranspose_eq_self_iff`, and
  `LieSubalgebra.restrictNegTranspose_eq_neg_iff`: the restriction is an involution whose fixed and
  negated vectors are the skew-symmetric and symmetric matrices in `L`.

## Formalization source

The packaging by `Matrix.transposeLinearEquiv` and `LinearEquiv.neg` follows the construction in
the closed, unmerged Tau Ceti PR #4951 by mccorvie-agent.
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable (n S R : Type*) [Fintype n] [DecidableEq n] [CommRing S] [CommRing R] [Algebra S R]

/-- Negative transpose `X ↦ -Xᵀ` as an `S`-Lie algebra automorphism of `Matrix n n R`. -/
def negTransposeLieEquiv : Matrix n n R ≃ₗ⁅S⁆ Matrix n n R where
  __ := (transposeLinearEquiv n n S R).trans (LinearEquiv.neg S)
  map_lie' {X Y} := by
    simp [Ring.lie_def, transpose_mul]

variable {n S R} in
/-- The matrix value of negative transpose. -/
@[simp]
theorem negTransposeLieEquiv_apply (X : Matrix n n R) :
    negTransposeLieEquiv n S R X = -Xᵀ :=
  (rfl)

/-- Negative transpose is an involution. -/
theorem negTransposeLieEquiv_involutive :
    Function.Involutive (negTransposeLieEquiv n S R) :=
  fun X ↦ by simp

/-- Negative transpose is its own inverse. -/
@[simp]
theorem negTransposeLieEquiv_symm :
    (negTransposeLieEquiv n S R).symm = negTransposeLieEquiv n S R :=
  (rfl)

end TauCeti

namespace LieSubalgebra

open TauCeti

variable {n S R : Type*} [Fintype n] [DecidableEq n] [CommRing S] [CommRing R] [Algebra S R]
  (L : LieSubalgebra S (Matrix n n R)) (hL : ∀ X ∈ L, Xᵀ ∈ L)

/-- Negative transpose `X ↦ -Xᵀ` restricted to an `S`-Lie subalgebra `L` of `𝔤𝔩_n(R)` closed under
transpose. -/
def restrictNegTranspose : L ≃ₗ⁅S⁆ L :=
  (negTransposeLieEquiv n S R).ofSubalgebras L L
    (map_eq_self_of_involutive _ (negTransposeLieEquiv_involutive n S R) fun X hX ↦ by
      simpa using L.neg_mem (hL X hX))

/-- The matrix value of `restrictNegTranspose` is negative transpose. -/
@[simp]
theorem coe_restrictNegTranspose_apply (X : L) :
    (L.restrictNegTranspose hL X : Matrix n n R) = -(X : Matrix n n R)ᵀ := by
  simp [restrictNegTranspose]

/-- `X ↦ -Xᵀ` is an involution. -/
theorem restrictNegTranspose_involutive :
    Function.Involutive (L.restrictNegTranspose hL) :=
  fun X ↦ Subtype.ext (by simp)

/-- Applying `X ↦ -Xᵀ` twice gives back `X`. -/
@[simp]
theorem restrictNegTranspose_restrictNegTranspose (X : L) :
    L.restrictNegTranspose hL (L.restrictNegTranspose hL X) = X :=
  L.restrictNegTranspose_involutive hL X

/-- The inverse of `X ↦ -Xᵀ` is itself. -/
@[simp]
theorem restrictNegTranspose_symm :
    (L.restrictNegTranspose hL).symm = L.restrictNegTranspose hL :=
  LieEquiv.ext fun X ↦ (L.restrictNegTranspose hL).symm_apply_eq.mpr
    (L.restrictNegTranspose_involutive hL X).symm

/-- Fixed vectors of `restrictNegTranspose` are the skew-symmetric matrices in `L`. -/
@[simp]
theorem restrictNegTranspose_eq_self_iff (X : L) :
    L.restrictNegTranspose hL X = X ↔ (X : Matrix n n R)ᵀ = -(X : Matrix n n R) := by
  rw [← Subtype.coe_inj, coe_restrictNegTranspose_apply, neg_eq_iff_eq_neg]

/-- Negated vectors of `restrictNegTranspose` are the symmetric matrices in `L`. -/
@[simp]
theorem restrictNegTranspose_eq_neg_iff (X : L) :
    L.restrictNegTranspose hL X = -X ↔ (X : Matrix n n R)ᵀ = (X : Matrix n n R) := by
  rw [← Subtype.coe_inj, coe_restrictNegTranspose_apply, NegMemClass.coe_neg, neg_inj]

end LieSubalgebra
