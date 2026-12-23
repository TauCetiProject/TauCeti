/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import TauCeti.Algebra.Lie.Subalgebra.Automorphism

/-!
# Negative conjugate transpose on the matrix Lie algebra

Negative conjugate transpose `X ↦ -Xᴴ` preserves the commutator bracket over any star ring `R`
(not necessarily commutative) and is its own inverse, giving an `S`-Lie algebra automorphism
`TauCeti.negConjTransposeLieEquiv n S R` of `Matrix n n R` whenever `R` is a star `S`-algebra
over a commutative ring `S` with trivial star. It restricts to every `S`-Lie subalgebra closed
under conjugate transpose (`LieSubalgebra.restrictNegConjTranspose`). This is the star-ring
counterpart of `TauCeti.negTransposeLieEquiv`, and the candidate Cartan involution of matrix Lie
algebras in `TauCeti.Algebra.Lie.CartanInvolution.Matrix`.

## Main definitions

* `TauCeti.negConjTransposeLieEquiv`: negative conjugate transpose `X ↦ -Xᴴ` as an `S`-Lie
  algebra automorphism of `Matrix n n R`.
* `LieSubalgebra.restrictNegConjTranspose`: its restriction to an `S`-Lie subalgebra of
  `Matrix n n R` closed under conjugate transpose.

## Main results

* `TauCeti.negConjTransposeLieEquiv_involutive` and `TauCeti.negConjTransposeLieEquiv_symm`:
  negative conjugate transpose is an involution, equal to its own inverse.
* `LieSubalgebra.restrictNegConjTranspose_involutive`,
  `LieSubalgebra.restrictNegConjTranspose_symm`,
  `LieSubalgebra.restrictNegConjTranspose_eq_self_iff`, and
  `LieSubalgebra.restrictNegConjTranspose_eq_neg_iff`: the restriction is an involution whose
  fixed and negated vectors are the skew-Hermitian and Hermitian matrices in `L`.
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable (n S R : Type*) [Fintype n] [DecidableEq n] [CommRing S] [Star S] [TrivialStar S]
  [Ring R] [StarRing R] [Algebra S R] [StarModule S R]

/-- Negative conjugate transpose `X ↦ -Xᴴ` as an `S`-Lie algebra automorphism of
`Matrix n n R`. -/
def negConjTransposeLieEquiv : Matrix n n R ≃ₗ⁅S⁆ Matrix n n R where
  toFun X := -Xᴴ
  invFun X := -Xᴴ
  left_inv X := by simp
  right_inv X := by simp
  map_add' X Y := by simp [add_comm]
  map_smul' s X := by simp
  map_lie' {X Y} := by simp [Ring.lie_def]

variable {n S R} in
/-- The matrix value of negative conjugate transpose. -/
@[simp]
theorem negConjTransposeLieEquiv_apply (X : Matrix n n R) :
    negConjTransposeLieEquiv n S R X = -Xᴴ :=
  (rfl)

/-- Negative conjugate transpose is an involution. -/
theorem negConjTransposeLieEquiv_involutive :
    Function.Involutive (negConjTransposeLieEquiv n S R) :=
  fun X ↦ by simp

/-- Negative conjugate transpose is its own inverse. -/
@[simp]
theorem negConjTransposeLieEquiv_symm :
    (negConjTransposeLieEquiv n S R).symm = negConjTransposeLieEquiv n S R :=
  (rfl)

end TauCeti

namespace LieSubalgebra

open TauCeti

variable {n S R : Type*} [Fintype n] [DecidableEq n] [CommRing S] [Star S] [TrivialStar S]
  [Ring R] [StarRing R] [Algebra S R] [StarModule S R]
  (L : LieSubalgebra S (Matrix n n R)) (hL : ∀ X ∈ L, Xᴴ ∈ L)

/-- Negative conjugate transpose `X ↦ -Xᴴ` restricted to an `S`-Lie subalgebra `L` of `𝔤𝔩_n(R)`
closed under conjugate transpose. -/
def restrictNegConjTranspose : L ≃ₗ⁅S⁆ L :=
  (negConjTransposeLieEquiv n S R).ofSubalgebras L L
    (map_eq_self_of_involutive _ (negConjTransposeLieEquiv_involutive n S R) fun X hX ↦ by
      simpa using L.neg_mem (hL X hX))

/-- The matrix value of `restrictNegConjTranspose` is negative conjugate transpose. -/
@[simp]
theorem coe_restrictNegConjTranspose_apply (X : L) :
    (L.restrictNegConjTranspose hL X : Matrix n n R) = -(X : Matrix n n R)ᴴ := by
  simp [restrictNegConjTranspose]

/-- `X ↦ -Xᴴ` is an involution. -/
theorem restrictNegConjTranspose_involutive :
    Function.Involutive (L.restrictNegConjTranspose hL) :=
  fun X ↦ Subtype.ext (by simp)

/-- Applying `X ↦ -Xᴴ` twice gives back `X`. -/
@[simp]
theorem restrictNegConjTranspose_restrictNegConjTranspose (X : L) :
    L.restrictNegConjTranspose hL (L.restrictNegConjTranspose hL X) = X :=
  L.restrictNegConjTranspose_involutive hL X

/-- The inverse of `X ↦ -Xᴴ` is itself. -/
@[simp]
theorem restrictNegConjTranspose_symm :
    (L.restrictNegConjTranspose hL).symm = L.restrictNegConjTranspose hL :=
  LieEquiv.ext fun X ↦ (L.restrictNegConjTranspose hL).symm_apply_eq.mpr
    (L.restrictNegConjTranspose_involutive hL X).symm

/-- Fixed vectors of `restrictNegConjTranspose` are the skew-Hermitian matrices in `L`. -/
@[simp]
theorem restrictNegConjTranspose_eq_self_iff (X : L) :
    L.restrictNegConjTranspose hL X = X ↔ (X : Matrix n n R)ᴴ = -(X : Matrix n n R) := by
  rw [← Subtype.coe_inj, coe_restrictNegConjTranspose_apply, neg_eq_iff_eq_neg]

/-- Negated vectors of `restrictNegConjTranspose` are the Hermitian matrices in `L`. -/
@[simp]
theorem restrictNegConjTranspose_eq_neg_iff (X : L) :
    L.restrictNegConjTranspose hL X = -X ↔ (X : Matrix n n R)ᴴ = (X : Matrix n n R) := by
  rw [← Subtype.coe_inj, coe_restrictNegConjTranspose_apply, NegMemClass.coe_neg, neg_inj]

end LieSubalgebra
