/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate

/-!
# The adjugate transpose on the general linear group

The adjugate reverses products, `adj(g h) = adj(h) adj(g)` (`Matrix.adjugate_mul_distrib`), and so
does the transpose. Their composite `g ↦ adj(g)ᵀ` therefore preserves products: it is a group
endomorphism of `GL n R` over every commutative ring `R`
(`Matrix.GeneralLinearGroup.adjugateTranspose`). Since `adj(g) = det(g) g⁻¹`, it sends `g` to
`det(g) (g⁻¹)ᵀ`. In size two it sends `!![a, b; c, d]` to `!![d, -c; -b, a]`, and it is an
involution (`Matrix.GeneralLinearGroup.adjugateTranspose_adjugateTranspose`), hence an
automorphism.

In size two this is the representation through which `GL₂(ℤ/Nℤ)` acts on full level-`N`
structures on elliptic curves: a frame `F = (P, Q)ᵀ`, read as the homomorphism
`φ : (ℤ/Nℤ)² → E` with `φ (1, 0) = P` and `φ (0, 1) = Q`, is sent to `φ ∘ adj(g)ᵀ`, the frame
`adj(g) F = (dP - bQ, -cP + aQ)ᵀ`, and `(F · g) · h = F · (g h)` because the adjugate transpose
is multiplicative.

## Main definitions

* `Matrix.GeneralLinearGroup.adjugateTranspose`: the group endomorphism `g ↦ adj(g)ᵀ` of `GL n R`.

## Main results

* `Matrix.GeneralLinearGroup.coe_adjugateTranspose`: the matrix of `adjugateTranspose g` is
  `adj(g)ᵀ`.
* `Matrix.GeneralLinearGroup.adjugateTranspose_adjugateTranspose`: in size two the adjugate
  transpose is an involution.
-/

public section

namespace Matrix

namespace GeneralLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]

/-- **The adjugate transpose** `g ↦ adj(g)ᵀ`, a group endomorphism of `GL n R`. The adjugate and
the transpose both reverse products, so their composite preserves them:
`adj(g h)ᵀ = (adj(h) adj(g))ᵀ = adj(g)ᵀ adj(h)ᵀ`. As `adj(g) = det(g) g⁻¹`
(`Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv`), it sends `g` to `det(g) (g⁻¹)ᵀ`; in size
two it sends `!![a, b; c, d]` to `!![d, -c; -b, a]`. -/
def adjugateTranspose : GL n R →* GL n R where
  toFun g := (transposeMulEquiv n g.adjugate).unop
  map_one' := by simp
  map_mul' g h := by simp

/-- The matrix of `adjugateTranspose g` is the transpose of the adjugate of `g`. -/
@[simp]
theorem coe_adjugateTranspose (g : GL n R) :
    (adjugateTranspose g : Matrix n n R) = (adjugate (g : Matrix n n R))ᵀ := by
  simp [adjugateTranspose]

/-- **In size two the adjugate transpose is an involution**, since the adjugate commutes with the
transpose and is an involution in size two (`Matrix.GeneralLinearGroup.adjugate_adjugate`). -/
theorem adjugateTranspose_adjugateTranspose (h2 : Fintype.card n = 2) (g : GL n R) :
    adjugateTranspose (adjugateTranspose g) = g := by
  ext : 1
  simp [← adjugate_transpose, adjugate_adjugate _ (by omega : Fintype.card n ≠ 1), h2]

end GeneralLinearGroup

end Matrix
