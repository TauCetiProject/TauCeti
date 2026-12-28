/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Matrix.NegConjTranspose
public import TauCeti.Algebra.Lie.Matrix.NegTranspose
public import TauCeti.Algebra.Lie.Symplectic.Basic

/-!
# Negative transpose on the symplectic Lie algebra

The symplectic Lie algebra is stable under transpose. Restricting the matrix Lie
automorphism `TauCeti.negTransposeLieEquiv` via `LieSubalgebra.restrictNegTranspose` gives its
involution `X ↦ -Xᵀ`.
On symplectic Lie matrices it is conjugation by `J`, just as inverse transpose is
conjugation by `J` on the symplectic group. The fixed and negated vectors are
respectively the skew-symmetric and symmetric symplectic Lie matrices. Over any commutative star
ring with trivial star (in particular `ℝ`) it is the restriction
`LieSubalgebra.restrictNegConjTranspose` of negative conjugate transpose
(`LieAlgebra.Symplectic.restrictNegConjTranspose_sp`), so over `ℝ` it is an instance of the matrix
Cartan criterion of `TauCeti.Algebra.Lie.CartanInvolution.Matrix`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition.
-/

public section

namespace LieAlgebra.Symplectic

open Matrix

variable {l : Type*} [Fintype l] [DecidableEq l] {R : Type*} [CommRing R]

attribute [local instance 100] LieRing.ofAssociativeRing

variable (l R)

/-- The involutive Lie automorphism `X ↦ -Xᵀ` of the symplectic Lie algebra. -/
def cartanInvolution : sp l R ≃ₗ⁅R⁆ sp l R :=
  (sp l R).restrictNegTranspose fun _ ↦ transpose_mem_sp

variable {l R}

/-- The matrix value of the symplectic Lie involution is negative transpose. -/
@[simp]
theorem coe_cartanInvolution (X : sp l R) :
    (cartanInvolution l R X : Matrix (l ⊕ l) (l ⊕ l) R) = -(X : Matrix _ _ R)ᵀ :=
  (sp l R).coe_restrictNegTranspose_apply _ X

/-- The negative of the symplectic Lie involution is the transpose. -/
theorem neg_cartanInvolution (X : sp l R) :
    -cartanInvolution l R X = ⟨(X : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ, transpose_mem_sp X.property⟩ :=
  Subtype.ext <| by simp

/-- Applying the symplectic Lie involution twice gives the original vector. -/
@[simp]
theorem cartanInvolution_cartanInvolution (X : sp l R) :
    cartanInvolution l R (cartanInvolution l R X) = X :=
  LieSubalgebra.restrictNegTranspose_restrictNegTranspose _ _ X

/-- The symplectic Lie involution is its own inverse. -/
@[simp]
theorem cartanInvolution_symm : (cartanInvolution l R).symm = cartanInvolution l R :=
  LieSubalgebra.restrictNegTranspose_symm _ _

/-- Fixed vectors of the Lie involution are the skew-symmetric symplectic Lie matrices. -/
@[simp]
theorem cartanInvolution_eq_self_iff (X : sp l R) :
    cartanInvolution l R X = X ↔
      (X : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = -(X : Matrix (l ⊕ l) (l ⊕ l) R) :=
  (sp l R).restrictNegTranspose_eq_self_iff _ X

/-- Negated vectors of the Lie involution are the symmetric symplectic Lie matrices. -/
@[simp]
theorem cartanInvolution_eq_neg_iff (X : sp l R) :
    cartanInvolution l R X = -X ↔ (X : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = X :=
  (sp l R).restrictNegTranspose_eq_neg_iff _ X

/-- Over a commutative star ring with trivial star, `X ↦ -Xᴴ` on the symplectic Lie algebra is
`LieAlgebra.Symplectic.cartanInvolution`. -/
theorem restrictNegConjTranspose_sp [StarRing R] [TrivialStar R] :
    (sp l R).restrictNegConjTranspose (fun _ ↦ conjTranspose_mem_sp) = cartanInvolution l R :=
  LieEquiv.ext fun X ↦ Subtype.ext <| by
    rw [LieSubalgebra.coe_restrictNegConjTranspose_apply, coe_cartanInvolution,
      conjTranspose_eq_transpose_of_trivial]

end LieAlgebra.Symplectic
