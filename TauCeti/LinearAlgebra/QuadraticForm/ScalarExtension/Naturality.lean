/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension

/-!
# Naturality of the scalar extension of a quadratic form

For a quadratic form `Q` on a module `M` over a commutative ring `R` and a homomorphism
`φ : A →ₐ[R] B` of commutative `R`-algebras, the map `A ⊗[R] M → B ⊗[R] M` induced by `φ` carries
the values of `Q_A` to those of `Q_B` (`QuadraticForm.scalarExtension_rTensor`). Nothing is assumed
of `M`.
-/

public section

open TensorProduct

namespace QuadraticForm

variable {R A B M : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M]

/-- **Scalar extension of quadratic forms is natural in the algebra**: `Q_B` at the image of `x`
along `φ : A →ₐ[R] B` is the image of `Q_A x`. -/
theorem scalarExtension_rTensor (Q : QuadraticForm R M) (φ : A →ₐ[R] B) (x : A ⊗[R] M) :
    Q.scalarExtension B (φ.toLinearMap.rTensor M x) = φ (Q.scalarExtension A x) := by
  algebraize [φ.toRingHom]
  have h : cancelScalarExtension A B Q (1 ⊗ₜ x) = φ.toLinearMap.rTensor M x := by
    induction x with
    | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
    | tmul a m =>
      rw [cancelScalarExtension_tmul, LinearMap.rTensor_tmul, Algebra.smul_def, mul_one]
      -- the algebra structure of `B` over `A` is by definition the one given by `φ`
      rfl
  rw [← h, QuadraticMap.IsometryEquiv.map_app, scalarExtension_one_tmul]
  -- again by definition of the algebra structure
  rfl

end QuadraticForm
