/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Components of invertible matrices over a base change

Let `A` and `Ω` be commutative algebras over a commutative ring `R`. A homomorphism `φ : A → Ω` of
`R`-algebras extends to the homomorphism `Ω ⊗[R] A → Ω`, `x ⊗ a ↦ x φ(a)`, of `Ω`-algebras.
Applying it to the entries of an invertible matrix over `Ω ⊗[R] A` gives an invertible matrix over
`Ω`, the component at `φ`. If `Ω ⊗[R] A` is the product of copies of `Ω` indexed by the
homomorphisms `φ`, then the components are the factors of the matrix.

## Main definitions

* `AlgHom.embeddingComponent φ`: the component at `φ : A →ₐ[R] Ω` of an invertible matrix over
  `Ω ⊗[R] A`.

## Main results

* `AlgHom.coe_embeddingComponent`: the entries of the component at `φ`.
* `AlgHom.embeddingComponent_scalar`: the component at `φ` of a scalar matrix with entry in `Ω` is
  the same scalar matrix.
-/

public section

noncomputable section

open Algebra.TensorProduct (liftEquivRight)
open Matrix
open scoped TensorProduct

namespace AlgHom

variable {m : Type*} [Fintype m] [DecidableEq m] {R A Ω : Type*} [CommRing R] [CommRing A]
  [Algebra R A] [CommRing Ω] [Algebra R Ω]

/-- **The component at a homomorphism** `φ : A → Ω` of `R`-algebras of an invertible matrix over
`Ω ⊗[R] A`: the matrix over `Ω` obtained by applying `x ⊗ a ↦ x φ(a)` to the entries. -/
def embeddingComponent (φ : A →ₐ[R] Ω) : GL m (Ω ⊗[R] A) →* GL m Ω :=
  GeneralLinearGroup.map (liftEquivRight R Ω A Ω φ : Ω ⊗[R] A →+* Ω)

/-- The entries of the component at `φ`. -/
@[simp]
theorem coe_embeddingComponent (φ : A →ₐ[R] Ω) (g : GL m (Ω ⊗[R] A)) :
    (φ.embeddingComponent g : Matrix m m Ω) =
      (g : Matrix m m (Ω ⊗[R] A)).map (liftEquivRight R Ω A Ω φ) :=
  (rfl)

/-- The component at `φ` of a scalar matrix with entry in `Ω` is the same scalar matrix. -/
@[simp]
theorem embeddingComponent_scalar (φ : A →ₐ[R] Ω) (r : Ωˣ) :
    φ.embeddingComponent (GeneralLinearGroup.scalar m (Units.map (algebraMap Ω (Ω ⊗[R] A)) r)) =
      GeneralLinearGroup.scalar m r := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [scalar_apply, Algebra.TensorProduct.liftEquivRight_apply]
  · simp [scalar_apply, hij]

end AlgHom
