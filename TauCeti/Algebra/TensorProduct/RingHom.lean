/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Tensor products of semilinear ring homomorphisms

Let `σ : R → R'` be a homomorphism of commutative semirings, let `A` and `B` be `R`-algebras and
`A'` and `B'` be `R'`-algebras. Ring homomorphisms `f : A → A'` and `g : B → B'` that are `σ` on
scalars induce a ring homomorphism `f ⊗ g : A ⊗[R] B → A' ⊗[R'] B'`. Mathlib's
`Algebra.TensorProduct.mapRingHom` is the case of commutative algebras, and
`Algebra.TensorProduct.map` the case of `σ = id`.

## Main definitions

* `Algebra.TensorProduct.semilinearMapRingHom`: the ring homomorphism `f ⊗ g`.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R R' A A' B B' : Type*} [CommSemiring R] [CommSemiring R'] {σ : R →+* R'}
  [Semiring A] [Algebra R A] [Semiring A'] [Algebra R' A']
  [Semiring B] [Algebra R B] [Semiring B'] [Algebra R' B']
  (f : A →+* A') (g : B →+* B')
  (hf : ∀ r, f (algebraMap R A r) = algebraMap R' A' (σ r))
  (hg : ∀ r, g (algebraMap R B r) = algebraMap R' B' (σ r))

/-- The ring homomorphism `f ⊗ g : A ⊗[R] B → A' ⊗[R'] B'`, for ring homomorphisms `f : A → A'` and
`g : B → B'` that are `σ : R → R'` on scalars. -/
noncomputable def semilinearMapRingHom : A ⊗[R] B →+* A' ⊗[R'] B' :=
  liftRingHomOfCommute (includeLeftRingHom.comp f) (includeRightRingHom.comp g)
    (RingHom.ext fun r => by simp [hf, hg, tmul_one_eq_one_tmul])
    fun a b => by simpa using (Commute.one_right (f a)).tmul (Commute.one_left (g b))

/-- `(f ⊗ g) (a ⊗ b) = f a ⊗ g b`. -/
@[simp]
theorem semilinearMapRingHom_tmul (a : A) (b : B) :
    semilinearMapRingHom f g hf hg (a ⊗ₜ[R] b) = f a ⊗ₜ[R'] g b := by
  simp [semilinearMapRingHom]

end Algebra.TensorProduct
