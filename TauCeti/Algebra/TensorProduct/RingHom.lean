/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.Algebra.Hom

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

private theorem map_toSemilinearMapOfAlgebra_tmul (a : A) (b : B) :
    _root_.TensorProduct.map (f.toSemilinearMapOfAlgebra hf) (g.toSemilinearMapOfAlgebra hg)
      (a ⊗ₜ[R] b) = f a ⊗ₜ[R'] g b := by
  rw [_root_.TensorProduct.map_tmul, RingHom.toSemilinearMapOfAlgebra_apply,
    RingHom.toSemilinearMapOfAlgebra_apply]

/-- The ring homomorphism `f ⊗ g : A ⊗[R] B → A' ⊗[R'] B'`, for ring homomorphisms `f : A → A'` and
`g : B → B'` that are `σ : R → R'` on scalars. -/
noncomputable def semilinearMapRingHom : A ⊗[R] B →+* A' ⊗[R'] B' where
  toFun := _root_.TensorProduct.map (f.toSemilinearMapOfAlgebra hf) (g.toSemilinearMapOfAlgebra hg)
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    rw [one_def, map_toSemilinearMapOfAlgebra_tmul, map_one, map_one, one_def]
  map_mul' x y := by
    induction x using _root_.TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
    | tmul a b =>
      induction y using _root_.TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
      | tmul a' b' =>
        simp only [tmul_mul_tmul, map_toSemilinearMapOfAlgebra_tmul, map_mul]

/-- `(f ⊗ g) (a ⊗ b) = f a ⊗ g b`. -/
@[simp]
theorem semilinearMapRingHom_tmul (a : A) (b : B) :
    semilinearMapRingHom f g hf hg (a ⊗ₜ[R] b) = f a ⊗ₜ[R'] g b :=
  map_toSemilinearMapOfAlgebra_tmul f g hf hg a b

end Algebra.TensorProduct
