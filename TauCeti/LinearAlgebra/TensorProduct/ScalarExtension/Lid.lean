/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Left cancellation of a scalar extension against the base ring

For a commutative `R`-algebra `B` and a `B`-module `M`, the left cancellation
`TensorProduct.cancelBaseChangeLeft : (B ⊗[R] P) ⊗[B] M ≃ P ⊗[R] M` with `P = R` is compatible
with cancelling `R`: identifying `R ⊗[R] M` with `M`, it agrees with identifying `B ⊗[R] R` with
`B` and then `B ⊗[B] M` with `M`.

## Main results

* `TensorProduct.lid_cancelBaseChangeLeft`: cancelling `R` from `B ⊗[R] R` before or after
  `cancelBaseChangeLeft` gives the same vector of `M`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R B M : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [AddCommMonoid M]
  [Module R M] [Module B M] [IsScalarTower R B M]

/-- Cancelling `R` from `B ⊗[R] R` before or after the comparison
`(B ⊗[R] R) ⊗[B] M ≃ R ⊗[R] M` (`TensorProduct.cancelBaseChangeLeft`) gives the same vector
of `M`. -/
theorem lid_cancelBaseChangeLeft (z : (B ⊗[R] R) ⊗[B] M) :
    TensorProduct.lid R M (cancelBaseChangeLeft R B R M z) =
      TensorProduct.lid B M
        (LinearMap.rTensor M (Algebra.TensorProduct.rid R B B).toAlgHom.toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul y m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [TensorProduct.add_tmul, map_add, hy, hy']
    | tmul b r => simp

end TensorProduct
