/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.OreExtension.Basic

/-!
# Skew derivations on a tensor product of algebras

Let `σ` be an endomorphism of a `k`-algebra `R` and let `δ` be a `σ`-derivation of `R`. For every
`k`-algebra `A`, the map `δ ⊗ 1` satisfies the skew Leibniz rule for `σ ⊗ 1` on `R ⊗ A`.

## Main results

* `TauCeti.SigmaDerivation.rTensor_mul`: the skew Leibniz rule for `δ ⊗ 1`.
-/

public section

open scoped TensorProduct

namespace TauCeti.SigmaDerivation

variable {k R A : Type*} [CommSemiring k] [Semiring R] [Algebra k R] [Semiring A] [Algebra k A]
  {σ : R →ₐ[k] R}

/-- **The skew Leibniz rule for `δ ⊗ 1`** on the algebra `R ⊗ A`. -/
theorem rTensor_mul (δ : SigmaDerivation σ) (s t : R ⊗[k] A) :
    δ.toLinearMap.rTensor A (s * t) =
      σ.toLinearMap.rTensor A s * δ.toLinearMap.rTensor A t + δ.toLinearMap.rTensor A s * t := by
  induction s with
  | add s s' hs hs' => simp only [add_mul, map_add, hs, hs', add_add_add_comm]
  | tmul a b =>
    induction t with
    | add t t' ht ht' => simp only [mul_add, map_add, ht, ht', add_add_add_comm]
    | tmul a' b' => simp [leibniz, TensorProduct.add_tmul]

end TauCeti.SigmaDerivation
