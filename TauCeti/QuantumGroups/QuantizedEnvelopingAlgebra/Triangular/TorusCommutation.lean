/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic

/-!
# Moving the torus past the negative half

The rule for moving `K_y` past an element of the negative half of a quantized enveloping algebra.
It is the image under the Chevalley involution of the rule for the positive half,
`TauCeti.QuantizedEnvelopingAlgebra.k_mul_positiveHalf`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.k_mul_negativeHalf`: `K_y x(F) = x'(F) K_y`, where `x'` is
  `x` with each generator `θᵢ` rescaled by `q^(-⟨αᵢ, y⟩)`.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

/-- Moving `K_y` from left to right past an element of the negative half rescales each generator
`θᵢ` by `q^(-⟨αᵢ, y⟩)`. -/
theorem k_mul_negativeHalf (y : Y) (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    k D q y * negativeHalf D q x =
      negativeHalf D q (halfScale _ (cartanBraiding_symm D q) (torusScale D q y) x) *
        k D q y := by
  have h := congrArg (chevalleyInvolution D q) (k_mul_positiveHalf_mul_k_neg D q (-y) x)
  simp only [map_mul, chevalleyInvolution_k, chevalleyInvolution_positiveHalf, neg_neg] at h
  rw [show torusScale D q y = fun i => q ^ D.pairing (D.root i) (-y) from
    funext fun i => by rw [torusScale_apply, map_neg], ← h, mul_assoc _ (k D q (-y)), k_neg_mul_k,
    mul_one]

end TauCeti.QuantizedEnvelopingAlgebra
