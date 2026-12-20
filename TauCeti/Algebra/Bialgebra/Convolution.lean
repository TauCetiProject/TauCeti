/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# The convolution product of algebra morphisms and `productMap`

Let `C` be a bialgebra and let `A` be a commutative algebra. The convolution product of two algebra
morphisms `f` and `g` from `C` to `A` is `c ↦ ∑ f (c₁) * g (c₂)`. This file writes it as the
composite of the comultiplication with `Algebra.TensorProduct.productMap`, which is the map
`c ⊗ c' ↦ f (c) * g (c')`.

## Main results

* `AlgHom.ofConv_convMul`: the statement for the algebra morphisms.
* `AlgHom.ofConv_convMul_apply`: the statement for the values.
-/

public section

open Algebra.TensorProduct WithConv

namespace AlgHom

variable {R A C : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Semiring C]
  [Bialgebra R C]

/-- The convolution product of two algebra morphisms is `productMap` after the
comultiplication. -/
theorem ofConv_convMul (f g : WithConv (C →ₐ[R] A)) :
    (f * g).ofConv = (productMap f.ofConv g.ofConv).comp (Bialgebra.comulAlgHom R C) := by
  rw [convMul_def, ofConv_toConv, productMap_eq_comp_map, comp_assoc]

/-- The value of the convolution product of two algebra morphisms, with `productMap`. -/
theorem ofConv_convMul_apply (f g : WithConv (C →ₐ[R] A)) (c : C) :
    (f * g).ofConv c = productMap f.ofConv g.ofConv (Coalgebra.comul c) := by
  rw [ofConv_convMul, comp_apply, Bialgebra.comulAlgHom_apply]

end AlgHom
