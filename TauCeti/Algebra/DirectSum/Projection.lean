/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.DirectSum.BaseChange

/-!
# Scalar extension of the projections to homogeneous pieces

Let `M` be an `R`-module with a direct sum decomposition into submodules `ℳ i`, and let `S` be a
commutative `R`-algebra. Mathlib's `DirectSum.Decomposition.baseChange` decomposes `S ⊗[R] M` into
the scalar extensions of the `ℳ i`, without a flatness assumption. The projection of `S ⊗[R] M` to
the piece of degree `i`, as an endomorphism, is the scalar extension of the projection of `M` to
`ℳ i` (`TauCeti.homogeneousComponent_baseChange`).
-/

public section

namespace TauCeti

/-- The scalar extension of the projection to the piece of degree `i` is the projection to the
scalar extension of that piece. -/
theorem homogeneousComponent_baseChange {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [DecidableEq ι] (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (S : Type*) [CommSemiring S] [Algebra R S] (i : ι) :
    homogeneousComponent (fun i ↦ (ℳ i).baseChange S) i =
      (homogeneousComponent ℳ i).baseChange S := by
  ext x
  simp

end TauCeti
