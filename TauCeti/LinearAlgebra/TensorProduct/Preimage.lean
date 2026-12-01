/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Preimages of submodules under flat base change

A submodule preimage is the kernel of the composite with the quotient map. Exactness of flat
base change and right exactness of tensor products identify its scalar extension with the
preimage of the extended submodule.
-/

public section

namespace Submodule

open LinearMap Module

/-- Flat base change commutes with the preimage of a submodule under a linear map. -/
@[simp]
theorem baseChange_comap {R S M N : Type*} [CommRing R] [Ring S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Flat R S]
    (Q : Submodule R N) (f : M →ₗ[R] N) :
    (Q.comap f).baseChange S = (Q.baseChange S).comap (f.baseChange S) := by
  have hQ : ker (Q.mkQ.baseChange S) = Q.baseChange S := by
    rw [ker_baseChange_of_surjective S _ Q.mkQ_surjective, ker_mkQ]
  rw [← hQ, ← ker_comp, ← baseChange_comp, ker_baseChange_of_flat, ker_comp, ker_mkQ]

end Submodule
