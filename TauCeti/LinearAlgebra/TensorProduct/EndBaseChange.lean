/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic

/-!
# Injectivity of endomorphisms after scalar extension

Extension of scalars along a flat algebra preserves injectivity of endomorphisms.

## Main results

* `Module.End.injective_baseChange_of_injective`: an injective endomorphism remains injective
  after extension of scalars along a flat algebra.
-/

public section

namespace Module.End

/-- Scalar extension along a flat algebra preserves injectivity of an endomorphism. -/
theorem injective_baseChange_of_injective
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (A : Type*) [CommRing A] [Algebra R A] [Module.Flat R A]
    (f : Module.End R V) (hf : Function.Injective f) :
    Function.Injective (baseChangeHom R A V f) := by
  -- `baseChangeHom` packages the underlying tensor map as an algebra homomorphism.
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) f hf

end Module.End
