/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Evaluating composites of semimodule morphisms on tensor products and the tensor unit

A composite of morphisms out of the monoidal product `M ⊗ N` of semimodules, or out of the monoidal
unit, is evaluated at an element of `M ⊗[R] N`, or at a scalar, by applying the two morphisms in
turn.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace SemimoduleCat.MonoidalCategory

variable {R : Type u} [CommSemiring R]

/-- A composite out of a monoidal product `M ⊗ N` is evaluated at an element of `M ⊗[R] N` by
applying the two morphisms in turn. This is `SemimoduleCat.comp_apply` for such an element. That
lemma asks for an element of the object `M ⊗ N`, which rewriting does not identify with
`M ⊗[R] N`, so it does not apply to `x ⊗ₜ y`. -/
theorem comp_apply_tensor {M N P Q : SemimoduleCat.{u} R} (f : M ⊗ N ⟶ P) (g : P ⟶ Q)
    (t : M ⊗[R] N) : (f ≫ g) t = g (f t) :=
  SemimoduleCat.comp_apply f g t

/-- A composite out of the monoidal unit is evaluated at a scalar by applying the two morphisms in
turn. This is `SemimoduleCat.comp_apply` for a scalar. That lemma asks for an element of the object
`𝟙_ (SemimoduleCat R)`, which rewriting does not identify with `R`. -/
theorem comp_apply_tensorUnit {P Q : SemimoduleCat.{u} R} (f : 𝟙_ (SemimoduleCat.{u} R) ⟶ P)
    (g : P ⟶ Q) (r : R) : (f ≫ g) r = g (f r) :=
  SemimoduleCat.comp_apply f g r

end SemimoduleCat.MonoidalCategory
