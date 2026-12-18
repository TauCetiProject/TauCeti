/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange

/-!
# Extension of scalars in stages

For a tower of commutative rings `R → S → T` and a representation `ρ` over `R`, extending the
scalars of `ρ` first to `S` and then to `T` gives the same representation as extending them to
`T` directly. The underlying identification `T ⊗[S] (S ⊗[R] V) ≃ T ⊗[R] V` is Mathlib's
`TensorProduct.AlgebraTensorModule.cancelBaseChange`; this file shows that it intertwines the two
actions. It is how a statement about the fibres of a base-changed family, at the closed points
of the new coefficient ring, is read off the fibres of the original family.

## Main definitions

* `Representation.baseChangeTransEquiv`: the equivalence between `T ⊗[S] (S ⊗[R] ρ)` and
  `T ⊗[R] ρ`.
-/

public section

open TensorProduct

namespace Representation

variable {R S T G V : Type*} [CommSemiring R] [CommSemiring S] [Semiring T] [Algebra R S]
  [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Monoid G] [AddCommMonoid V] [Module R V]

variable (S T) in
/-- **Extension of scalars in stages.** For a tower `R → S → T`, extending the scalars of `ρ` to
`S` and then to `T` is equivalent to extending them to `T` directly, through
`T ⊗[S] (S ⊗[R] V) ≃ T ⊗[R] V`, `t ⊗ (s ⊗ v) ↦ (s • t) ⊗ v`. -/
noncomputable def baseChangeTransEquiv (ρ : Representation R G V) :
    (baseChange T (baseChange S ρ)).Equiv (baseChange T ρ) :=
  .mk (AlgebraTensorModule.cancelBaseChange R S T T V) fun g ↦ by
    ext
    simp

/-- The identification of `Representation.baseChangeTransEquiv` on pure tensors. -/
@[simp]
theorem baseChangeTransEquiv_tmul (ρ : Representation R G V) (t : T) (s : S) (v : V) :
    baseChangeTransEquiv S T ρ (t ⊗ₜ (s ⊗ₜ v)) = (s • t) ⊗ₜ v :=
  AlgebraTensorModule.cancelBaseChange_tmul R S T (m := t) (n := v) (a := s)

/-- The inverse of `Representation.baseChangeTransEquiv` on pure tensors. -/
@[simp]
theorem baseChangeTransEquiv_symm_tmul (ρ : Representation R G V) (t : T) (v : V) :
    (baseChangeTransEquiv S T ρ).symm (t ⊗ₜ v) = t ⊗ₜ (1 ⊗ₜ v) :=
  AlgebraTensorModule.cancelBaseChange_symm_tmul R S T (m := t) (n := v)

end Representation
