/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Hom

/-!
# Comodules which are indecomposable under their endomorphisms

Let `C` be a coalgebra over a commutative semiring `R`. A `C`-comodule `V` is *indecomposable under
its endomorphisms* if it is not the direct sum of two nonzero `R`-submodules which are stable under
all comodule endomorphisms of `V`. The condition is stronger if `V` has fewer endomorphisms. It
differs from indecomposability in the usual sense, which is about direct sums of subcomodules.

## Main definitions

* `TauCeti.Comodule.IsEndIndecomposable`: indecomposability under all endomorphisms.
-/

public section

namespace TauCeti.Comodule

/-- A comodule `V` is **indecomposable under its endomorphisms** if it is not the direct sum of two
nonzero submodules, not necessarily subcomodules, which are stable under all comodule endomorphisms
of `V`. The zero comodule has this property. -/
def IsEndIndecomposable (R C V : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid V] [Module R V] [Comodule R C V] : Prop :=
  ∀ W W' : Submodule R V, IsCompl W W' →
    (∀ f : Comodule.Hom R C V V, W ≤ W.comap f.toLinearMap) →
    (∀ f : Comodule.Hom R C V V, W' ≤ W'.comap f.toLinearMap) → W = ⊥ ∨ W = ⊤

variable {R C V : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- The definition of `TauCeti.Comodule.IsEndIndecomposable`. -/
theorem isEndIndecomposable_iff : IsEndIndecomposable R C V ↔
    ∀ W W' : Submodule R V, IsCompl W W' →
      (∀ f : Comodule.Hom R C V V, W ≤ W.comap f.toLinearMap) →
      (∀ f : Comodule.Hom R C V V, W' ≤ W'.comap f.toLinearMap) → W = ⊥ ∨ W = ⊤ :=
  .rfl

end TauCeti.Comodule
