/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite families of vectors lie in a finite-dimensional subspace

Two finite families in a vector space over a division ring, of any dimension, have values in a
common finite-dimensional subspace (`TauCeti.exists_finiteDimensional_lift`). A statement on
finitely many vectors can so be reduced to a space of finite dimension. For the statement on one
family take the second one empty.
-/

public section

namespace TauCeti

/-- Two finite families of vectors lift to a common finite-dimensional subspace. -/
theorem exists_finiteDimensional_lift {K V ι κ : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Finite ι] [Finite κ] (x : ι → V) (v : κ → V) :
    ∃ (W : Submodule K V) (_ : FiniteDimensional K W) (x' : ι → W) (v' : κ → W),
      (∀ i, (x' i : V) = x i) ∧ ∀ j, (v' j : V) = v j :=
  ⟨.span K (Set.range x ∪ Set.range v),
    .span_of_finite K ((Set.finite_range x).union (Set.finite_range v)),
    fun i ↦ ⟨x i, Submodule.subset_span (.inl ⟨i, rfl⟩)⟩,
    fun j ↦ ⟨v j, Submodule.subset_span (.inr ⟨j, rfl⟩)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end TauCeti
