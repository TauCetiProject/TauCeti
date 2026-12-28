/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.Int
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Amenable
public import TauCeti.RepresentationTheory.Continuous.Unitary.WeakContainment.Compact

/-!
# Weak containment: checks

Checks for `ContRepresentation.WeaklyContainedIn`.

* The trivial representation of the infinite cyclic group is weakly contained in the regular
  representation on `ℓ²(ℤ)`, although the regular representation has no nonzero invariant vector. So
  weak containment is weaker than containment.
* For a finite group, an irreducible unitary representation is weakly contained in a unitary
  representation exactly when it has a nonzero intertwining map to it.
* A representation on the zero space does not weakly contain the trivial representation, although
  it is weakly contained in every representation.
-/

public section

open MeasureTheory

namespace TauCeti.WeakContainmentChecks

open ContRepresentation

variable [MeasurableSpace (Multiplicative ℤ)] [MeasurableSingletonClass (Multiplicative ℤ)]
  [MeasurableMul (Multiplicative ℤ)]

/-- The trivial representation of the infinite cyclic group is weakly contained in the regular
representation on `ℓ²(ℤ)`. -/
example : (trivial ℂ (Multiplicative ℤ) ℂ).WeaklyContainedIn
    ((Measure.count : Measure (Multiplicative ℤ)).leftRegular ℂ ℂ 2) :=
  (Measure.amenable_iff_hasAlmostInvariantVectors_count_leftRegular.1
    inferInstance).trivial_weaklyContainedIn

/-- The regular representation of the infinite cyclic group has no nonzero invariant vector. -/
example : ((Measure.count : Measure (Multiplicative ℤ)).leftRegular ℂ ℂ 2).invariants = ⊥ := by
  simp

section Finite

variable {G V W : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [CompleteSpace W]

/-- An irreducible unitary representation of a finite group is weakly contained in a unitary
representation `τ` exactly when it has a nonzero intertwining map to `τ`. -/
example {σ : ContRepresentation ℂ G V} {τ : ContRepresentation ℂ G W}
    (hirr : σ.IsTopologicallyIrreducible) (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) :
    σ.WeaklyContainedIn τ ↔ ∃ T : ContIntertwiningMap σ τ, T ≠ 0 :=
  hirr.weaklyContainedIn_iff_exists_ne_zero hσ hτ fun _ ↦ continuous_of_discreteTopology

end Finite

variable {G V W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Subsingleton V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The zero representation is weakly contained in every representation. -/
example (σ : ContRepresentation ℂ G V) (τ : ContRepresentation ℂ G W) : σ.WeaklyContainedIn τ :=
  weaklyContainedIn_of_subsingleton σ τ

/-- The trivial representation is not weakly contained in the zero representation. -/
example (σ : ContRepresentation ℂ G V) : ¬(trivial ℂ G ℂ).WeaklyContainedIn σ := fun h ↦
  not_subsingleton_iff_nontrivial.2 h.nontrivial inferInstance

end TauCeti.WeakContainmentChecks
