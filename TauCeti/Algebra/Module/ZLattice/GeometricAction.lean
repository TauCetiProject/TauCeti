/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Topology.Algebra.GroupAction.Geometric
import TauCeti.Topology.Algebra.Module.CompactQuotient

/-!
# Geometric translation actions of lattices

A discrete additive subgroup of a finite-dimensional real normed space acts geometrically
by translations exactly when it spans the space over the reals. This includes the standard
integer lattice acting on real coordinate space in every finite dimension.
-/

public section

open TauCeti

/-- A discrete integer submodule of a finite-dimensional real normed space acts
geometrically by translations exactly when it is a full lattice. -/
theorem Submodule.isGeometricAddAction_iff_isZLattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] :
    IsGeometricAddAction L E ↔ IsZLattice ℝ L := by
  have : IsIsometricVAdd L E := ⟨fun l ↦ by
    simpa only [Submodule.vadd_def] using isometry_vadd E (l : E)⟩
  constructor
  · intro h
    -- Transfer compactness of the orbit space to the additive quotient.
    have := (isGeometricAddAction_iff_compactSpace_orbitRelQuotient.mp h).2
    have : CompactSpace (E ⧸ L.toAddSubgroup) :=
      L.orbitRelQuotientContinuousAddEquiv.surjective.compactSpace
        (map_continuous L.orbitRelQuotientContinuousAddEquiv)
    exact ⟨AddSubgroup.span_eq_top_of_compactSpace_quotient (𝕜 := ℝ) L.toAddSubgroup⟩
  · intro h
    exact isGeometricAddAction_iff_compactSpace_orbitRelQuotient.mpr
      ⟨inferInstance, inferInstance⟩
