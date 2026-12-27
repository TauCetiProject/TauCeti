/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Topology.Algebra.GroupAction.Geometric
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Geometric translation actions of lattices

A discrete additive subgroup of a finite-dimensional real normed space acts geometrically
by translations exactly when it spans the space over the reals. This includes the standard
integer lattice acting on real coordinate space in every finite dimension.
-/

public section

open TauCeti

/-- Translations by a discrete integer submodule form a geometric action exactly for a full
lattice. In the forward direction a compact set meeting every orbit maps onto the quotient
by the real span, which must therefore be zero. -/
theorem Submodule.isGeometricAddAction_iff_isZLattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] :
    IsGeometricAddAction L E ↔ IsZLattice ℝ L := by
  have : IsIsometricVAdd L E := ⟨fun l ↦ isometry_vadd E (l : E)⟩
  constructor
  · intro h
    obtain ⟨K, hK, hcover⟩ :=
      (isCocompactAddAction_def L E).mp (isGeometricAddAction_iff.mp h).2
    let V := Submodule.span ℝ (L : Set E)
    refine ⟨?_⟩
    by_contra hne
    have : Nontrivial (E ⧸ V) := Submodule.Quotient.nontrivial_iff.mpr hne
    have : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
    apply NormedSpace.unbounded_univ ℝ (E ⧸ V)
    refine (hK.image V.mkQ.continuous_of_finiteDimensional).isBounded.subset ?_
    intro y _
    obtain ⟨x, rfl⟩ := V.mkQ_surjective y
    obtain ⟨l, k, hk, rfl⟩ := hcover x
    refine ⟨k, hk, ?_⟩
    change V.mkQ k = V.mkQ ((l : E) + k)
    have hl : V.mkQ (l : E) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr
      (Submodule.subset_span l.property)
    rw [map_add, hl, zero_add]
  · intro h
    exact isGeometricAddAction_iff_compactSpace_orbitRelQuotient.mpr
      ⟨inferInstance, inferInstance⟩
