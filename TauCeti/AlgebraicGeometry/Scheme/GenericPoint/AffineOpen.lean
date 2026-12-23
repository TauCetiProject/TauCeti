/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.DenseAffineCover
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.NoetherianSpace.ClosedPoints

/-!
# An affine open with finite complement on a scheme of dimension at most one

A scheme with finitely many irreducible components has an affine open subset containing the
generic point of every irreducible component
(`AlgebraicGeometry.Scheme.exists_isAffineOpen_mem_and_genericPoints_subset`). On a scheme whose
underlying space is Noetherian of dimension at most one, every point outside such an open is
closed, as it is not the generic point of an irreducible component, and so the complement is a
closed set of closed points, which is finite. This is the starting point for computing the
cohomology of a quasi-coherent sheaf on such a scheme from an affine open with finite complement.

## Main declarations

* `AlgebraicGeometry.Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints`: a scheme whose
  underlying space is Noetherian of dimension at most one has an affine open whose complement is a
  finite set of closed points.
-/

public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- **An affine open with finite complement.** A scheme whose underlying space is Noetherian of
dimension at most one has an affine open subset whose complement is a finite set of closed
points. -/
theorem exists_isAffineOpen_finite_compl_subset_closedPoints [NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1) :
    ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X)ᶜ.Finite ∧ (U : Set X)ᶜ ⊆ closedPoints X := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x⟩⟩
  · exact ⟨⊥, isAffineOpen_bot X, Set.toFinite _, fun y ↦ (IsEmpty.false y).elim⟩
  obtain ⟨U, hU, -, hgen⟩ := X.exists_isAffineOpen_mem_and_genericPoints_subset
    NoetherianSpace.finite_irreducibleComponents x
  have hcl : (U : Set X)ᶜ ⊆ closedPoints X := fun x hx ↦
    TauCeti.isClosed_singleton_of_topologicalKrullDim_le_one_of_notMem_genericPoints hX
      fun hgx ↦ hx (hgen hgx)
  exact ⟨U, hU, U.isOpen.isClosed_compl.finite_of_subset_closedPoints hcl, hcl⟩

end AlgebraicGeometry.Scheme
