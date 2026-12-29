/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
public import TauCeti.Topology.Algebra.Group.Connected
public import Mathlib.Topology.Algebra.Ring.Real

import TauCeti.LinearAlgebra.JordanChevalley.Real.Parts
import TauCeti.Topology.Connected.TypeTags

/-!
# Unipotent elements of a real algebraic subgroup

Each unipotent element of a real algebraic subgroup of the general linear group
is the time-one value of a continuous unipotent one-parameter subgroup in its
identity component. Thus it lies in a connected unipotent subgroup of that
component.

The real Jordan decomposition supplies the unipotent flow. Its range is
the required connected subgroup.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Lemmas 3.1 and 3.3
  and Proposition 3.2, pp. 356–358.
-/

public section

open Matrix (GeneralLinearGroup)

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : Subgroup (GeneralLinearGroup ι ℝ)} {g : GeneralLinearGroup ι ℝ}

/-- A unipotent element `g` of a real algebraic subgroup `H` is the time-one value
of a continuous unipotent one-parameter subgroup in the identity component of `H`. -/
theorem exists_unipotent_flow_of_isAlgebraicSet
    (hH : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _))
      (H : Set (GeneralLinearGroup ι ℝ))) (hg : g ∈ H) (hn : IsNilpotent (g.val - 1)) :
    ∃ φ : ContinuousMonoidHom (Multiplicative ℝ) (GeneralLinearGroup ι ℝ),
      φ (Multiplicative.ofAdd 1) = g ∧ (∀ t, IsNilpotent ((φ t).val - 1)) ∧
      φ.toMonoidHom.range ≤ H.ambientConnectedComponentOfOne := by
  let d := g.realJordanDecomposition
  refine ⟨d.unipotent, d.unipotent_ofAdd_one_eq_unipotentPart.trans
    (Matrix.GeneralLinearGroup.unipotentPart_eq_self hn),
    fun t ↦ d.isNilpotent_unipotent_sub_one t.toAdd, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact Subgroup.mem_ambientConnectedComponentOfOne.mpr
    ⟨_, d.unipotent_mem_connectedComponentOfOne hH hg s.toAdd, rfl⟩

/-- A unipotent element of a real algebraic matrix subgroup belongs to
a connected unipotent subgroup of its identity component. -/
theorem exists_connected_unipotent_subgroup_of_isAlgebraicSet
    (hH : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _))
      (H : Set (GeneralLinearGroup ι ℝ))) (hg : g ∈ H) (hn : IsNilpotent (g.val - 1)) :
    ∃ X : Subgroup (GeneralLinearGroup ι ℝ), g ∈ X ∧ X ≤ H.ambientConnectedComponentOfOne ∧
      ConnectedSpace X ∧ ∀ x ∈ X, IsNilpotent (x.val - 1) := by
  obtain ⟨φ, hφ, hu, hsub⟩ := exists_unipotent_flow_of_isAlgebraicSet hH hg hn
  refine ⟨φ.toMonoidHom.range, ⟨_, hφ⟩, hsub,
    isConnected_iff_connectedSpace.mp (isConnected_range φ.continuous), ?_⟩
  rintro _ ⟨s, rfl⟩
  exact hu s

end TauCeti
