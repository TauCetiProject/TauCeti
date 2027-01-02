/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Logarithm
public import TauCeti.RingTheory.MvPolynomial.Matrix.Unipotent.Separation
public import TauCeti.Geometry.Lie.Subgroup.Unipotent.PolynomialPath
public import TauCeti.Geometry.Lie.Subgroup.Unipotent.Logarithm
public import Mathlib.Analysis.Matrix.Normed

/-!
# Algebraicity of closed connected unipotent subgroups

The finite logarithm lies in the linear Lie algebra near the identity.
This condition is algebraic on the unipotent matrices, so it extends along
polynomial paths to the whole connected subgroup. Conversely, the
exponential recovers any unipotent matrix whose logarithm satisfies the
condition. Under a closed embedding, a finite family of invariant tests then
separates the cosets of a closed connected unipotent subgroup.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open TauCeti
open Set Topology Filter Subgroup
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (K : Subgroup (Matrix.GeneralLinearGroup ι ℝ))

/-- The logarithm condition characterizes a connected closed subgroup
of unipotent matrices. -/
theorem coe_eq_setOf_isNilpotent_and_log_mem [ConnectedSpace K]
    (hK : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)))
    (hn : ∀ u ∈ K, IsNilpotent (u.val - 1)) :
    (K : Set (Matrix.GeneralLinearGroup ι ℝ)) =
      {a | IsNilpotent (a.val - 1) ∧
        IsNilpotent.log a.val ∈ K.linearLieSubalgebra.toSubmodule} := by
  apply Subset.antisymm
  · apply IsAlgebraicSet.subset_of_eventually_mem_unipotent hK hn
      (isAlgebraicSet_unipotent_log_mem K.linearLieSubalgebra.toSubmodule)
    filter_upwards [K.eventually_log_mem_linearLieAlgebra hK hn] with u hu
    exact ⟨hn _ u.property, Subgroup.mem_linearLieSubalgebra_iff.mpr hu⟩
  · rintro a ⟨ha, hx⟩
    exact K.mem_of_log_mem_linearLieAlgebra ha (Subgroup.mem_linearLieSubalgebra_iff.mp hx)

/-- A connected closed subgroup of unipotent matrices is algebraic in
the matrix entries. -/
theorem isAlgebraicSet_of_isClosed_unipotent_matrix [ConnectedSpace K]
    (hK : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)))
    (hn : ∀ u ∈ K, IsNilpotent (u.val - 1)) :
    IsAlgebraicSet (matrixCoordinates (MonoidHom.id _))
      (K : Set (Matrix.GeneralLinearGroup ι ℝ)) := by
  rw [K.coe_eq_setOf_isNilpotent_and_log_mem hK hn]
  exact isAlgebraicSet_unipotent_log_mem _

/-- A connected closed unipotent subgroup of a real linear group is
algebraic in the coordinates of the closed embedding. -/
theorem isAlgebraicSet_of_isClosed_unipotent {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} (U : Subgroup G) [ConnectedSpace U]
    (hρ : IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    IsAlgebraicSet (matrixCoordinates ρ) (U : Set G) := by
  have hc : IsConnected (U : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  have hc' : IsConnected (U.map ρ : Set (Matrix.GeneralLinearGroup ι ℝ)) := by
    rw [Subgroup.coe_map]
    exact hc.image ρ hρ.continuous.continuousOn
  have : ConnectedSpace (U.map ρ) := isConnected_iff_connectedSpace.mp hc'
  have hk : IsClosed (U.map ρ : Set (Matrix.GeneralLinearGroup ι ℝ)) := by
    rw [Subgroup.coe_map]
    exact hρ.isClosedMap _ hU
  have ha := (U.map ρ).isAlgebraicSet_of_isClosed_unipotent_matrix hk (by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hv
    exact hn u hu)
  have h := ha.preimage (d := matrixCoordinates ρ) (f := ρ) fun ij ↦
    ⟨MvPolynomial.X ij, fun _ ↦ by simp [matrixCoordinates_def]⟩
  rwa [← Subgroup.coe_comap, Subgroup.comap_map_eq_self_of_injective hρ.injective] at h

end Subgroup

namespace TauCeti

open Matrix

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] {U : Subgroup G}

variable {ρ : G →* GeneralLinearGroup ι ℝ}

/-- Under a closed embedding, a closed connected subgroup with unipotent image
has tests that separate its cosets and recover invariant polynomials of any
prescribed bounded degree. -/
theorem exists_invariantTests_of_isClosed_unipotent [TopologicalSpace G] [ConnectedSpace U]
    (hρ : Topology.IsClosedEmbedding ρ) (hU : IsClosed (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) (d : ℕ) :
    ∃ k : ℕ, Nonempty (InvariantTests ρ U d k) :=
  exists_invariantTests (U.isAlgebraicSet_of_isClosed_unipotent hρ hU hn) hn d

end TauCeti
