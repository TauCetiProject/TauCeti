/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unipotent.Maximal
public import TauCeti.Topology.Algebra.Algebra.Nilpotent
import TauCeti.RepresentationTheory.Unipotent.NormalJoin
import TauCeti.RepresentationTheory.OfGL
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.Basic

/-!
# Normalizers of maximal unipotent subgroups

Let a topological group act through the units of a finite-dimensional algebra.
Fix a maximal closed connected unipotent subgroup of a closed subgroup `M`.
Every connected unipotent subgroup of `M` that normalizes it lies in it.

The matrices of left multiplication give a faithful representation of the units.
The join is unipotent by
`Representation.isNilpotent_sub_one_of_mem_sup_of_le_normalizer_isUnipotent`.
The nilpotent locus is closed, so maximality applies to the closure of the join.

This argument supports the study of unipotent symmetries in G. A. Margulis and
G. M. Tomanov, *Invariant measures for actions of unipotent groups over local fields on
homogeneous spaces*, Invent. Math. 116 (1994), Theorem 1 and §10.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [T1Space A]
  {ρ : G →* Aˣ} {M W X : Subgroup G}

/-- A connected unipotent subgroup of a closed subgroup `M` that normalizes a maximal
closed connected unipotent subgroup of `M` lies in it. -/
theorem MaximalUnipotent.le_of_le_normalizer (K : Type*) [Field K] [Algebra K A]
    [FiniteDimensional K A] (hw : W.MaximalUnipotent ρ M)
    (hρ : Continuous ρ) (hM : IsClosed (M : Set G))
    (hle : X ≤ M ⊓ Subgroup.normalizer (W : Set G))
    (hc : ConnectedSpace X) (hu : ∀ x ∈ X, IsNilpotent ((ρ x).val - 1)) : X ≤ W := by
  have hp := Maximal.prop hw
  have hn : X ≤ Subgroup.normalizer (W : Set G) := hle.trans inf_le_right
  have hm : X ⊔ W ≤ M := sup_le (hle.trans inf_le_left) hp.le
  apply le_trans (le_trans le_sup_left (Subgroup.le_topologicalClosure (X ⊔ W)))
  refine Maximal.le_of_ge hw ⟨Subgroup.topologicalClosure_minimal _ hm hM,
    Subgroup.isClosed_topologicalClosure _, ?_, ?_⟩
    (le_trans le_sup_right (Subgroup.le_topologicalClosure _))
  · apply isConnected_iff_connectedSpace.mp
    rw [Subgroup.topologicalClosure_coe]
    apply IsConnected.closure
    rw [X.coe_mul_of_left_le_normalizer_right W hn, ← Set.image2_mul, ← Set.image_prod]
    exact ((isConnected_iff_connectedSpace.mpr hc).prod
      (isConnected_iff_connectedSpace.mpr hp.connected)).image _ continuous_mul.continuousOn
  · intro g hg
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, sup_comm] at hg
    have hclosed : IsClosed {a : G | IsNilpotent ((ρ a).val - 1)} :=
      (Algebra.isClosed_setOfPred_isNilpotent K A).preimage
        ((Units.continuous_val.comp hρ).sub continuous_const)
    refine _root_.closure_minimal ?_ hclosed hg
    let b := Module.finBasis K A
    let τ := (Units.map (Algebra.leftMulMatrix b).toMonoidHom).comp ρ
    let σ := Representation.ofGL τ
    have hσ (a : G) : IsNilpotent ((ρ a).val - 1) ↔ IsNilpotent (σ a - 1) := by
      rw [← IsNilpotent.map_iff (Algebra.leftMulMatrix_injective b), map_sub, map_one]
      have he := (LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff _ K (τ a)).symm
      rw [LinearMap.GeneralLinearGroup.isUnipotent_def] at he
      -- The underlying matrix of τ a is left multiplication by the value of ρ a.
      -- The underlying endomorphism of its image under toLin acts by that matrix.
      dsimp only [σ]
      rw [← Representation.coeHom_comp_toLin_eq_ofGL]
      exact he
    intro y hy
    exact (hσ y).mpr (σ.isNilpotent_sub_one_of_mem_sup_of_le_normalizer_isUnipotent W X hn
      (fun w ↦ (hσ _).mp (hp.unipotent w w.property)) (fun x ↦ (hσ _).mp (hu x x.property)) hy)

end Subgroup
