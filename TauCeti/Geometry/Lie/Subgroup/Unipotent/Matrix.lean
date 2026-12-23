/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Geometry.Lie.Subgroup.Unipotent.Maximal
import TauCeti.RepresentationTheory.Unipotent.NormalJoin
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.Polynomial.Nilpotent

/-!
# Maximal unipotent subgroups of matrix representations

Let a topological group act by matrices over a topological field. Fix a
maximal closed connected unipotent subgroup of a closed subgroup `L`.
Every connected subgroup of `L` which normalizes it and acts unipotently
is contained in it. The representation need only be continuous.

The two subgroups generate a unipotent subgroup by
`Representation.isNilpotent_sub_one_of_mem_sup_of_le_normalizer_isUnipotent`.
The matrix condition is closed, so maximality applies to the closure of the join.
-/

public section

open Matrix (GeneralLinearGroup)
open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unipotent locus is closed over a reduced topological ring in
which singletons are closed. -/
theorem Matrix.GeneralLinearGroup.isClosed_setOf_isNilpotent_sub_one
    {R : Type*} [CommRing R] [IsReduced R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] :
    IsClosed {x : GeneralLinearGroup ι R | IsNilpotent (x.val - 1)} := by
  have he : {x : GeneralLinearGroup ι R | IsNilpotent (x.val - 1)} =
      {x | (x.val - 1) ^ Fintype.card ι = 0} :=
    Set.ext fun _ ↦ ⟨fun h ↦ Matrix.pow_eq_zero_of_charpoly_eq_X_pow
      (sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero),
      fun h ↦ ⟨_, h⟩⟩
  rw [he]
  exact isClosed_singleton.preimage ((Units.continuous_val.sub continuous_const).pow _)

namespace Subgroup

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
  {ρ : G →* GeneralLinearGroup ι K} {M W X : Subgroup G}

/-- A connected unipotent subgroup of the ambient closed group that normalizes
a maximal closed connected unipotent subgroup lies in it. -/
theorem MaximalUnipotent.le_of_normalizer (hw : W.MaximalUnipotent ρ M)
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
  · have hx : IsConnected (X : Set G) := isConnected_iff_connectedSpace.mpr hc
    have hy : IsConnected (W : Set G) := isConnected_iff_connectedSpace.mpr hp.connected
    apply isConnected_iff_connectedSpace.mp
    rw [Subgroup.topologicalClosure_coe, X.coe_mul_of_left_le_normalizer_right W hn,
      ← Set.image2_mul, ← Set.image_prod]
    exact ((hx.prod hy).image _ continuous_mul.continuousOn).closure
  · change ((X ⊔ W).topologicalClosure : Set G) ⊆
      ρ ⁻¹' {x : GeneralLinearGroup ι K | IsNilpotent (x.val - 1)}
    rw [Subgroup.topologicalClosure_coe, sup_comm]
    apply _root_.closure_minimal _
      (GeneralLinearGroup.isClosed_setOf_isNilpotent_sub_one.preimage hρ)
    let e := Matrix.toLinAlgEquiv' (n := ι) (R := K)
    let σ : Representation K G (ι → K) := e.toMonoidHom.comp ((Units.coeHom _).comp ρ)
    have hσ (a : G) : IsNilpotent ((ρ a).val - 1) ↔ IsNilpotent (σ a - 1) := by
      rw [← IsNilpotent.map_iff e.injective, map_sub, map_one]
      rfl
    intro g hg
    exact (hσ g).mpr (σ.isNilpotent_sub_one_of_mem_sup_of_le_normalizer_isUnipotent W X hn
      (fun w ↦ (hσ _).mp (hp.unipotent w w.property)) (fun x ↦ (hσ _).mp (hu x x.property)) hg)

end Subgroup
