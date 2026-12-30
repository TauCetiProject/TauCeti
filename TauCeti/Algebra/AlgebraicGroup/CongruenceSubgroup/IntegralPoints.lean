/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Topology
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Algebra.PointTopology.IntegralPoints
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Congruence subgroups in the points over the fraction field

Let `E` be a field with a discrete valuation, `𝒪[E]` its valuation ring with maximal ideal `𝓂[E]`,
and `G = Spec H` an affine group of finite type over `𝒪[E]`. The congruence subgroups of `G(𝒪[E])`
map injectively to `G(E)`. This file describes their images for the point topology on `G(E)`.

* The image of a subgroup of `G(𝒪[E])` that contains the congruence subgroup of some level
  `𝓂[E] ^ m` is open (`TauCeti.HopfAlgebra.isOpen_map_mapValue_of_congruenceSubgroup_le`).
* The images of the congruence subgroups of the levels `𝓂[E] ^ m` form a basis of neighbourhoods of
  the identity (`TauCeti.HopfAlgebra.hasBasis_nhds_one_map_congruenceSubgroup`).
* If `E` is a nonarchimedean local field, then the image of a subgroup that contains a congruence
  subgroup is compact (`TauCeti.HopfAlgebra.isCompact_map_mapValue_of_congruenceSubgroup_le`).

The corresponding statements in `G(𝒪[E])` itself are in
`TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Topology`.
-/

public section

open Topology ValuativeRel WithConv
open scoped TauCeti.PointTopology

namespace TauCeti

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  {H : Type*} [CommRing H] [HopfAlgebra 𝒪[E] H]

namespace HopfAlgebra

omit [TopologicalSpace E] in
/-- The inclusion `𝒪[E] → E`, as the structure map of the tower `𝒪[E] → 𝒪[E] → E` and as the
structure map of the algebra `E`. The topology of the integral points is stated for the latter. -/
private theorem toAlgHom_integer_eq_ofId :
    IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E = Algebra.ofId 𝒪[E] E :=
  Subsingleton.elim _ _

section Discrete

variable [IsValuativeTopology E] [IsDiscreteValuationRing 𝒪[E]] [Algebra.FiniteType 𝒪[E] H]

/-- Let `G` be an affine group of finite type over the valuation ring `𝒪[E]` of a discretely valued
field. The image in `G(E)` of a subgroup of `G(𝒪[E])` that contains a congruence subgroup is open.
-/
theorem isOpen_map_mapValue_of_congruenceSubgroup_le {m : ℕ}
    {K : Subgroup (WithConv (H →ₐ[𝒪[E]] 𝒪[E]))} (hK : congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m) ≤ K) :
    IsOpen ((K.map (AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) :
      Subgroup (WithConv (H →ₐ[𝒪[E]] E))) : Set (WithConv (H →ₐ[𝒪[E]] E))) := by
  rw [Subgroup.coe_map, toAlgHom_integer_eq_ofId]
  exact PointTopology.isOpenEmbedding_mapValue_integer.isOpenMap _ (Subgroup.isOpen_mono hK
    (isOpen_congruenceSubgroup ((isAdic_maximalIdeal E).isOpen_pow m)))

variable (E H) in
/-- Let `G` be an affine group of finite type over the valuation ring `𝒪[E]` of a discretely valued
field. The images in `G(E)` of the congruence subgroups of the levels `𝓂[E] ^ m` form a basis of
neighbourhoods of the identity. -/
theorem hasBasis_nhds_one_map_congruenceSubgroup :
    (𝓝 (1 : WithConv (H →ₐ[𝒪[E]] E))).HasBasis (fun _ : ℕ ↦ True) fun m ↦
      (((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map
        (AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) :
          Subgroup (WithConv (H →ₐ[𝒪[E]] E))) : Set (WithConv (H →ₐ[𝒪[E]] E))) := by
  rw [toAlgHom_integer_eq_ofId]
  have h := (hasBasis_nhds_one_congruenceSubgroup_pow (k := 𝒪[E]) (H := H)
    (isAdic_maximalIdeal E)).map (AlgHom.mapValue (H := H) (Algebra.ofId 𝒪[E] E))
  rwa [PointTopology.isOpenEmbedding_mapValue_integer.map_nhds_eq, map_one] at h

end Discrete

/-- Let `G` be an affine group of finite type over the valuation ring `𝒪[E]` of a nonarchimedean
local field. The image in `G(E)` of a subgroup of `G(𝒪[E])` that contains a congruence subgroup is
compact. -/
theorem isCompact_map_mapValue_of_congruenceSubgroup_le [IsNonarchimedeanLocalField E]
    [Algebra.FiniteType 𝒪[E] H] {m : ℕ}
    {K : Subgroup (WithConv (H →ₐ[𝒪[E]] 𝒪[E]))} (hK : congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m) ≤ K) :
    IsCompact ((K.map (AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) :
      Subgroup (WithConv (H →ₐ[𝒪[E]] E))) : Set (WithConv (H →ₐ[𝒪[E]] E))) := by
  rw [Subgroup.coe_map, toAlgHom_integer_eq_ofId]
  exact (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono hK
    (isOpen_congruenceSubgroup_maximalIdeal_pow 𝒪[E] H 𝒪[E] m))).isCompact.image
      PointTopology.isClosedEmbedding_mapValue_integer.continuous

end HopfAlgebra

end TauCeti
