/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.HeckeRing.Defs
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IntegralPoints
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Hecke triples for congruence subgroups

Let `G` be an affine group of finite type over the valuation ring `𝒪[E]` of a nonarchimedean local
field `E`. The images in `G(E)` of the congruence subgroups of the levels `𝓂[E] ^ m` are compact
open subgroups. So they are commensurable, and commensurated by `G(E)`, and there are Hecke
operators between any two of these levels.

## Main results

* `TauCeti.HopfAlgebra.isHeckeTriple_map_congruenceSubgroup`: two congruence subgroups form a Hecke
  triple with the whole group `G(E)`.
-/

public section

open ValuativeRel WithConv
open scoped TauCeti.PointTopology

namespace TauCeti.HopfAlgebra

/-- The images in `G(E)` of the congruence subgroups of `G(𝒪[E])` of the levels `𝓂[E] ^ m` and
`𝓂[E] ^ n` form a Hecke triple with the whole group `G(E)`. -/
instance isHeckeTriple_map_congruenceSubgroup {E H : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CommRing H] [_root_.HopfAlgebra 𝒪[E] H]
    [Algebra.FiniteType 𝒪[E] H] (m n : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (WithConv (H →ₐ[𝒪[E]] E)))
      ((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map (AlgHom.mapValue (Algebra.ofId 𝒪[E] E)))
      ((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ n)).map (AlgHom.mapValue (Algebra.ofId 𝒪[E] E))) := by
  rw [← IsScalarTower.toAlgHom_eq_ofId]
  exact .top_of_isCompact_of_isOpen_of_isCompact_of_isOpen
    (isCompact_map_mapValue_of_congruenceSubgroup_le le_rfl)
    (isOpen_map_mapValue_of_congruenceSubgroup_le le_rfl)
    (isCompact_map_mapValue_of_congruenceSubgroup_le le_rfl)
    (isOpen_map_mapValue_of_congruenceSubgroup_le le_rfl)

end TauCeti.HopfAlgebra
