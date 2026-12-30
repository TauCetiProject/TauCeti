/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Affine maps of a topological ring

For a topological ring `F`, each element `(b, a)` of the affine group `TauCeti.AffineGroup F`
acts on `F` by the continuous map `x ↦ b + a x`, which is open since its inverse is again
affine.

## Main definitions

* `TauCeti.AffineGroup.toContinuousMap`: the affine map `x ↦ b + a x` of a topological ring.

## Main results

* `TauCeti.AffineGroup.isOpenMap_toContinuousMap`: the affine map `x ↦ b + a x` is open.
* `TauCeti.AffineGroup.mem_map_toContinuousMap_iff`: the image of a compact open subset `U` under
  `x ↦ g • x` consists of the `x` with `g⁻¹ • x ∈ U`.
-/

public section

namespace TauCeti.AffineGroup

variable {F : Type*} [Ring F] [TopologicalSpace F] [IsTopologicalSemiring F]

/-- The affine map `x ↦ b + a x` of a topological ring attached to `(b, a)`, as a continuous
map. -/
def toContinuousMap (g : AffineGroup F) : C(F, F) where
  toFun x := g • x
  continuous_toFun := by
    simp_rw [AffineGroup.smul_def]
    fun_prop

@[simp]
theorem toContinuousMap_apply (g : AffineGroup F) (x : F) : g.toContinuousMap x = g • x :=
  (rfl)

/-- The affine map `x ↦ b + a x` is open: its inverse is the affine map attached to `(b, a)⁻¹`. -/
theorem isOpenMap_toContinuousMap (g : AffineGroup F) : IsOpenMap g.toContinuousMap :=
  IsOpenMap.of_inverse g⁻¹.toContinuousMap.continuous (fun x ↦ smul_inv_smul g x)
    (fun x ↦ inv_smul_smul g x)

/-- A point lies in the image of a compact open subset `U` under `x ↦ g • x` exactly when
`g⁻¹ • x ∈ U`. -/
theorem mem_map_toContinuousMap_iff {g : AffineGroup F} {U : TopologicalSpace.CompactOpens F}
    {x : F} :
    x ∈ U.map g.toContinuousMap g.toContinuousMap.continuous g.isOpenMap_toContinuousMap ↔
      g⁻¹ • x ∈ U := by
  rw [← SetLike.mem_coe, TopologicalSpace.CompactOpens.coe_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · exact fun h ↦ ⟨g⁻¹ • x, h, by simp⟩

end TauCeti.AffineGroup
