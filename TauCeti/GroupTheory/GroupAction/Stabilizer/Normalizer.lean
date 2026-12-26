/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import TauCeti.GroupTheory.GroupAction.FixedPoints

/-!
# Normalizers from fixed points

When a subgroup can be recovered as the pointwise stabilizer of its fixed points,
its normalizer can be computed as a setwise stabilizer. Conversely, every element `b` of the
normalizer of `H` acts on the fixed-point subgroup of `H`, by the automorphism
`TauCeti.smulFixedPointsEquiv`.
-/

open MulAction Pointwise

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]

/-- Every element normalizing a subgroup preserves its fixed points setwise. -/
public theorem normalizer_le_stabilizer_fixedPoints (H : Subgroup G) (X : Type*)
    [MulAction G X] : normalizer H ≤ stabilizer G (fixedPoints H X) := by
  intro g hg
  refine mem_stabilizer_set.mpr fun x =>
    ⟨fun hx => ?_, TauCeti.smul_mem_fixedPoints_of_mem_normalizer hg⟩
  simpa using TauCeti.smul_mem_fixedPoints_of_mem_normalizer (inv_mem hg) hx

/-- If the fixed points of a subgroup have that very subgroup as pointwise stabilizer,
their setwise stabilizer is its normalizer. -/
public theorem normalizer_eq_stabilizer_fixedPoints (H : Subgroup G)
    (h : fixingSubgroup G (fixedPoints H X) = H) :
    normalizer H = stabilizer G (fixedPoints H X) := by
  refine le_antisymm (H.normalizer_le_stabilizer_fixedPoints X) fun g hg => ?_
  rw [mem_normalizer_iff_map_conj_eq, ← h]
  exact SubMulAction.fixingSubgroup_map_conj_eq (mem_stabilizer_iff.mp hg)

end Subgroup

open Subgroup

namespace TauCeti

variable {G Γ : Type*} [Group G] [Group Γ] [MulDistribMulAction G Γ] {H : Subgroup G} {b : G}

/-- An element normalizing `H` preserves membership in the fixed-point subgroup of `H`. -/
public theorem smul_mem_fixedPoints_subgroup_iff_of_mem_normalizer (hb : b ∈ normalizer H)
    (x : Γ) : b • x ∈ FixedPoints.subgroup H Γ ↔ x ∈ FixedPoints.subgroup H Γ :=
  mem_stabilizer_set.1 (H.normalizer_le_stabilizer_fixedPoints Γ hb) x

/-- The automorphism `x ↦ b • x` of the fixed-point subgroup of `H` given by an element `b`
normalizing `H`. -/
public def smulFixedPointsEquiv (hb : b ∈ normalizer H) :
    FixedPoints.subgroup H Γ ≃* FixedPoints.subgroup H Γ :=
  Subgroup.congrOfMapEq (MulDistribMulAction.toMulEquiv Γ b) <| by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (smul_mem_fixedPoints_subgroup_iff_of_mem_normalizer hb y).2 hy
    · exact fun hx ↦ ⟨b⁻¹ • x,
        (smul_mem_fixedPoints_subgroup_iff_of_mem_normalizer hb _).1 (by simpa using hx),
        smul_inv_smul b x⟩

/-- The automorphism `TauCeti.smulFixedPointsEquiv` acts by `x ↦ b • x`. -/
@[simp]
public theorem coe_smulFixedPointsEquiv (hb : b ∈ normalizer H) (x : FixedPoints.subgroup H Γ) :
    (smulFixedPointsEquiv hb x : Γ) = b • (x : Γ) :=
  Subgroup.coe_congrOfMapEq_apply _ _ x

/-- The inverse of `TauCeti.smulFixedPointsEquiv` acts by `x ↦ b⁻¹ • x`. -/
@[simp]
public theorem coe_smulFixedPointsEquiv_symm (hb : b ∈ normalizer H)
    (x : FixedPoints.subgroup H Γ) : ((smulFixedPointsEquiv hb).symm x : Γ) = b⁻¹ • (x : Γ) :=
  eq_inv_smul_iff.2 (by rw [← coe_smulFixedPointsEquiv hb, MulEquiv.apply_symm_apply])

end TauCeti
