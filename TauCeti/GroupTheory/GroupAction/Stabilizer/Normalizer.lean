/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup

/-!
# Normalizers from fixed points

When a subgroup can be recovered as the pointwise stabilizer of its fixed points,
its normalizer can be computed as a setwise stabilizer.
-/

open MulAction Pointwise

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]

/-- Every element normalizing a subgroup preserves its fixed points setwise. -/
public theorem normalizer_le_stabilizer_fixedPoints (H : Subgroup G) (X : Type*)
    [MulAction G X] : normalizer H ≤ stabilizer G (fixedPoints H X) := by
  have preserve (g : G) (hg : g ∈ normalizer H) {x : X} (hx : x ∈ fixedPoints H X) :
      g • x ∈ fixedPoints H X := by
    refine mem_fixedPoints.mpr fun h => ?_
    have hm := (mem_normalizer_iff''.mp hg h).mp h.property
    have he := mem_fixedPoints.mp hx ⟨_, hm⟩
    rw [Subgroup.smul_def, mul_smul, mul_smul, inv_smul_eq_iff] at he
    rw [Subgroup.smul_def, he]
  intro g hg
  refine mem_stabilizer_set.mpr fun x => ⟨fun hx => ?_, preserve g hg⟩
  simpa using preserve g⁻¹ (inv_mem hg) hx

/-- If the fixed points of a subgroup have that very subgroup as pointwise stabilizer,
their setwise stabilizer is its normalizer. -/
public theorem normalizer_eq_stabilizer_fixedPoints (H : Subgroup G)
    (h : fixingSubgroup G (fixedPoints H X) = H) :
    normalizer H = stabilizer G (fixedPoints H X) := by
  refine le_antisymm (H.normalizer_le_stabilizer_fixedPoints X) fun g hg => ?_
  rw [mem_normalizer_iff_map_conj_eq, ← h]
  exact SubMulAction.fixingSubgroup_map_conj_eq (mem_stabilizer_iff.mp hg)

end Subgroup
