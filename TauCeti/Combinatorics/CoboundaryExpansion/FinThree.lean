/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CoboundaryExpansion.StarBound
import Mathlib.Algebra.BigOperators.Fin

/-!
# Gauge minima on a filled triangle

On the complete complex on three vertices, prescribing the value of a gauge at vertex
`0` prescribes the transformed holonomy. Its norm is the least possible cost, attained by
a right translate of the star gauge. Thus the unrestricted gauge distance is the infimum
of the norm on the conjugacy class of the holonomy, even for infinite coefficient groups.

This gives two tests for conjugation invariance of a group norm. It is equivalent both to
gauge invariance of defect and to preservation of gauge distance when pinning gauges at
`0`. In each test it suffices to consider a single filled triangle.
-/

public section

open Finset TauCeti TauCeti.TwoComplex

variable {G : Type*} [Group G]

namespace TauCeti.Cochain

variable (ℓ : GroupNorm G) (α : Cochain (complete (Fin 3)) G)

/-- The defect of a filled triangle is the norm of its holonomy starting at vertex `0`. -/
theorem defect_complete_fin_three : α.defect ℓ = ℓ (α.holonomy 0 1 2) := by
  rw [defect_complete, sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]

/-- The cost of a gauge on a filled triangle, read in cyclic order. -/
theorem cost_complete_fin_three (β : Fin 3 → G) :
    α.cost ℓ β = ℓ ((β • α) 0 1) + ℓ ((β • α) 1 2) + ℓ ((β • α) 2 0) := by
  rw [cost_complete, sum_filter, Fintype.sum_prod_type, (β • α).apply_swap 0 2, map_inv_eq_map]
  simp [Fin.sum_univ_three, add_comm, add_left_comm]

/-- With the gauge fixed at the first vertex, the minimum cost equals the norm of the
corresponding conjugate of the holonomy. -/
theorem isLeast_cost_complete_fin_three (g : G) :
    IsLeast (Set.range fun β : {β : Fin 3 → G // β 0 = g} => α.cost ℓ β.val)
      (ℓ (g⁻¹ * α.holonomy 0 1 2 * g)) := by
  constructor
  · refine ⟨⟨α.starGauge 0 * (fun _ => g), by simp⟩, ?_⟩
    dsimp only
    rw [← cost_smul, cost_complete_fin_three]
    simp only [smul_apply_complete (fun _ => g), starGauge_smul_apply_complete]
    simp
  · rintro _ ⟨⟨β, rfl⟩, rfl⟩
    dsimp only
    rw [cost_complete_fin_three, ← holonomy_smul_complete, holonomy_def]
    exact (map_mul_le_add ℓ _ _).trans (add_le_add (map_mul_le_add ℓ _ _) le_rfl)

/-- Pinning the gauge at `0` to the identity gives exactly the defect, for every group norm. -/
theorem iInf_cost_apply_eq_one_complete_fin_three :
    (⨅ β : {β : Fin 3 → G // β 0 = 1}, α.cost ℓ β.val) = α.defect ℓ := by
  rw [defect_complete_fin_three, iInf]
  simpa only [inv_one, one_mul, mul_one] using (α.isLeast_cost_complete_fin_three ℓ 1).csInf_eq

/-- The gauge distance of a filled triangle is the infimum of the norm over the conjugacy
class of the holonomy. -/
theorem gaugeDist_complete_fin_three :
    α.gaugeDist ℓ = ⨅ g : G, ℓ (g⁻¹ * α.holonomy 0 1 2 * g) := by
  refine le_antisymm (le_ciInf fun g => ?_) ((α.le_gaugeDist_iff ℓ).mpr fun β => ?_)
  · obtain ⟨β, hβ⟩ := (α.isLeast_cost_complete_fin_three ℓ g).1
    exact (α.gaugeDist_le_cost ℓ β.val).trans_eq hβ
  · refine ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr fun _ => apply_nonneg ℓ _⟩ (β 0) ?_
    exact (α.isLeast_cost_complete_fin_three ℓ (β 0)).2 ⟨⟨β, rfl⟩, rfl⟩

end TauCeti.Cochain

namespace GroupNorm

/-- Gauge invariance of the defect on one filled triangle characterizes conjugation invariance. -/
theorem isConjInvariant_iff_defect_smul_complete_fin_three (ℓ : GroupNorm G) :
    ℓ.toGroupSeminorm.IsConjInvariant ↔
      ∀ (α : Cochain (complete (Fin 3)) G) (β : Fin 3 → G), (β • α).defect ℓ = α.defect ℓ := by
  refine ⟨fun h α β => α.defect_smul h β, ?_⟩
  intro h
  refine (GroupSeminorm.isConjInvariant_iff _).mpr fun g k => ?_
  have he := h (Cochain.singleEdge _ 0 1 g) (fun _ => k⁻¹)
  simpa [Cochain.defect_complete_fin_three] using he

/-- Pinning a gauge at vertex `0` preserves the optimum on every filled triangle exactly
when the group norm is conjugation invariant. -/
theorem isConjInvariant_iff_iInf_cost_apply_eq_one_complete_fin_three (ℓ : GroupNorm G) :
    ℓ.toGroupSeminorm.IsConjInvariant ↔
      ∀ α : Cochain (complete (Fin 3)) G,
        (⨅ β : {β : Fin 3 → G // β 0 = 1}, α.cost ℓ β.val) = α.gaugeDist ℓ := by
  refine ⟨fun h α => α.iInf_cost_apply_eq_one h 0, fun h => ?_⟩
  simp_rw [Cochain.iInf_cost_apply_eq_one_complete_fin_three] at h
  exact ℓ.isConjInvariant_iff_defect_smul_complete_fin_three.mpr fun α β => by
    rw [h, h, Cochain.gaugeDist_smul]

end GroupNorm
