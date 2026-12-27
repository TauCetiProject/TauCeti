/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CoboundaryExpansion.StarBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Gauge minima on a filled triangle

On the complete complex on three vertices, prescribing the value of a gauge at a vertex
prescribes the transformed holonomy based there. Its norm is the least possible cost,
attained by a right translate of the star gauge. Thus the unrestricted gauge distance is the
infimum of the norm on the conjugacy class of the holonomy, even for infinite coefficient groups.

Pinning at any fixed vertex preserves gauge distance for all triangle cochains exactly when
the norm is conjugation invariant. On any complex containing a filled triangle, gauge
invariance of defect gives the same characterization.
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

/-- The cost of a gauge on a filled triangle, read in cyclic order starting at `x`. -/
theorem cost_complete_fin_three (β : Fin 3 → G) (x : Fin 3) :
    α.cost ℓ β = ℓ ((β • α) x (x + 1)) + ℓ ((β • α) (x + 1) (x + 2)) +
      ℓ ((β • α) (x + 2) x) := by
  have h : α.cost ℓ β = ℓ ((β • α) 0 1) + ℓ ((β • α) 1 2) + ℓ ((β • α) 2 0) := by
    rw [cost_complete, sum_filter, Fintype.sum_prod_type, (β • α).apply_swap 0 2, map_inv_eq_map]
    simp [Fin.sum_univ_three, add_comm, add_left_comm]
  rw [h]
  fin_cases x
  · rfl
  · exact add_rotate _ _ _
  · exact (add_rotate _ _ _).symm

/-- With the gauge fixed at `x`, the minimum cost equals the norm of the corresponding
conjugate of the holonomy based at `x`. -/
theorem isLeast_cost_apply_eq_complete_fin_three (x : Fin 3) (g : G) :
    IsLeast (Set.range fun β : {β : Fin 3 → G // β x = g} => α.cost ℓ β.val)
      (ℓ (g⁻¹ * α.holonomy x (x + 1) (x + 2) * g)) := by
  constructor
  · refine ⟨⟨α.starGauge x * (fun _ => g), by simp⟩, ?_⟩
    dsimp only
    rw [← cost_smul, cost_complete_fin_three _ _ _ x]
    simp only [smul_apply_complete (fun _ => g), starGauge_smul_apply_complete]
    simp
  · rintro _ ⟨⟨β, rfl⟩, rfl⟩
    dsimp only
    rw [cost_complete_fin_three _ _ _ x, ← holonomy_smul_complete, holonomy_def]
    exact (map_mul_le_add ℓ _ _).trans (add_le_add (map_mul_le_add ℓ _ _) le_rfl)

/-- Pinning the gauge at `0` to the identity gives exactly the defect, for every group norm. -/
theorem iInf_cost_apply_eq_one_complete_fin_three :
    (⨅ β : {β : Fin 3 → G // β 0 = 1}, α.cost ℓ β.val) = α.defect ℓ := by
  rw [defect_complete_fin_three, iInf]
  simpa only [inv_one, one_mul, mul_one, zero_add] using
    (α.isLeast_cost_apply_eq_complete_fin_three ℓ 0 1).csInf_eq

/-- The gauge distance of a filled triangle is the infimum of the norm over the conjugacy
class of the holonomy. -/
theorem gaugeDist_complete_fin_three :
    α.gaugeDist ℓ = ⨅ g : G, ℓ (g⁻¹ * α.holonomy 0 1 2 * g) := by
  refine le_antisymm (le_ciInf fun g => ?_) ((α.le_gaugeDist_iff ℓ).mpr fun β => ?_)
  · obtain ⟨β, hβ⟩ := (α.isLeast_cost_apply_eq_complete_fin_three ℓ 0 g).1
    exact (α.gaugeDist_le_cost ℓ β.val).trans_eq hβ
  · refine ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr fun _ => apply_nonneg ℓ _⟩ (β 0) ?_
    exact (α.isLeast_cost_apply_eq_complete_fin_three ℓ 0 (β 0)).2 ⟨⟨β, rfl⟩, rfl⟩

end TauCeti.Cochain

namespace GroupNorm

/-- On a complex with a filled triangle, gauge invariance of defect characterizes
conjugation invariance of the norm. -/
theorem isConjInvariant_iff_defect_smul {V : Type*} [Fintype V] [LinearOrder V]
    {X : TwoComplex V} (ℓ : GroupNorm G) (hX : X.triangles.Nonempty) :
    ℓ.toGroupSeminorm.IsConjInvariant ↔
      ∀ (α : Cochain X G) (β : V → G), (β • α).defect ℓ = α.defect ℓ := by
  refine ⟨fun h α β => α.defect_smul h β, fun h => ?_⟩
  refine (GroupSeminorm.isConjInvariant_iff _).mpr fun g k => ?_
  obtain ⟨t, ht⟩ := hX
  obtain ⟨u, v, w, huv, hvw, rfl⟩ := X.exists_increasing_of_mem_triangles ht
  -- Only the triangle (u, v, w) starts at u and contains the labelled edge (v, w).
  let α := Cochain.singleEdge X v w g
  let β := fun a => if a = u then k⁻¹ else 1
  have hsmul {a b c : V} (hab : a < b) (hbc : b < c) (hp : {a, b, c} ∈ X.triangles) :
      (β • α).holonomy a b c = (β a)⁻¹ * α.holonomy a b c * β a :=
    Cochain.holonomy_smul β α (X.adj_of_mem_triangles hp (by simp) (by simp) hab.ne)
      (X.adj_of_mem_triangles hp (by simp) (by simp) hbc.ne)
      (X.adj_of_mem_triangles hp (by simp) (by simp) (hab.trans hbc).ne')
  have he := sub_eq_zero.mpr (h α β)
  rw [Cochain.defect_def, Cochain.defect_def, ← sum_sub_distrib,
    sum_eq_single_of_mem (u, v, w) (by simp [huv, hvw, ht])] at he
  · have hvw' := X.adj_of_mem_triangles ht (by simp) (by simp) hvw.ne
    rw [hsmul huv hvw ht] at he
    simpa [α, β, Cochain.holonomy_def, hvw', huv.ne, (huv.trans hvw).ne] using sub_eq_zero.mp he
  · rintro ⟨a, b, c⟩ hp hne
    obtain ⟨hab, hbc, hp⟩ := (mem_filter.mp hp).2
    dsimp only at hab hbc hp ⊢
    rw [hsmul hab hbc hp]
    by_cases ha : a = u
    · subst a
      have hbc₁ : ¬ (b = v ∧ c = w) := by grind
      have hbc₂ : ¬ (b = w ∧ c = v) := by grind
      simp [α, Cochain.holonomy_def, huv.ne, (huv.trans hvw).ne, hbc₁, hbc₂]
    · simp [β, ha]

/-- Pinning a gauge at a fixed vertex `x` preserves the optimum for every cochain on the
filled triangle exactly when the group norm is conjugation invariant. -/
theorem isConjInvariant_iff_iInf_cost_apply_eq_one_complete_fin_three (ℓ : GroupNorm G)
    (x : Fin 3) :
    ℓ.toGroupSeminorm.IsConjInvariant ↔
      ∀ α : Cochain (complete (Fin 3)) G,
        (⨅ β : {β : Fin 3 → G // β x = 1}, α.cost ℓ β.val) = α.gaugeDist ℓ := by
  refine ⟨fun h α => α.iInf_cost_apply_eq_one h x, fun h => ?_⟩
  have hpin (α : Cochain (complete (Fin 3)) G) :
      ℓ (α.holonomy x (x + 1) (x + 2)) = α.gaugeDist ℓ := by
    simpa using (α.isLeast_cost_apply_eq_complete_fin_three ℓ x 1).csInf_eq.symm.trans (h α)
  refine (GroupSeminorm.isConjInvariant_iff _).mpr fun g k => ?_
  let α := Cochain.singleEdge (complete (Fin 3)) x (x + 1) g
  have he := (hpin ((fun _ => k⁻¹) • α)).trans ((α.gaugeDist_smul ℓ _).trans (hpin α).symm)
  have hh : α.holonomy x (x + 1) (x + 2) = g :=
    Cochain.holonomy_singleEdge (by simp) (by simp) (by simp) g
  simpa [hh] using he

end GroupNorm
