/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Spectral.SpecializationChain
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.WithTopology

/-!
# Worked examples: simplicial spaces of specialization chains

These examples compute the simplicial space of specialization chains
`TauCeti.specializationChainSpace X` for small spaces `X`.

* For the empty space every level is empty, and for a one-point space every level has exactly
  one simplex, so no simplex of positive degree is nondegenerate.
* For the two-point discrete space every chain is constant: discrete points have no proper
  specializations, so no edge is nondegenerate.
* For the Sierpiński space `Prop`, whose open point `True` specializes to the closed point
  `False`, there is exactly one nondegenerate edge `(True, False)` and no nondegenerate
  `2`-simplex. Deleting the vertex `True` of this edge changes the first vertex, so the
  first-vertex maps `TauCeti.specializationChainSpace.firstVertex` are not compatible with the face
  maps and do not form a simplicial augmentation.
-/

open CategoryTheory Opposite Simplicial Topology

universe u

namespace TauCeti

open specializationChainSpace

/-- Every level of the simplicial space of specialization chains of the empty space is empty. -/
example (X : Type u) [TopologicalSpace X] [IsEmpty X] (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((specializationChainSpace X).obj n) :=
  ⟨fun x ↦ isEmptyElim (x.val 0).ofTopology⟩

/-- Every level of the simplicial space of specialization chains of a one-point space has
exactly one simplex. -/
example (X : Type u) [TopologicalSpace X] [Unique X] (n : SimplexCategoryᵒᵖ) :
    Nonempty ((specializationChainSpace X).obj n) ∧
      Subsingleton ((specializationChainSpace X).obj n) :=
  ⟨⟨⟨fun _ ↦ default, mem_specializationChains_iff.2 fun _ _ _ ↦ specializes_rfl⟩⟩,
    ⟨fun _ _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- A one-point space has no nondegenerate specialization chain of positive degree. -/
example (X : Type u) [TopologicalSpace X] [Unique X] (n : ℕ) :
    SSet.nonDegenerate (specializationChainSpace X ⋙ forget TopCat) (n + 1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_nonDegenerate_iff_injective] at hx
  exact Fin.zero_ne_one (hx (Subsingleton.elim _ _))

/-- Every specialization chain in the two-point discrete space is constant. -/
example (n : SimplexCategoryᵒᵖ) (x : (specializationChainSpace Bool).obj n)
    (i : Fin (n.unop.len + 1)) : x.val i = x.val 0 :=
  (WithTopology.ofTopology_injective _ (specializes_of_le x (Fin.zero_le i)).eq).symm

/-- The two-point discrete space has no nondegenerate edge. -/
example : SSet.nonDegenerate (specializationChainSpace Bool ⋙ forget TopCat) 1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_nonDegenerate_iff_injective] at hx
  exact Fin.zero_ne_one (hx (WithTopology.ofTopology_injective _
    (specializes_of_le x (Fin.zero_le 1)).eq))

/-- The Sierpiński space has exactly one nondegenerate edge, namely `(True, False)`. -/
example : ∃! x : (specializationChainSpace Prop ⋙ forget TopCat) _⦋1⦌,
    x ∈ SSet.nonDegenerate (specializationChainSpace Prop ⋙ forget TopCat) 1 := by
  refine ⟨⟨![WithTopology.toTopology _ True, WithTopology.toTopology _ False],
    mem_specializationChains_iff.2 fun i j hij ↦ ?_⟩,
    (mem_nonDegenerate_iff_injective _).2 fun i j hij ↦ ?_, fun x (hx : x ∈ _) ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Topology.IsUpperSet.specializes_iff_le]
  · fin_cases i <;> fin_cases j <;> simp_all
  · rw [mem_nonDegenerate_iff_injective] at hx
    have h01 : (x.val 1).ofTopology → (x.val 0).ofTopology :=
      Topology.IsUpperSet.specializes_iff_le.1 (specializes_of_le x (Fin.zero_le 1))
    have hne : (x.val 0).ofTopology ≠ (x.val 1).ofTopology := fun h ↦
      Fin.zero_ne_one (hx (WithTopology.ofTopology_injective _ h))
    -- An edge with distinct vertices `a ⤳ b` in `Prop` must be `(True, False)`.
    have h0 : (x.val 0).ofTopology = True := by
      by_contra h
      exact hne (propext ⟨fun h' ↦ (h (eq_true h')).elim, h01⟩)
    have h1 : (x.val 1).ofTopology = False :=
      eq_false fun h ↦ hne (propext ⟨fun _ ↦ h, fun _ ↦ h0 ▸ trivial⟩)
    refine ext fun i ↦ ?_
    fin_cases i
    · exact WithTopology.ofTopology_injective _ h0
    · exact WithTopology.ofTopology_injective _ h1

/-- The Sierpiński space has no nondegenerate `2`-simplex: a chain with three pairwise distinct
vertices does not fit in a two-point space. -/
example : SSet.nonDegenerate (specializationChainSpace Prop ⋙ forget TopCat) 2 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_nonDegenerate_iff_injective] at hx
  have := Fintype.card_le_of_injective _
    ((WithTopology.ofTopology_injective (constructibleTopology Prop)).comp hx)
  simp at this

/-- Deleting the vertex `True` of the Sierpiński edge `(True, False)` leaves `False`, whereas the
first vertex of the edge is `True`. So the first-vertex maps do not commute with the face maps. -/
example (e : (specializationChainSpace Prop) _⦋1⦌) (h0 : (e.val 0).ofTopology = True)
    (h1 : (e.val 1).ofTopology = False) :
    firstVertex Prop (op ⦋0⦌) ((specializationChainSpace Prop).δ 0 e) ≠
      firstVertex Prop (op ⦋1⦌) e := by
  rw [firstVertex_apply, firstVertex_apply, δ_apply_coe]
  simp [h0, h1]

end TauCeti
