/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic

/-!
# Joins and full subcategories

A map from a simplicial join factors through a full subcategory exactly when its restrictions
to the two factors do, since every vertex of a join belongs to one factor.
-/

public section

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

variable {C K L : SSet.{u}} (P : C _⦋0⦌ → Prop)

/-- A map from a join lands in a full subcategory if its restrictions to both factors do. -/
lemma join.range_le_fullEnhancedSubcategory_iff (f : join K L ⟶ C) :
    Subcomplex.range f ≤ C.fullEnhancedSubcategory P ↔
      Subcomplex.range (join.inl K L ≫ f) ≤ C.fullEnhancedSubcategory P ∧
      Subcomplex.range (join.inr K L ≫ f) ≤ C.fullEnhancedSubcategory P := by
  simp only [SSet.range_le_fullEnhancedSubcategory_iff, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  refine ⟨fun h ↦ ⟨fun x ↦ h _, fun y ↦ h _⟩, fun ⟨hK, hL⟩ y ↦ ?_⟩
  by_cases hy : (join.univ K L).p.app _ y 0 = 0
  · have hy' : y ∈ (joinFiber (join.univ K L).p 0).obj _ := by
      rw [mem_joinFiber_iff]
      intro j
      fin_cases j
      exact hy
    rw [← join.inl_app_univ_left_app y hy']
    exact hK _
  · have hy' : y ∈ (joinFiber (join.univ K L).p 1).obj _ := by
      rw [mem_joinFiber_iff]
      intro j
      fin_cases j
      exact Fin.eq_one_of_ne_zero _ hy
    rw [← join.inr_app_univ_right_app y hy']
    exact hL _

end SSet
