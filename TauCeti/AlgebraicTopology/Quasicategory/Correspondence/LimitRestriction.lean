/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join

/-!
# Detecting trivial fibrations of cone restrictions

A restriction along a monomorphism is a trivial fibration if and only if
it carries a given limit cone to a limit cone. This criterion also detects
when a partially specified limit diagram extends with no change on the
given subcomplex.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial

namespace SSet.slice

variable {C K L : SSet.{u}} [Quasicategory C] {p : K ⟶ C} {q : L ⟶ C}

/-- Compare a cone with the cone obtained by restricting its base. -/
lemma isLimit_map_iff_rlp_composite (i : L ⟶ K) [Mono i] (h : i ≫ p ≫ 𝟙 C = q)
    (c : (slice p) _⦋0⦌) :
    IsLimit q ((map i (𝟙 C) h).app _ c) ↔
      (monomorphisms SSet.{u}).rlp (map (p := (objEquiv c).val) (q := q)
        (i ≫ join.inr Δ[0] K) (𝟙 C)
        (by rw [Category.assoc, Category.comp_id, (objEquiv c).property, ← h,
          Category.comp_id])) := by
  let f := (objEquiv c).val
  let g := join.map (𝟙 Δ[0]) i ≫ f
  have e : (objEquiv ((map i (𝟙 C) h).app _ c)).val = g := by
    rw [objEquiv_map_app_coe, Category.comp_id]
  have he : join.inr Δ[0] L ≫ g ≫ 𝟙 C = q := by
    rw [← e, Category.comp_id, (objEquiv _).property]
  have hj : join.map (𝟙 Δ[0]) i ≫ f ≫ 𝟙 C = g := by rw [Category.comp_id]
  have ht := (map_mem_iff (monomorphisms SSet.{u}).rlp _ hj).2
    (rlp_map_of_leftAnodyneExtensions f (join.leftAnodyneExtensions_map_id_stdSimplex_zero i))
  rw [isLimit_iff_rlp_map_inr, rlp_map_iff_of_eq _ _ e _ he]
  constructor
  · intro hl
    have H := rlp_map_comp hj he ht hl
    simp only [join.inr_map] at H
    exact H
  · intro hl
    apply rlp_map_of_comp_left hj he ht
    simpa only [join.inr_map] using hl

/-- If a cone is limiting, restriction along a monomorphism preserves its
universal property exactly when the map of cone categories is a trivial fibration. -/
theorem IsLimit.isLimit_map_iff_rlp (i : L ⟶ K) [Mono i] (h : i ≫ p ≫ 𝟙 C = q)
    {c : (slice p) _⦋0⦌} (hc : IsLimit p c) :
    IsLimit q ((map i (𝟙 C) h).app _ c) ↔
      (monomorphisms SSet.{u}).rlp (map i (𝟙 C) h) := by
  rw [isLimit_map_iff_rlp_composite]
  rw [isLimit_iff_rlp_map_inr] at hc
  exact ⟨rlp_map_of_comp_left _ h hc, rlp_map_comp _ h hc⟩

/-- A trivial fibration of cone categories detects limit cones. -/
theorem isLimit_iff_of_rlp_map (i : L ⟶ K) [Mono i] (h : i ≫ p ≫ 𝟙 C = q)
    (ht : (monomorphisms SSet.{u}).rlp (map i (𝟙 C) h)) (c : (slice p) _⦋0⦌) :
    IsLimit p c ↔ IsLimit q ((map i (𝟙 C) h).app _ c) := by
  refine ⟨fun hc ↦ (hc.isLimit_map_iff_rlp i h).mpr ht, fun hc ↦ ?_⟩
  rw [isLimit_map_iff_rlp_composite] at hc
  rw [isLimit_iff_rlp_map_inr]
  exact rlp_map_of_comp_right _ h ht hc

end SSet.slice
