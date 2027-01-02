/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.OuterTriangle
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# A subdivided Kan parameter acts through equivalences

Every edge in an ordinal reindexing of a Kan complex splits on the left.
Applying this also to the splitting gives an inverse in the homotopy category.
Consequently a diagram indexed by the reindexed parameter in any quasicategory
lands in the core, even without a fibrancy hypothesis on the subdivision.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.ordinalSubdivision

variable (J : SimplexCategory ⥤ SimplexCategory) {K C : SSet.{u}} [KanComplex K]


/-- An edge of the subdivision admits a specified composite with a return edge. -/
theorem exists_return_edge {x y : ((ordinalSubdivision J).obj K) _⦋0⦌} (e : Edge x y) :
    ∃ g : Edge y x, Nonempty (Edge.CompStruct e g (Edge.id x)) := by
  obtain ⟨t, ht, ht'⟩ := exists_inverse_triangle J (K := K) e.edge
  rw [e.src_eq] at ht'
  have h₀ : ((ordinalSubdivision J).obj K).δ 1 (((ordinalSubdivision J).obj K).δ 0 t) = y :=
    (δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm.trans (by erw [ht, e.tgt_eq])
  have h₁ : ((ordinalSubdivision J).obj K).δ 0 (((ordinalSubdivision J).obj K).δ 0 t) = x :=
    (δ_comp_δ_self_apply (i := 0) t).trans (by erw [ht']; exact (Edge.id x).tgt_eq)
  exact ⟨Edge.mk _ h₀ h₁, ⟨Edge.CompStruct.mk t ht rfl ht'⟩⟩

open HomotopyCategory

/-- The image of each subdivided edge has invertible homotopy class in any target. -/
theorem isIso_homMk_map {x y : ((ordinalSubdivision J).obj K) _⦋0⦌} (e : Edge x y)
    (p : (ordinalSubdivision J).obj K ⟶ C) :
    IsIso (homMk (e.map p)) := by
  obtain ⟨g, ⟨s⟩⟩ := exists_return_edge J e
  obtain ⟨k, ⟨t⟩⟩ := exists_return_edge J g
  have h : homMk (e.map p) ≫ homMk (g.map p) = 𝟙 _ := by
    rw [homMk_comp_homMk (s.map p), Edge.map_id, homMk_id]
  have h' : homMk (g.map p) ≫ homMk (k.map p) = 𝟙 _ := by
    rw [homMk_comp_homMk (t.map p), Edge.map_id, homMk_id]
  have a : homMk (e.map p) = homMk (k.map p) := by
    rw [← Category.id_comp (homMk (k.map p)), ← h, Category.assoc, h', Category.comp_id]
  exact ⟨homMk (g.map p), h, by rwa [a]⟩

/-- In a quasicategory, any diagram indexed by the subdivision of a Kan complex
factors through the maximal subgroupoid. -/
theorem range_le_core [Quasicategory C]
    (p : (ordinalSubdivision J).obj K ⟶ C) :
    Subcomplex.range p ≤ C.core := by
  rw [range_le_core_iff]
  intro e
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  exact (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq
    (e := Edge.mk' (p.app _ e)) (e' := (Edge.mk' e).map p) rfl).2 (isIso_homMk_map J _ _)

end SSet.ordinalSubdivision
