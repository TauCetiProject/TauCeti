/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Pseudofunctor
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Detection of invertible transformations by the homotopy category

The homotopy-category pseudofunctor on quasicategories is locally conservative.
For a fixed natural transformation, invertibility can be tested after passing
to homotopy categories.
-/

public section

open CategoryTheory MonoidalClosed Simplicial

universe u

namespace SSet

variable {X Y : QCat.{u}} {f g : X ⟶ Y}

namespace Homotopy

/-- Invertibility as a 2-cell is equivalence of the corresponding edge. -/
theorem isIso_homotopyClass₂_iff (H : Homotopy f.hom g.hom) :
    IsIso H.homotopyClass₂ ↔ ((ihomEdgeEquiv f.hom g.hom).symm H).IsEquivalence := by
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  constructor
  · rintro ⟨α, h, h'⟩
    obtain ⟨J, rfl⟩ := homotopyClass₂_surjective α
    exact ⟨_, (homotopyClass₂_comp_eq_id_iff H J).1 h, (homotopyClass₂_comp_eq_id_iff J H).1 h'⟩
  · rintro ⟨α, h, h'⟩
    obtain ⟨e, rfl⟩ := HomotopyCategory.homMk_surjective α
    let J := ihomEdgeEquiv g.hom f.hom e
    refine ⟨J.homotopyClass₂, (homotopyClass₂_comp_eq_id_iff H J).2 ?_,
      (homotopyClass₂_comp_eq_id_iff J H).2 ?_⟩
    · simpa only [J, Equiv.symm_apply_apply] using h
    · simpa only [J, Equiv.symm_apply_apply] using h'

/-- Invertibility as a 2-cell is detected componentwise. -/
theorem isIso_homotopyClass₂_iff_forall (H : Homotopy f.hom g.hom) :
    IsIso H.homotopyClass₂ ↔ ∀ x, (H.component x).IsEquivalence := by
  rw [isIso_homotopyClass₂_iff, Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  simp only [component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff]

end Homotopy

namespace QCat

/-- A natural transformation of quasicategories is invertible if and only if
the induced transformation on homotopy categories is invertible. -/
theorem isIso_iff_homotopyCategoryMap₂ (α : f ⟶ g) :
    IsIso α ↔ IsIso (homotopyCategoryMap₂ α).toNatTrans := by
  obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
  rw [Homotopy.isIso_homotopyClass₂_iff_forall, NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
      (h (HomotopyCategory.objEquiv x))
    rw [← H.homotopyCategoryMap₂_homotopyClass₂_app (HomotopyCategory.objEquiv x)] at hx
    exact hx
  · have hx := h (HomotopyCategory.mk x)
    rw [H.homotopyCategoryMap₂_homotopyClass₂_app] at hx
    exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 hx

end QCat

end SSet
