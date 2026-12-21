/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Product

/-!
# Products of categorical equivalences

Products of categorical equivalences are categorical equivalences, with quasi-inverse the
product of the quasi-inverses and natural equivalences assembled componentwise. This includes
the empty product and applies to the Segal decompositions of monoidal quasicategories.
-/

public section

universe u v

open CategoryTheory Limits MonoidalClosed

namespace SSet.QCat

variable {ι : Type v} {X Y : ι → SSet.{u}}
  [HasProduct X] [HasProduct Y] [∀ i, Quasicategory (X i)] [∀ i, Quasicategory (Y i)]

/-- Products of naturally isomorphic functors are naturally isomorphic in the bicategory of
quasicategories. -/
lemma nonempty_iso_piMap {f g : ∀ i, (⟨X i, inferInstance⟩ : QCat) ⟶ ⟨Y i, inferInstance⟩}
    (h : ∀ i, Nonempty (f i ≅ g i)) :
    Nonempty ((ObjectProperty.homMk (Limits.Pi.map fun i ↦ (f i).hom) :
      (⟨∏ᶜ X, inferInstance⟩ : QCat) ⟶ ⟨∏ᶜ Y, inferInstance⟩) ≅
      ObjectProperty.homMk (Limits.Pi.map fun i ↦ (g i).hom)) := by
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_forall_comp_π
    (f := Limits.Pi.map fun i ↦ (f i).hom) (g := Limits.Pi.map fun i ↦ (g i).hom) (fun i ↦ by
      obtain ⟨e, he⟩ := exists_isEquivalence_of_iso (h i).some
      let e' := e.map ((pre (Pi.π X i)).app (Y i))
      have h₀ := pre_app_app_ihomObj₀Equiv_symm (Pi.π X i) (f i).hom
      have h₁ := pre_app_app_ihomObj₀Equiv_symm (Pi.π X i) (g i).hom
      rw [Limits.Pi.map_π, Limits.Pi.map_π]
      exact ⟨e'.ofEq h₀ h₁, (Edge.isEquivalence_ofEq_iff h₀ h₁).2 (he.map _)⟩)
  exact nonempty_iso_of_isEquivalence hα

/-- A product of categorical equivalences is a categorical equivalence. -/
theorem IsCategoricalEquivalence.piMap
    {f : ∀ i, (⟨X i, inferInstance⟩ : QCat) ⟶ ⟨Y i, inferInstance⟩}
    (hf : ∀ i, IsCategoricalEquivalence (f i)) :
    IsCategoricalEquivalence (X := ⟨∏ᶜ X, inferInstance⟩) (Y := ⟨∏ᶜ Y, inferInstance⟩)
      (ObjectProperty.homMk (Limits.Pi.map fun i ↦ (f i).hom)) := by
  choose e he using fun i ↦ (isCategoricalEquivalence_iff_exists_equivalence _).mp (hf i)
  have h : (fun i ↦ (e i).hom) = f := funext he
  subst f
  obtain ⟨a⟩ := nonempty_iso_piMap (fun i ↦ ⟨(e i).unit⟩)
  obtain ⟨b⟩ := nonempty_iso_piMap (fun i ↦ ⟨(e i).counit⟩)
  apply (isCategoricalEquivalence_iff_exists_equivalence _).2
  refine ⟨.mkOfAdjointifyCounit (g := ObjectProperty.homMk (Limits.Pi.map fun i ↦ (e i).inv.hom))
    (eqToIso ?_ ≪≫ a ≪≫ eqToIso ?_) (eqToIso ?_ ≪≫ b ≪≫ eqToIso ?_), rfl⟩
  all_goals ext : 1
  -- The identities and composites in `QCat` have the underlying simplicial maps of the
  -- full subcategory, so the product equations apply to them.
  · exact (Limits.Pi.map_id (f := X)).symm
  · exact (Limits.Pi.map_comp_map (fun i ↦ (e i).hom.hom) (fun i ↦ (e i).inv.hom)).symm
  · exact Limits.Pi.map_comp_map (fun i ↦ (e i).inv.hom) (fun i ↦ (e i).hom.hom)
  · exact Limits.Pi.map_id (f := Y)

end SSet.QCat
