/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms

/-!
# Sections of morphisms of adic spaces

Being an open immersion can be checked locally on the source for a section `s : Y ⟶ X` of a morphism
`f : X ⟶ Y` of adic spaces. This fails for a general morphism, which can be an open immersion around
every point without being injective; a section is injective because `f` is a left inverse. The
inverse of `s` onto its image is the restriction of `f`.

## Main results

* `TauCeti.AdicSpace.isOpenImmersion_of_comp_eq_id_of_forall_exists_isOpenImmersion`: a section of
  a morphism of adic spaces is an open immersion as soon as it is one around every point.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.AdicSpace

open PreAdicSpace

universe u

variable {X Y : AdicSpace.{u}} {f : X ⟶ Y} {s : Y ⟶ X}

/-- **Sections that are open immersions locally are open immersions.** Let `s` be a section of a
morphism `f : X ⟶ Y` of adic spaces. If every point of `Y` lies in the image of a morphism `v`
such that `v ≫ s` is an open immersion, then `s` is an open immersion. -/
theorem isOpenImmersion_of_comp_eq_id_of_forall_exists_isOpenImmersion (hs : s ≫ f = 𝟙 Y)
    (h : ∀ y : Y.obj, ∃ (V : AdicSpace.{u}) (v : V ⟶ Y),
      y ∈ Set.range v.hom.base ∧ PreAdicSpace.IsOpenImmersion (v ≫ s).hom) :
    PreAdicSpace.IsOpenImmersion s.hom := by
  have hopen : IsOpen (Set.range s.hom.base) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨V, v, ⟨w, rfl⟩, hvs⟩ := h y
    refine ⟨Set.range (v ≫ s).hom.base, ?_, hvs.base_open.isOpen_range,
      ⟨w, comp_hom_base_apply v s w⟩⟩
    rintro _ ⟨w', rfl⟩
    exact ⟨_, (comp_hom_base_apply v s w').symm⟩
  let O : Opens X.obj := ⟨_, hopen⟩
  let ι := X.ofRestrict O
  have hιo : PreAdicSpace.IsOpenImmersion ι.hom := inferInstance
  have hrange : Set.range s.hom.base ⊆ Set.range ι.hom.base := (range_ofRestrict X O).ge
  let t := liftOfIsOpenImmersion ι s hrange
  have ht : t ≫ ι = s := liftOfIsOpenImmersion_fac _ _ _
  -- `ι ≫ f` is inverse to `t`: on the image of `v ≫ s` this is the section property
  have hι : ι ≫ f ≫ s = ι := by
    refine InducedCategory.Hom.ext (hom_ext_of_forall_exists_isOpenImmersion
      (X.restrict O).property.isSheafy fun x ↦ ?_)
    obtain ⟨y, hy⟩ : ι.hom.base x ∈ Set.range s.hom.base :=
      (range_ofRestrict X O).subset ⟨x, rfl⟩
    obtain ⟨V, v, ⟨w, rfl⟩, hvs⟩ := h y
    refine ⟨V.obj, (v ≫ t).hom, ?_, ⟨w, ?_⟩, ?_⟩
    · have hr : Set.range (v ≫ s).hom.base ⊆ Set.range ι.hom.base := by
        rw [comp_hom_base]
        exact (Set.range_comp_subset_range _ _).trans hrange
      rw [liftOfIsOpenImmersion_uniq ι (v ≫ s) hr (v ≫ t) (by rw [Category.assoc, ht])]
      infer_instance
    · refine hιo.base_open.injective ?_
      rw [← comp_hom_base_apply, Category.assoc, ht, comp_hom_base_apply, hy]
    · have : (v ≫ t) ≫ ι ≫ f ≫ s = (v ≫ t) ≫ ι := by
        rw [Category.assoc, reassoc_of% ht, reassoc_of% hs, Category.assoc, ht]
      exact congrArg InducedCategory.Hom.hom this
  have : IsIso t := ⟨ι ≫ f, by rw [reassoc_of% ht, hs],
    (cancel_mono ι).mp (by rw [Category.assoc, Category.assoc, ht, hι, Category.id_comp])⟩
  rw [← ht]
  infer_instance

end TauCeti.AdicSpace
