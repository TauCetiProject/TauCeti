/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Restrict

/-!
# Composing modifications

Modifications are stable under composition. To find an isomorphism locus for a composite,
shrink an isomorphism locus of the second morphism until its entire preimage lies in an
isomorphism locus of the first. The dense-preimage condition in the definition ensures that
this shrinking remains dense, even for reducible or empty schemes.

The auxiliary results show that a modification pulls back every dense open to a dense open,
and that its isomorphism locus can be shrunk to have preimage in any prescribed dense open.

Conversely, if `f ≫ g` and `g` are modifications, so is `f`
(`TauCeti.AlgebraicGeometry.IsModification.of_comp`), and if `f ≫ g` is dominant and `g` is a
modification, then `f` is dominant (`TauCeti.AlgebraicGeometry.IsModification.isDominant_of_comp`).
No integrality, reducedness or Noetherian hypothesis is needed.

## References

* [Stacks Project, Definition 29.52.11](https://stacks.math.columbia.edu/tag/0AAZ).
-/

public section

open CategoryTheory MorphismProperty AlgebraicGeometry TopologicalSpace

namespace TauCeti.AlgebraicGeometry.IsModification

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y}

/-- The preimage of every dense open under a modification is dense. -/
theorem dense_preimage (hf : IsModification f) {V : Y.Opens} (hV : Dense (V : Set Y)) :
    Dense (f ⁻¹ᵁ V : Set X) := by
  obtain ⟨U, _, hfU, hiso⟩ := hf.exists_isIso_morphismRestrict
  have := Opens.isDominant_ι hfU
  have hd := (hV.preimage U.ι.isOpenEmbedding.isOpenMap).preimage
    (f ∣_ U).isOpenEmbedding.isOpenMap
  refine ((f ⁻¹ᵁ U).ι.denseRange.dense_image (f ⁻¹ᵁ U).ι.continuous hd).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (Scheme.Hom.mem_preimage f).mpr (by
    simpa only [Set.mem_preimage, SetLike.mem_coe, ← Scheme.Hom.comp_apply,
      morphismRestrict_ι] using hx)

/-- A modification has a dense isomorphism locus whose entire preimage lies in any prescribed
dense open of its source. -/
theorem exists_isIso_morphismRestrict_preimage_le (hf : IsModification f)
    {V : X.Opens} (hV : Dense (V : Set X)) :
    ∃ W : Y.Opens, Dense (W : Set Y) ∧ f ⁻¹ᵁ W ≤ V ∧ IsIso (f ∣_ W) := by
  obtain ⟨U, hU, _, hiso⟩ := hf.exists_isIso_morphismRestrict
  have := Opens.isDominant_ι hU
  let T := (f ⁻¹ᵁ U).ι ⁻¹ᵁ V
  let W := U.ι ''ᵁ ((f ∣_ U) ''ᵁ T)
  have hW : Dense (W : Set Y) :=
    U.ι.denseRange.dense_image U.ι.continuous <|
      (f ∣_ U).denseRange.dense_image (f ∣_ U).continuous <|
        hV.preimage (f ⁻¹ᵁ U).ι.isOpenEmbedding.isOpenMap
  have hWU : W ≤ U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hpre : f ⁻¹ᵁ W = (f ⁻¹ᵁ U) ⊓ V := by
    dsimp only [W]
    rw [← image_morphismRestrict_preimage, Scheme.Hom.preimage_image_eq,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  refine ⟨W, hW, hpre ▸ inf_le_right, ?_⟩
  exact IsZariskiLocalAtTarget.restrict_of_le (isomorphisms Scheme) hiso hWU

/-- The composite of two modifications is a modification. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsModification f] [hg : IsModification g] :
    IsModification (f ≫ g) where
  exists_isIso_morphismRestrict := by
    obtain ⟨V, hV, _, hfV⟩ := hf.exists_isIso_morphismRestrict
    obtain ⟨W, hW, hWV, hgW⟩ := hg.exists_isIso_morphismRestrict_preimage_le hV
    have hfW : IsIso (f ∣_ g ⁻¹ᵁ W) :=
      IsZariskiLocalAtTarget.restrict_of_le (isomorphisms Scheme) hfV hWV
    refine ⟨W, hW, ?_, ?_⟩
    · simpa only [Scheme.Hom.comp_preimage] using hf.dense_preimage (hg.dense_preimage hW)
    · rw [morphismRestrict_comp]
      exact IsIso.comp_isIso' hfW hgW

/-- **Cancellation.** If `f ≫ g` and `g` are modifications, so is `f`: it is proper because
`f ≫ g` is proper and `g` separated, and over the preimage under `g` of a dense open of `Z` over
which `f ≫ g` and `g` are isomorphisms, `f` is an isomorphism. -/
theorem of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [hfg : IsModification (f ≫ g)] [hg : IsModification g] :
    IsModification f := by
  have : IsProper f := IsProper.of_comp f g
  obtain ⟨V₁, hV₁, -, h₁⟩ := hfg.exists_isIso_morphismRestrict
  obtain ⟨V₂, hV₂, -, h₂⟩ := hg.exists_isIso_morphismRestrict
  have hfgV : IsIso ((f ≫ g) ∣_ (V₁ ⊓ V₂)) :=
    IsZariskiLocalAtTarget.restrict_of_le (isomorphisms Scheme) h₁ inf_le_left
  have hgV : IsIso (g ∣_ (V₁ ⊓ V₂)) :=
    IsZariskiLocalAtTarget.restrict_of_le (isomorphisms Scheme) h₂ inf_le_right
  have hV : Dense ((V₁ ⊓ V₂ : Z.Opens) : Set Z) := hV₁.inter_of_isOpen_left hV₂ V₁.isOpen
  refine ⟨⟨g ⁻¹ᵁ (V₁ ⊓ V₂), hg.dense_preimage hV, ?_, ?_⟩⟩
  · simpa only [Scheme.Hom.comp_preimage] using hfg.dense_preimage hV
  · have : IsIso (f ∣_ g ⁻¹ᵁ (V₁ ⊓ V₂) ≫ g ∣_ (V₁ ⊓ V₂)) := by
      rwa [← morphismRestrict_comp]
    exact IsIso.of_isIso_comp_right _ (g ∣_ (V₁ ⊓ V₂))

/-- If `f ≫ g` is dominant and `g` is a modification, then `f` is dominant: over the dense preimage
of an isomorphism locus of `g`, `f` is the restriction of `f ≫ g` up to an isomorphism. -/
theorem isDominant_of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant (f ≫ g)] [hg : IsModification g] :
    IsDominant f := by
  obtain ⟨V, _, hV, _⟩ := hg.exists_isIso_morphismRestrict
  have := Opens.isDominant_ι hV
  have : IsDominant (f ∣_ g ⁻¹ᵁ V ≫ g ∣_ V) := by
    rw [← morphismRestrict_comp]
    exact IsZariskiLocalAtTarget.restrict (P := @IsDominant) inferInstance V
  have : IsDominant (f ∣_ g ⁻¹ᵁ V) := IsDominant.of_comp_of_isOpenImmersion _ (g ∣_ V)
  have : IsDominant ((f ⁻¹ᵁ g ⁻¹ᵁ V).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact IsDominant.of_comp (f ⁻¹ᵁ g ⁻¹ᵁ V).ι f

/-- The morphism property of being a modification is stable under composition. -/
instance isStableUnderComposition : IsStableUnderComposition @IsModification where
  comp_mem _ _ _ _ := inferInstance

/-- Modifications contain identities and are stable under composition. -/
instance isMultiplicative : IsMultiplicative @IsModification where
  id_mem _ := inferInstance

end TauCeti.AlgebraicGeometry.IsModification
