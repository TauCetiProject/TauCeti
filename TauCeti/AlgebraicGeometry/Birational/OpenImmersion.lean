/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

/-!
# Open immersions into the source of a birational morphism

Let `f : X ⟶ Y` be separated with reduced source. If `f` is an open immersion on a dense
open of `X`, the preimage of its iso locus is dense. Under this density condition, a section
over *any* open of `Y` is an inverse there. In particular, the preimage of the iso locus is
the largest open of `X` on which `f` is an open immersion.

This source-side criterion applies to the morphism on the domain of definition of a birational
map, even when the schemes have several irreducible components.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y T : Scheme.{u}} [IsReduced X] (f : X ⟶ Y) [IsSeparated f]

/-- If `f` is an open immersion on a dense open, the preimage of its iso locus is dense. -/
theorem dense_preimage_isoLocus_of_isOpenImmersion_comp (i : T ⟶ X) [IsDominant i]
    [IsOpenImmersion (i ≫ f)] : Dense (f ⁻¹ᵁ f.isoLocus : Set X) := by
  have h := f.le_isoLocus_of_isDominant_of_comp_eq_ι ((i ≫ f).isoOpensRange.inv ≫ i)
    (by rw [Category.assoc, isoOpensRange_inv_comp])
  refine i.denseRange.mono ?_
  rintro _ ⟨x, rfl⟩
  exact h ⟨x, rfl⟩

/-- When the preimage of the iso locus is dense, an open lies in the iso locus precisely
when `f` admits a section over it. The section need not have dense image in `X`. -/
theorem le_isoLocus_iff_exists_section (hd : Dense (f ⁻¹ᵁ f.isoLocus : Set X)) {V : Y.Opens} :
    V ≤ f.isoLocus ↔ ∃ s : V.toScheme ⟶ X, s ≫ f = V.ι := by
  constructor
  · intro h
    exact ⟨_, f.liftOfRangeSubsetIsoLocus_comp V.ι (by rwa [Opens.range_ι])⟩
  rintro ⟨s, hs⟩
  let H := (isPullback_morphismRestrict f V).flip
  let t := H.lift s (𝟙 V.toScheme) (by simpa using hs)
  have ht : t ≫ (f ⁻¹ᵁ V).ι = s := H.lift_fst _ _ _
  refine f.le_isoLocus_iff.mpr ⟨t, ?_, H.lift_snd _ _ _⟩
  -- The two lifts of the map to Y agree over the iso locus, hence everywhere.
  rw [← cancel_mono (f ⁻¹ᵁ V).ι, Category.assoc, ht, Category.id_comp]
  refine (f.ext_of_dense_preimage_isoLocus ?_ ?_).symm
  · rw [Category.assoc, hs, morphismRestrict_ι]
  · rw [comp_preimage]
    exact hd.preimage (f ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap

/-- An open immersion into `X` remains an open immersion after composition with `f` exactly
when its composite lands in the iso locus, provided the latter has dense preimage. -/
theorem isOpenImmersion_comp_iff_of_dense_preimage_isoLocus
    (hd : Dense (f ⁻¹ᵁ f.isoLocus : Set X)) (i : T ⟶ X) [IsOpenImmersion i] :
    IsOpenImmersion (i ≫ f) ↔ i.opensRange ≤ f ⁻¹ᵁ f.isoLocus := by
  constructor
  · intro hi
    have hr := (f.le_isoLocus_iff_exists_section hd (V := (i ≫ f).opensRange)).mpr
      ⟨(i ≫ f).isoOpensRange.inv ≫ i, by rw [Category.assoc, isoOpensRange_inv_comp]⟩
    rintro _ ⟨x, rfl⟩
    exact hr ⟨x, rfl⟩
  · intro h
    have hr : Set.range i ⊆ Set.range (f ⁻¹ᵁ f.isoLocus).ι := by
      rw [Opens.range_ι]
      exact h
    rw [← IsOpenImmersion.lift_fac _ _ hr, Category.assoc]
    infer_instance

end AlgebraicGeometry.Scheme.Hom
