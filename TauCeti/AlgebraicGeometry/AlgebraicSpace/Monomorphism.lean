/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Monomorphisms into the spectrum of a field

A monomorphism from a nonempty algebraic space to the spectrum of a field is an isomorphism.
This applies to the pullback of a representable monomorphism to a field-valued point whenever
the pullback has a point. An affine open of an étale atlas gives a cover of the field spectrum:
its self-pullback over the algebraic space is its self-pullback over the field, so étaleness
descends. The sheaf condition then gives a section of the monomorphism.

## References

* [Stacks Project, Lemma 67.10.8](https://stacks.math.columbia.edu/tag/06MG)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- A monomorphism from a nonempty algebraic space to the spectrum of a field is an isomorphism.
Nonemptiness is witnessed by a morphism from a nonempty scheme. -/
theorem IsAlgebraicSpace.isIso_of_mono_toSpec {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) {K : Type u} [Field K]
    (f : F ⟶ yoneda.obj (Spec (.of K))) [Mono f]
    {T : Scheme.{u}} [Nonempty T] (t : yoneda.obj T ⟶ F) : IsIso f := by
  obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  obtain ⟨x⟩ := ‹Nonempty T›
  have := ha.surjective_snd t
  obtain ⟨y, _⟩ := (ha.relativelyRepresentable.snd t).surjective x
  obtain ⟨i, v, _⟩ := U.affineCover.exists_eq (ha.relativelyRepresentable.fst' t y)
  let V := U.affineCover.X i
  let b : yoneda.obj V ⟶ F := yoneda.map (U.affineCover.f i) ≫ a
  have : Nonempty V := ⟨v⟩
  -- Use the affine open as an étale morphism into F.
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have hi : Etale (U.affineCover.f i) := inferInstance
  have hb : MorphismProperty.presheaf @Etale b :=
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.relative_map hi) ha.etale
  let p : V ⟶ Spec (.of K) := yoneda.preimage (b ≫ f)
  have hp : yoneda.map p = b ≫ f := yoneda.map_preimage _
  -- The two maps to the algebraic space agree exactly when their composites with f agree.
  have hmono : IsPullback b (𝟙 (yoneda.obj V)) f (b ≫ f) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have hsq : IsPullback (hb.rep.fst' b) (hb.rep.snd b) p p :=
    IsPullback.of_map_of_faithful yoneda (by
      simpa only [hp, Category.comp_id] using (hb.rep.isPullback' b).paste_vert hmono)
  have : Etale p :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq.flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ (hb.property_snd b)
  -- The local section agrees on overlaps by monicity, so it descends along p.
  have hcover := Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).1 hF.isSheaf).isSheafFor _ hcover
  obtain ⟨z, hz, _⟩ := Presieve.isSheafFor_singleton.1 hs (yonedaEquiv b) (by
    intro W p₁ p₂ e
    simp only [yonedaEquiv_naturality]
    apply congrArg yonedaEquiv
    apply (cancel_mono f).1
    simp only [Category.assoc, ← hp, ← Functor.map_comp, e])
  let s : yoneda.obj (Spec (.of K)) ⟶ F := yonedaEquiv.symm z
  have hsb : yoneda.map p ≫ s = b := yonedaEquiv.injective (by
    rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, hz])
  have hmap : (yoneda.map p ≫ s) ≫ f = yoneda.map p := by rw [hsb, hp]
  have he : yoneda.preimage (s ≫ f) = 𝟙 _ := by
    apply (cancel_epi p).1
    simpa only [Category.assoc, Functor.preimage_comp, Functor.preimage_map, Category.comp_id]
      using congrArg yoneda.preimage hmap
  have : IsSplitEpi f := .mk' ⟨s, by
    rw [← yoneda.map_preimage (s ≫ f), he]
    exact yoneda.map_id _⟩
  exact isIso_of_mono_of_isSplitEpi f

end TauCeti.AlgebraicGeometry.Spaces
