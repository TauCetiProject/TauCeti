/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Flat base change of scheme-theoretic images

The scheme-theoretic image of a quasi-compact morphism commutes with flat base change.
We prove this first as an equality of ideal sheaves, then construct the canonical
isomorphism between the image after base change and the base change of the image.
The isomorphism respects both the closed immersion and the map from the source.

In particular, schematic closures can be compared after localization or completion
without discarding nilpotents. No reducedness or Noetherian hypothesis is needed.

If the base change of the morphism is a closed immersion, then the base change of the map from the
source to the image is an isomorphism. This applies to a morphism which is a closed immersion over
an open of its target.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ker_eq_comap_of_isPullback_of_flat`: the ideal sheaf of the image
  commutes with flat base change.
* `AlgebraicGeometry.Scheme.Hom.imagePullbackIso`: the comparison of the image after base change
  with the base change of the image.
* `AlgebraicGeometry.Scheme.Hom.isIso_of_isPullback_toImage`: a quasi-compact morphism which becomes
  a closed immersion after a flat base change becomes an isomorphism onto the base change of its
  scheme-theoretic image.
* `AlgebraicGeometry.Scheme.Hom.isIso_toImage_morphismRestrict`: a quasi-compact morphism which is a
  closed immersion over an open `U` of its target is an isomorphism onto its scheme-theoretic image
  over `U`.

## References

* The Stacks Project, Tag 081I (flat base change of scheme-theoretic images).
-/

public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y X' Y' : Scheme.{u}}

/-- The ideal sheaf defining a scheme-theoretic image pulls back under flat base change
of a quasi-compact morphism. -/
theorem ker_eq_comap_of_isPullback_of_flat (f : X ⟶ Y) {g : Y' ⟶ Y}
    {p : X' ⟶ X} {f' : X' ⟶ Y'} (H : IsPullback p f' f g)
    [QuasiCompact f] [Flat g] : f'.ker = f.ker.comap g := by
  let a : X' ⟶ pullback f.imageι g :=
    pullback.lift (p ≫ f.toImage) f' (by simpa using H.w)
  have ha : IsPullback p a f.toImage (pullback.fst f.imageι g) := by
    have h : IsPullback p (a ≫ pullback.snd f.imageι g)
        (f.toImage ≫ f.imageι) g := by simpa [a] using H
    exact h.of_bot (by simp [a]) (.of_hasPullback _ _)
  have : IsSchemeTheoreticallyDominant a :=
    IsSchemeTheoreticallyDominant.of_isPullback ha
  calc
    f'.ker = (a ≫ pullback.snd f.imageι g).ker := by simp [a]
    _ = (pullback.snd f.imageι g).ker := a.ker_comp_of_isSchemeTheoreticallyDominant _
    _ = f.ker.comap g := by
      simpa only [Scheme.IdealSheafData.ker_subschemeι] using
        Scheme.IdealSheafData.ker_eq_comap_of_isPullback f.imageι
          (IsPullback.of_hasPullback f.imageι g).flip

/-- Let `f : X ⟶ Y` be quasi-compact and let `g ≫ i` be the base change of the factorization
`X ⟶ f.image ⟶ Y` of `f` along a flat morphism `u : Y' ⟶ Y`. If `g ≫ i` is a closed immersion, then
`g` is an isomorphism: over `Y'`, the source of `f` is its scheme-theoretic image. -/
theorem isIso_of_isPullback_toImage (f : X ⟶ Y) [QuasiCompact f] {Z : Scheme.{u}} {u : Y' ⟶ Y}
    [Flat u] {a : X' ⟶ X} {g : X' ⟶ Z} {b : Z ⟶ f.image} {i : Z ⟶ Y'}
    (hg : IsPullback a g f.toImage b) (hi : IsPullback b i f.imageι u)
    (h : IsClosedImmersion (g ≫ i)) : IsIso g := by
  have : Flat b := MorphismProperty.of_isPullback hi.flip ‹_›
  have : IsClosedImmersion i := MorphismProperty.of_isPullback hi inferInstance
  have : IsSchemeTheoreticallyDominant g := .of_isPullback hg
  have := IsClosedImmersion.of_comp_isClosedImmersion g i
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr g.ker_eq_bot

/-- If a quasi-compact morphism `f : X ⟶ Y` is a closed immersion over an open `U` of `Y`, then the
morphism from `X` to the scheme-theoretic image of `f` is an isomorphism over `U`. -/
theorem isIso_toImage_morphismRestrict (f : X ⟶ Y) [QuasiCompact f] (U : Y.Opens)
    [IsClosedImmersion (f ∣_ U)] : IsIso (f.toImage ∣_ f.imageι ⁻¹ᵁ U) := by
  have h : f.toImage ∣_ f.imageι ⁻¹ᵁ U ≫ f.imageι ∣_ U =
      (X.isoOfEq (by rw [← Scheme.Hom.comp_preimage, f.toImage_imageι])).hom ≫ f ∣_ U := by
    rw [← cancel_mono U.ι]
    simp
  exact f.isIso_of_isPullback_toImage (isPullback_morphismRestrict f.toImage _).flip
    (isPullback_morphismRestrict f.imageι U).flip (h ▸ inferInstance)

variable (f : X ⟶ Y) (g : Y' ⟶ Y) [QuasiCompact f] [Flat g]

/-- The scheme-theoretic image after flat base change is canonically the base change
of the scheme-theoretic image. -/
def imagePullbackIso : (pullback.snd f g).image ≅ pullback f.imageι g := by
  have h : (pullback.snd f g).imageι.ker = (pullback.snd f.imageι g).ker := by
    have h₁ := f.ker_eq_comap_of_isPullback_of_flat (IsPullback.of_hasPullback f g)
    have h₂ : (pullback.snd f.imageι g).ker = f.ker.comap g := by
      simpa only [Scheme.IdealSheafData.ker_subschemeι] using
        Scheme.IdealSheafData.ker_eq_comap_of_isPullback f.imageι
          (IsPullback.of_hasPullback f.imageι g).flip
    simpa only [Scheme.IdealSheafData.ker_subschemeι] using h₁.trans h₂.symm
  let l := IsClosedImmersion.lift (pullback.snd f.imageι g)
    (pullback.snd f g).imageι h.symm.le
  have : IsIso l := IsClosedImmersion.isIso_lift _ _ h.symm
  exact asIso l

/-- The comparison of images respects the closed immersions into the new target. -/
@[reassoc (attr := simp)]
theorem imagePullbackIso_hom_snd :
    (f.imagePullbackIso g).hom ≫ pullback.snd f.imageι g = (pullback.snd f g).imageι := by
  dsimp only [imagePullbackIso, asIso]
  exact IsClosedImmersion.lift_fac _ _ _

/-- The inverse comparison respects the closed immersions into the new target. -/
@[reassoc (attr := simp)]
theorem imagePullbackIso_inv_imageι :
    (f.imagePullbackIso g).inv ≫ (pullback.snd f g).imageι = pullback.snd f.imageι g := by
  rw [Iso.inv_comp_eq, imagePullbackIso_hom_snd]

/-- The comparison of images also respects the factorization of the base-changed morphism. -/
@[reassoc (attr := simp)]
theorem toImage_imagePullbackIso_hom :
    (pullback.snd f g).toImage ≫ (f.imagePullbackIso g).hom =
      pullback.lift (pullback.fst f g ≫ f.toImage) (pullback.snd f g)
        (by simp [pullback.condition]) := by
  apply (cancel_mono (pullback.snd f.imageι g)).mp
  simp

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- **Schematic images of ideal sheaves commute with flat base change** when the restriction of
`f` to the closed subscheme `I.subscheme` is quasi-compact. If `f' : U ⟶ V` is the base change of
`f : X ⟶ Y` along a flat morphism `iV : V ⟶ Y` and `I.subschemeι ≫ f` is quasi-compact, then
pulling the schematic image `I.map f` back along `iV` gives the schematic image along `f'` of the
inverse image `I.comap iU`. -/
theorem comap_map_of_isPullback_of_flat {X U V Y : Scheme.{u}} (I : X.IdealSheafData)
    {f : X ⟶ Y} {f' : U ⟶ V} {iU : U ⟶ X} (iV : V ⟶ Y) [Flat iV]
    [QuasiCompact (I.subschemeι ≫ f)] (H : IsPullback f' iU iV f) :
    (I.map f).comap iV = (I.comap iU).map f' :=
  ((I.subschemeι ≫ f).ker_eq_comap_of_isPullback_of_flat
    (I.isPullback_subschemeMap_comap f H.flip)).symm

/-- Along a flat monomorphism `f`, such as an open immersion or the inclusion of a generic fibre,
the inverse image of the schematic image of `V(I)` is `I` again, with its full scheme structure,
provided `V(I) ⟶ Y` is quasi-compact. -/
@[simp]
theorem comap_map_of_flat_of_mono {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y)
    [Flat f] [Mono f] [QuasiCompact (I.subschemeι ≫ f)] : (I.map f).comap f = I := by
  have h : IsPullback (𝟙 X) (𝟙 X) f f := .of_vert_isIso_mono ⟨by simp⟩
  simpa using I.comap_map_of_isPullback_of_flat f h

end AlgebraicGeometry.Scheme.IdealSheafData
