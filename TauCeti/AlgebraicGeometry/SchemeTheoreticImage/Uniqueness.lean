/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.LocallyClosed
public import TauCeti.AlgebraicGeometry.Morphisms.Immersion

/-!
# Uniqueness of locally closed scheme images

A quasi-compact morphism with locally closed image has a canonical scheme image,
including its nilpotents. Any factorization as a surjective, scheme-theoretically
dominant morphism followed by an immersion identifies that intermediate scheme with
the canonical image. This characterization lets one compare locally closed scheme images
without choosing the same open and closed factorization of their immersions. In particular the
source of the morphism is its own scheme image exactly when the morphism is an immersion
(`AlgebraicGeometry.Scheme.Hom.isIso_toLocallyClosedImage_iff`).

In particular, flat base change preserves these factorizations, so the locally closed scheme image
commutes with flat base change
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_locallyClosedImage`). This gives the
field-extension comparisons for orbit schemes. Schematic dominance retains nonreduced scheme
structures.

## References

* The Stacks Project, Tag 01R5 (scheme-theoretic images and flat base change).
* J. S. Milne, *Algebraic Groups* (2017), §§7.c–7.f (orbit schemes).
-/

public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)
  (h : IsLocallyClosed (Set.range f))

section Factorization

variable [QuasiCompact f]

/-- A surjective, schematically dominant factorization through an immersion identifies
its intermediate scheme with the locally closed scheme image. -/
def locallyClosedImageIsoOfFactorization (p : X ⟶ Z) (i : Z ⟶ Y)
    [Surjective p] [IsSchemeTheoreticallyDominant p] [IsImmersion i]
    (fac : p ≫ i = f) : f.locallyClosedImage h ≅ Z := by
  let ha := i.existsUnique_lift_of_surjective_of_isSchemeTheoreticallyDominant
    (f.locallyClosedImageι h) (f.toLocallyClosedImage h) p
    (fac.trans (f.toLocallyClosedImage_locallyClosedImageι h).symm)
  let hb :=
    (f.locallyClosedImageι h).existsUnique_lift_of_surjective_of_isSchemeTheoreticallyDominant
      i p (f.toLocallyClosedImage h)
      ((f.toLocallyClosedImage_locallyClosedImageι h).trans fac.symm)
  exact ⟨ha.exists.choose, hb.exists.choose,
    (cancel_mono (f.locallyClosedImageι h)).mp (by
      simp [ha.exists.choose_spec, hb.exists.choose_spec]),
    (cancel_mono i).mp (by simp [ha.exists.choose_spec, hb.exists.choose_spec])⟩

/-- The comparison is over the original target. -/
@[reassoc (attr := simp)]
theorem locallyClosedImageIsoOfFactorization_hom_ι (p : X ⟶ Z) (i : Z ⟶ Y)
    [Surjective p] [IsSchemeTheoreticallyDominant p] [IsImmersion i]
    (fac : p ≫ i = f) :
    (f.locallyClosedImageIsoOfFactorization h p i fac).hom ≫ i =
      f.locallyClosedImageι h := by
  dsimp only [locallyClosedImageIsoOfFactorization]
  exact (i.existsUnique_lift_of_surjective_of_isSchemeTheoreticallyDominant
    (f.locallyClosedImageι h) (f.toLocallyClosedImage h) p
    (fac.trans (f.toLocallyClosedImage_locallyClosedImageι h).symm)).exists.choose_spec

/-- The inverse comparison also respects the immersion. -/
@[reassoc (attr := simp)]
theorem locallyClosedImageIsoOfFactorization_inv_ι (p : X ⟶ Z) (i : Z ⟶ Y)
    [Surjective p] [IsSchemeTheoreticallyDominant p] [IsImmersion i]
    (fac : p ≫ i = f) :
    (f.locallyClosedImageIsoOfFactorization h p i fac).inv ≫
      f.locallyClosedImageι h = i := by
  rw [Iso.inv_comp_eq, locallyClosedImageIsoOfFactorization_hom_ι]

/-- The comparison carries the canonical image factorization to the supplied one. -/
@[reassoc (attr := simp)]
theorem toLocallyClosedImage_isoOfFactorization_hom (p : X ⟶ Z) (i : Z ⟶ Y)
    [Surjective p] [IsSchemeTheoreticallyDominant p] [IsImmersion i]
    (fac : p ≫ i = f) :
    f.toLocallyClosedImage h ≫ (f.locallyClosedImageIsoOfFactorization h p i fac).hom = p := by
  apply (cancel_mono i).mp
  simp [fac]

/-- The canonical map from the source of `f` to its locally closed scheme image is an isomorphism if
and only if `f` is an immersion. -/
theorem isIso_toLocallyClosedImage_iff : IsIso (f.toLocallyClosedImage h) ↔ IsImmersion f :=
  ⟨fun _ ↦ f.toLocallyClosedImage_locallyClosedImageι h ▸ inferInstance, fun _ ↦
    .of_isIso_fac_right
      (f.toLocallyClosedImage_isoOfFactorization_hom h (𝟙 X) f (Category.id_comp f))⟩

/-- **Locally closed scheme images commute with flat base change.** Let `f'` be the base change of a
quasi-compact morphism `f` along a flat morphism `p`, and suppose that both have locally closed
range. Then a morphism `π` between the scheme images exhibits the inclusion of the image of `f'` as
the base change of the inclusion of the image of `f`, and the map from the source of `f'` onto its
image as the base change of the one of `f`. -/
theorem exists_isPullback_locallyClosedImage {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {a : X' ⟶ X}
    {p : Y' ⟶ Y} [Flat p] (sq : IsPullback f' a p f) (h' : IsLocallyClosed (Set.range f')) :
    ∃ π : f'.locallyClosedImage h' ⟶ f.locallyClosedImage h,
      IsPullback (f'.locallyClosedImageι h') π p (f.locallyClosedImageι h) ∧
        IsPullback (f'.toLocallyClosedImage h') a π (f.toLocallyClosedImage h) := by
  have : QuasiCompact f' := MorphismProperty.of_isPullback sq.flip inferInstance
  let ι := f.locallyClosedImageι h
  -- The base change of the image, with the base change `t` of the map onto it.
  let t : X' ⟶ pullback p ι := pullback.lift f' (a ≫ f.toLocallyClosedImage h) (by simp [ι, sq.w])
  have ht : IsPullback t a (pullback.snd p ι) (f.toLocallyClosedImage h) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p ι)
    simpa [t, ι] using sq
  have : Surjective t := MorphismProperty.of_isPullback ht.flip inferInstance
  have : IsSchemeTheoreticallyDominant t := .of_isPullback ht.flip
  -- Both factorizations of `f'` present its locally closed image.
  let e := f'.locallyClosedImageIsoOfFactorization h' t (pullback.fst p ι) (pullback.lift_fst _ _ _)
  exact ⟨e.hom ≫ pullback.snd p ι,
    (IsPullback.of_hasPullback p ι).of_iso e.symm (.refl _) (.refl _) (.refl _)
      (by simp [e]) (by simp) (by simp) (by simp [ι]),
    ht.of_iso (.refl _) e.symm (.refl _) (.refl _)
      (by simp [e, Iso.comp_inv_eq]) (by simp) (by simp) (by simp)⟩

end Factorization

end AlgebraicGeometry.Scheme.Hom
