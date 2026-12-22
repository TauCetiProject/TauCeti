/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace

/-!
# Smoothness of the total space of a vector bundle

The total space `𝕍(E) = Spec_X (Sym E^∨)` of a finite locally free sheaf `E` of constant rank `r` on
a scheme `X` is smooth of relative dimension `r` over `X`
(`smoothOfRelativeDimension_totalSpaceScheme_hom`): locally on `X` it is the affine space `𝔸ʳ_X`.
For the sheaves of `FiniteLocallyFreeSheaf.FixedRank X r` this is an instance.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.18.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}}

/-- Smoothness of relative dimension `r` is local on the target. Instance search does not find
this. -/
private lemma isZariskiLocalAtTarget_smoothOfRelativeDimension (r : ℕ) :
    IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{u} r) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension r))

/-- Smoothness of relative dimension `r` is invariant under isomorphisms of affine schemes over
`X`. -/
private lemma smoothOfRelativeDimension_hom_of_iso {V W : AffineSchemeOver X} (e : V ≅ W) (r : ℕ)
    [h : SmoothOfRelativeDimension r W.hom] : SmoothOfRelativeDimension r V.hom := by
  have : IsIso e.hom.left := inferInstance
  have h' : SmoothOfRelativeDimension (0 + r) (e.hom.left ≫ W.hom) := inferInstance
  have hw : e.hom.left ≫ W.hom = V.hom := MorphismProperty.Over.w e.hom
  rwa [zero_add, hw] at h'

/-- **The total space of a vector bundle of rank `r` is smooth of relative dimension `r`.** -/
theorem smoothOfRelativeDimension_totalSpaceScheme_hom (E : FiniteLocallyFreeSheaf X) {r : ℕ}
    (hE : ∀ x, E.rank x = r) :
    SmoothOfRelativeDimension r ((totalSpaceScheme X).obj E).hom := by
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  refine (@IsZariskiLocalAtTarget.iff_of_openCover _
    (isZariskiLocalAtTarget_smoothOfRelativeDimension r) _ _ _ 𝒰).mpr fun i ↦ ?_
  obtain ⟨I, _, ⟨e⟩⟩ := h𝒰 i
  let e' : (FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj E ≅ free (𝒰.X i) I :=
    ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj _ E) ≪≫ e ≪≫ eqToIso (free_obj _ I).symm)
  obtain _ | ⟨⟨y⟩⟩ := isEmpty_or_nonempty (𝒰.X i)
  · exact ⟨fun x ↦ isEmptyElim ((𝒰.pullbackHom ((totalSpaceScheme X).obj E).hom i) x)⟩
  have hI : Nat.card I = r := by
    rw [← rank_free_apply I y,
      ← rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso e'), rank_pullback_apply, hE]
  have : SmoothOfRelativeDimension r (affineSpaceOver (𝒰.X i) I).hom := by
    rw [affineSpaceOver_hom]
    exact AffineSpace.smoothOfRelativeDimension_of_card_eq (𝒰.X i) hI
  exact smoothOfRelativeDimension_hom_of_iso
    (W := affineSpaceOver (𝒰.X i) I) (((totalSpaceSchemeBaseChangeIso (𝒰.f i)).app E).symm ≪≫
      (totalSpaceScheme (𝒰.X i)).mapIso e' ≪≫ totalSpaceFreeIso (𝒰.X i) I) r

/-- The total space of a finite locally free sheaf of fixed rank `r` is smooth of relative dimension
`r`. -/
instance smoothOfRelativeDimension_totalSpaceScheme_fixedRank {r : ℕ} (E : FixedRank X r) :
    SmoothOfRelativeDimension r ((totalSpaceScheme X).obj E.obj).hom :=
  smoothOfRelativeDimension_totalSpaceScheme_hom E.obj E.rank_apply

/-- The total space of a finite locally free sheaf of fixed rank is smooth. -/
instance smooth_totalSpaceScheme_fixedRank {r : ℕ} (E : FixedRank X r) :
    Smooth ((totalSpaceScheme X).obj E.obj).hom :=
  SmoothOfRelativeDimension.smooth r _

end TauCeti.AlgebraicGeometry
