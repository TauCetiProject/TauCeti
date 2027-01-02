/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace

/-!
# Smoothness and geometric integrality of the total space of a vector bundle

The total space `𝕍(E) = Spec_X (Sym E^∨)` of a finite locally free sheaf `E` of constant rank `r` on
a scheme `X` is smooth of relative dimension `r` over `X`
(`smoothOfRelativeDimension_totalSpaceScheme_hom`): locally on `X` it is the affine space `𝔸ʳ_X`.
For the sheaves of `FiniteLocallyFreeSheaf.FixedRank X r` this is an instance. Without the rank
condition the total space is still smooth over `X` (`smooth_totalSpaceScheme_hom`).

The projection is geometrically integral. The total space is reduced over a reduced base and
integral over an integral base.
This adapts the reduced and integral cases from the GromovWitten contributors'
[BundlePullbackFundamental](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/BundlePullbackFundamental.lean#L146-L184)
(Apache 2.0).

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.18.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}}

/-- A property of morphisms that is local on the target holds for the total space of `E` once it
holds for the affine spaces `𝔸(I; U) ⟶ U` over the opens `U` of `X` on which `E` is free on `I`:
over such an open the total space is that affine space. -/
private theorem totalSpaceScheme_hom_of_affineSpaceOver (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] (E : FiniteLocallyFreeSheaf X)
    (hP : ∀ (U : Scheme.{u}) (f : U ⟶ X) [IsOpenImmersion f] (I : Type u) [Finite I],
      ((FiniteLocallyFreeSheaf.pullback f).obj E ≅ free U I) → P (affineSpaceOver U I).hom) :
    P ((totalSpaceScheme X).obj E).hom := by
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := P) 𝒰).mpr fun i ↦ ?_
  obtain ⟨I, _, ⟨e⟩⟩ := h𝒰 i
  let e' : (FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj E ≅ free (𝒰.X i) I :=
    ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj _ E) ≪≫ e ≪≫ eqToIso (free_obj _ I).symm)
  -- Over `𝒰.X i` the total space is the affine space, and `P` is invariant under this
  -- isomorphism.
  let t := ((totalSpaceSchemeBaseChangeIso (𝒰.f i)).app E).symm ≪≫
    (totalSpaceScheme (𝒰.X i)).mapIso e' ≪≫ totalSpaceFreeIso (𝒰.X i) I
  have ht := (MorphismProperty.cancel_left_of_respectsIso (P := P) t.hom.left
    (affineSpaceOver (𝒰.X i) I).hom).mpr (hP _ (𝒰.f i) I e')
  rwa [MorphismProperty.Over.w t.hom] at ht

/-- **The total space of a vector bundle of rank `r` is smooth of relative dimension `r`.** -/
theorem smoothOfRelativeDimension_totalSpaceScheme_hom (E : FiniteLocallyFreeSheaf X) {r : ℕ}
    (hE : ∀ x, E.rank x = r) :
    SmoothOfRelativeDimension r ((totalSpaceScheme X).obj E).hom := by
  refine totalSpaceScheme_hom_of_affineSpaceOver (@SmoothOfRelativeDimension r) E
    fun U _ _ I _ e ↦ ?_
  rw [affineSpaceOver_hom]
  obtain _ | ⟨⟨y⟩⟩ := isEmpty_or_nonempty U
  · exact ⟨fun x ↦ isEmptyElim ((𝔸(I; U) ↘ U) x)⟩
  have hI : Nat.card I = r := by
    rw [← rank_free_apply I y,
      ← rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso e),
      rank_pullback_apply, hE]
  exact AffineSpace.smoothOfRelativeDimension_of_card_eq U hI

/-- The total space of a finite locally free sheaf of fixed rank `r` is smooth of relative dimension
`r`. -/
instance smoothOfRelativeDimension_totalSpaceScheme_fixedRank {r : ℕ} (E : FixedRank X r) :
    SmoothOfRelativeDimension r ((totalSpaceScheme X).obj E.obj).hom :=
  smoothOfRelativeDimension_totalSpaceScheme_hom E.obj E.rank_apply

/-- **The total space of a vector bundle is smooth.** -/
instance smooth_totalSpaceScheme_hom (E : FiniteLocallyFreeSheaf X) :
    Smooth ((totalSpaceScheme X).obj E).hom := by
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth.{u} (Q := @RingHom.Smooth)
  refine totalSpaceScheme_hom_of_affineSpaceOver @Smooth E fun U _ _ I _ _ ↦ ?_
  rw [affineSpaceOver_hom]
  exact SmoothOfRelativeDimension.smooth (Nat.card I) (𝔸(I; U) ↘ U)

/-- The projection of a vector bundle is geometrically integral, since locally on the base
it is the projection of an affine space. -/
instance geometricallyIntegral_totalSpaceScheme_hom (E : FiniteLocallyFreeSheaf X) :
    GeometricallyIntegral ((totalSpaceScheme X).obj E).hom := by
  refine totalSpaceScheme_hom_of_affineSpaceOver @GeometricallyIntegral E fun U _ _ I _ _ ↦ ?_
  exact (inferInstance : GeometricallyIntegral (𝔸(I; U) ↘ U))

/-- The total space of a vector bundle over a reduced scheme is reduced. -/
instance isReduced_totalSpaceScheme_left [IsReduced X] (E : FiniteLocallyFreeSheaf X) :
    IsReduced ((totalSpaceScheme X).obj E).left :=
  (totalSpaceProj E).isReduced_of_smooth

/-- The total space of a vector bundle over an integral scheme is integral. -/
instance isIntegral_totalSpaceScheme_left [IsIntegral X] (E : FiniteLocallyFreeSheaf X) :
    IsIntegral ((totalSpaceScheme X).obj E).left := by
  let p := totalSpaceProj E
  have : IrreducibleSpace ((totalSpaceScheme X).obj E).left :=
    GeometricallyIrreducible.irreducibleSpace p p.isOpenMap
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end TauCeti.AlgebraicGeometry
