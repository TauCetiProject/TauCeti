/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Normal
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import TauCeti.AlgebraicGeometry.SpecialFiber.Morphism
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Fiber
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Components

/-!
# Normalizations of scheme-theoretic images

Let `R` be a discrete valuation ring with fraction field `K` and residue field `k`, and let
`f : X ⟶ Y` be a morphism of schemes over `R`, with `X` normal, flat and proper over `R` and `Y`
locally Noetherian and separated over `R`. Suppose that `f_K` is a closed immersion and that `f_k`
is injective on geometric points. Then `f` need not be a closed immersion, but it identifies `X`
with the normalization of its scheme-theoretic image. This applies to the map from a normal flat
projective model of a flag variety to a Grassmannian which is induced by an integral Hodge
embedding, and it is the argument of [KPZ], §3.1.9.

The proof factors `f` as `X ⟶ f.image ⟶ Y`.

* The morphism `f` is finite, since `f_k` is quasi-finite
  (`TauCeti.isFinite_of_universallyInjective_specialFiber`).
* The morphism `X ⟶ f.image` is an isomorphism over the generic fibre of `Y`. This generic fibre is
  open in `Y`, and its preimage in the flat scheme `X` is dense. Hence `X ⟶ f.image` is a
  modification.
* A finite modification with normal source is the normalization of its target
  (`TauCeti.AlgebraicGeometry.IsModification.isIso_normalizationLift`).

The Hodge embedding is called *good* if `f` is a closed immersion. This is a stronger property: it
holds exactly when the image is normal, and exactly when `f_k` is a closed immersion
(`TauCeti.tfae_isClosedImmersion_of_genericFiber`). For instance, over `ℤ_p` the finite morphism
`𝔸¹ ⟶ 𝔸²`, `t ↦ (p t, t ^ p)` is a closed immersion on the generic fibre and universally injective
on the special fibre, but it is not a closed immersion, and its image is not normal.

Under these assumptions `f` is universally injective, by
`TauCeti.universallyInjective_iff_genericFiber_specialFiber`, so `X ⟶ f.image` is always a universal
homeomorphism, by `AlgebraicGeometry.Scheme.Hom.isUniversalHomeomorphism_toImage`. The
scheme-theoretic image is flat over `R` by
`AlgebraicGeometry.Scheme.Hom.flat_imageι_comp_of_flat_comp`, and `f` is determined by `f_K` by
`TauCeti.ext_of_genericFiberι_eq`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_toImage_morphismRestrict`: a quasi-compact morphism which is a
  closed immersion over an open `U` of its target is an isomorphism onto its scheme-theoretic image
  over `U`.
* `AlgebraicGeometry.Scheme.Hom.isModification_toImage`: if moreover the morphism is proper and the
  preimage of `U` is dense, it is a modification of its scheme-theoretic image.
* `TauCeti.isIso_genericFiberMapOfHom_toImage`: if `f_K` is a closed immersion, then `X` and the
  scheme-theoretic image of `f` have the same generic fibre.
* `TauCeti.existsUnique_iso_normalization_image`: `X` is the normalization of the scheme-theoretic
  image of `f`, by a unique isomorphism over it.
* `TauCeti.tfae_isClosedImmersion_of_genericFiber`: criteria for `f` to be a closed immersion.

## References

* [KPZ] M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, §3.1.9.
-/

public section

open CategoryTheory Limits IsLocalRing TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- If a quasi-compact morphism `f : X ⟶ Y` is a closed immersion over an open `U` of `Y`, then the
morphism from `X` to the scheme-theoretic image of `f` is an isomorphism over `U`. -/
theorem isIso_toImage_morphismRestrict [QuasiCompact f] (U : Y.Opens)
    [IsClosedImmersion (f ∣_ U)] : IsIso (f.toImage ∣_ f.imageι ⁻¹ᵁ U) := by
  have h : f.toImage ∣_ f.imageι ⁻¹ᵁ U ≫ f.imageι ∣_ U =
      (X.isoOfEq (by rw [← Scheme.Hom.comp_preimage, f.toImage_imageι])).hom ≫ f ∣_ U := by
    rw [← cancel_mono U.ι]
    simp
  have : IsClosedImmersion (f.toImage ∣_ f.imageι ⁻¹ᵁ U ≫ f.imageι ∣_ U) := h ▸ inferInstance
  have := IsClosedImmersion.of_comp_isClosedImmersion (f.toImage ∣_ f.imageι ⁻¹ᵁ U) (f.imageι ∣_ U)
  have : IsSchemeTheoreticallyDominant (f.toImage ∣_ f.imageι ⁻¹ᵁ U) :=
    .of_isPullback (isPullback_morphismRestrict f.toImage _).flip
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (Scheme.Hom.ker_eq_bot _)

/-- If a proper morphism `f : X ⟶ Y` is a closed immersion over an open `U` of `Y` whose preimage is
dense in `X`, then `X` is a modification of the scheme-theoretic image of `f`. -/
theorem isModification_toImage [IsProper f] {U : Y.Opens} (hU : Dense (f ⁻¹ᵁ U : Set X))
    [IsClosedImmersion (f ∣_ U)] : IsModification f.toImage := by
  have hp : f.toImage ⁻¹ᵁ f.imageι ⁻¹ᵁ U = f ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, f.toImage_imageι]
  refine ⟨f.imageι ⁻¹ᵁ U, ?_, hp ▸ hU, f.isIso_toImage_morphismRestrict U⟩
  refine (f.toImage.denseRange.dense_image f.toImage.continuous hU).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  rwa [← hp] at hx

end AlgebraicGeometry.Scheme.Hom

open AlgebraicGeometry

namespace TauCeti

/-- **The generic fibre of the image.** Let `f : X ⟶ Y` be a quasi-compact morphism over a ring `R`
and `K` a flat `R`-algebra. If the scalar extension `f_K` is a closed immersion, then the scalar
extension to `K` of the morphism from `X` to the scheme-theoretic image of `f` is an isomorphism. -/
theorem isIso_genericFiberMapOfHom_toImage {X Y : Scheme.{u}} {R K : Type u} [CommRing R]
    [CommRing K] [Algebra R K] [Module.Flat R K] (f : X ⟶ Y) {p : Y ⟶ Spec (.of R)}
    {q : X ⟶ Spec (.of R)} (hf : f ≫ p = q) [QuasiCompact f]
    (hK : IsClosedImmersion (genericFiberMapOfHom R K f hf)) :
    IsIso (genericFiberMapOfHom R K f.toImage ((f.toImage_imageι_assoc p).trans hf)) := by
  -- `f_K` is the composite of `g`, the scalar extension of `X ⟶ f.image`, and of `i`
  let g := genericFiberMapOfHom R K f.toImage ((f.toImage_imageι_assoc p).trans hf)
  let i := genericFiberMapOfHom R K f.imageι (toBase := p) rfl
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr ‹_›)
  have : IsSchemeTheoreticallyDominant g :=
    .of_isPullback (isPullback_genericFiberMapOfHom R K f.toImage _).flip
  have : IsClosedImmersion (g ≫ i) := by
    simpa only [g, i, ← genericFiberMapOfHom_comp, f.toImage_imageι]
  have : IsClosedImmersion i := MorphismProperty.of_isPullback
    (isPullback_genericFiberMapOfHom R K f.imageι rfl).flip inferInstance
  have := IsClosedImmersion.of_comp_isClosedImmersion g i
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr g.ker_eq_bot

variable {X Y : Scheme.{u}} {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing K] [Algebra R K] [IsFractionRing R K] (f : X ⟶ Y)
  {p : Y ⟶ Spec (.of R)} {q : X ⟶ Spec (.of R)} (hf : f ≫ p = q)

/-- Let `f : X ⟶ Y` be a proper morphism over a discrete valuation ring `R`, with `X` flat over
`R`. If the morphism of generic fibres is a closed immersion, then `X` is a modification of the
scheme-theoretic image of `f`. -/
theorem isModification_toImage_of_genericFiber [IsProper f] [Flat q]
    (hK : IsClosedImmersion (genericFiberMapOfHom R K f hf)) : IsModification f.toImage := by
  have := isOpenImmersion_genericFiberι R K p
  let U := (genericFiberι R K p).opensRange
  -- over the generic fibre of `Y`, the morphism `f` is the closed immersion `f_K`
  have : IsClosedImmersion (f ∣_ U) := by
    rw [MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
      (morphismRestrictOpensRange f (genericFiberι R K p)),
      ← (isPullback_genericFiberMapOfHom R K f hf).flip.isoPullback_inv_snd]
    infer_instance
  -- the generic fibre of the flat scheme `X` is dense in `X`
  have := isSchemeTheoreticallyDominant_genericFiberι R K (IsFractionRing.injective R K) q
  refine f.isModification_toImage (U := U) ((genericFiberι R K q).denseRange.mono ?_)
  rintro _ ⟨x, rfl⟩
  refine ⟨genericFiberMapOfHom R K f hf x, ?_⟩
  rw [← Scheme.Hom.comp_apply, genericFiberMapOfHom_genericFiberι, Scheme.Hom.comp_apply]

variable [IsNormalScheme X] [IsLocallyNoetherian Y] [Flat q]

/-- Let `f : X ⟶ Y` be a finite morphism over a discrete valuation ring `R`, with `X` normal and
flat over `R` and `Y` locally Noetherian. If the morphism of generic fibres is a closed immersion,
then there is exactly one isomorphism from `X` to the normalization of the scheme-theoretic image
of `f` in its generic residue fields that is compatible with the morphisms to the image. -/
theorem existsUnique_iso_normalization_image_of_isFinite [IsFinite f]
    (hK : IsClosedImmersion (genericFiberMapOfHom R K f hf)) :
    ∃! e : X ≅ f.image.fromGenericPointScheme.normalization,
      e.hom ≫ f.image.fromGenericPointScheme.fromNormalization = f.toImage := by
  have := isModification_toImage_of_genericFiber f hf hK
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hd := IsModification.isMaximallyDominating f.toImage
  refine ⟨asIso hd.normalizationLift, hd.normalizationLift_fromNormalization,
    fun e he ↦ Iso.ext (hd.eq_normalizationLift he)⟩

/-- **A model is the normalization of its image.** Let `f : X ⟶ Y` be a morphism over a discrete
valuation ring `R`, with `X` normal, proper and flat over `R` and `Y` locally Noetherian and
separated over `R`. If the morphism of generic fibres is a closed immersion and the morphism of
special fibres is universally injective, that is, injective on geometric points, then there is
exactly one isomorphism from `X` to the normalization of the scheme-theoretic image of `f` in its
generic residue fields that is compatible with the morphisms to the image. -/
theorem existsUnique_iso_normalization_image [IsProper q] [IsSeparated p]
    (hK : IsClosedImmersion (genericFiberMapOfHom R K f hf))
    (hk : UniversallyInjective (genericFiberMapOfHom R (ResidueField R) f hf)) :
    ∃! e : X ≅ f.image.fromGenericPointScheme.normalization,
      e.hom ≫ f.image.fromGenericPointScheme.fromNormalization = f.toImage :=
  have := isFinite_of_universallyInjective_specialFiber f hf hk
  existsUnique_iso_normalization_image_of_isFinite f hf hK

/-- **Criteria for a closed immersion.** Let `f : X ⟶ Y` be a finite morphism over a discrete
valuation ring `R`, with `X` normal and flat over `R` and `Y` locally Noetherian. Suppose that the
morphism of generic fibres is a closed immersion. Then `f` is a closed immersion if and only if the
morphism of special fibres is, if and only if the scheme-theoretic image of `f` is normal, if and
only if `X` maps isomorphically onto that image. -/
theorem tfae_isClosedImmersion_of_genericFiber [IsFinite f]
    (hK : IsClosedImmersion (genericFiberMapOfHom R K f hf)) :
    List.TFAE [IsClosedImmersion f,
      IsClosedImmersion (genericFiberMapOfHom R (ResidueField R) f hf),
      IsNormalScheme f.image,
      IsIso f.toImage] := by
  have := isModification_toImage_of_genericFiber f hf hK
  tfae_have 1 → 2 := fun h ↦
    MorphismProperty.of_isPullback (isPullback_genericFiberMapOfHom R _ f hf).flip h
  tfae_have 2 → 1 := fun hk ↦ (isClosedImmersion_iff_forall_fiberToSpecResidueField f).mpr
    (fiberToSpecResidueField_mem_of_genericFiber_of_specialFiber f hf _ hK hk)
  tfae_have 1 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 3 := fun _ ↦ .of_isOpenImmersion (inv f.toImage)
  tfae_have 3 → 4 := fun _ ↦ IsModification.isIso_of_isIntegralHom f.toImage
  tfae_have 4 → 1 := fun _ ↦ f.toImage_imageι ▸ inferInstance
  tfae_finish

end TauCeti
