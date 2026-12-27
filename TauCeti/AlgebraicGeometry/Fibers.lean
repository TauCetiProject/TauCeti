/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Generic and special fibres

For a scheme over a ring `R`, this file defines its scalar-extension fibre along a ring map
`R → K`. For a local ring, it also defines the special fibre obtained by base change to the
residue field. The projection identities and pullback witnesses expose the defining squares.

When `R` is a discrete valuation ring and `K` is a fraction ring, the generic fibre is an open
subscheme of the total space. The special fibre over any local ring is a closed subscheme.

For a domain, the generic fibre is canonically isomorphic to Mathlib's scheme-theoretic fibre at
the generic point, so its image in the total space is the preimage of the generic point
(`TauCeti.range_genericFiberι`). Iterated scalar extension is also canonically isomorphic to
direct scalar extension, compatibly with both pullback projections. Along an `R`-algebra map
`φ : K → L`, the scalar extension to `L` is the base change along `Spec φ` of the scalar extension
to `K`, through the comparison map `TauCeti.genericFiberMap` (`TauCeti.isPullback_genericFiberMap`).
Comparison maps compose contravariantly (`TauCeti.genericFiberMap_comp`), so the `R`-algebra
automorphisms of `K` act on the scalar extension to `K` by automorphisms over the total space,
reversing composition (`TauCeti.genericFiberAut`).

A morphism `f : X' ⟶ X` of schemes over `R` extends to `f_K : X'_K ⟶ X_K`
(`TauCeti.genericFiberMapOfHom`), which exhibits `X'_K` as the fibre product `X' ×_X X_K`
(`TauCeti.isPullback_genericFiberMapOfHom`). It is functorial in `f` and commutes with the
comparison maps (`TauCeti.genericFiberMap_genericFiberMapOfHom`), hence with the action of
`Aut_R(K)`. The tower isomorphism `(X_K)_L ≅ X_L` is natural in the `K`-algebra `L`
(`TauCeti.genericFiberMap_genericFiberTowerIso_hom`).
-/

public section

noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry IsLocalRing

namespace TauCeti

universe u

/-- The scalar extension of a scheme over `R` to a ring `K`, regarded as a scheme over `K`.
When `K` is a fraction field of `R`, this is the generic fibre. -/
noncomputable abbrev genericFiber (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    Over (Spec (.of K)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj (Over.mk toBase)

/-- The canonical morphism from the scalar-extended fibre to the original total space. -/
noncomputable abbrev genericFiberι (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    (genericFiber R K toBase).left ⟶ X :=
  pullback.fst toBase (Spec.map (CommRingCat.ofHom (algebraMap R K)))

/-- The special fibre of a scheme over a local ring, as a scheme over the residue field. -/
noncomputable abbrev specialFiber (R : Type u) [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) : Over (Spec (.of (ResidueField R))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))).obj
    (Over.mk toBase)

/-- The canonical morphism from the special fibre to the total space. -/
noncomputable abbrev specialFiberι (R : Type u) [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) : (specialFiber R toBase).left ⟶ X :=
  pullback.fst toBase (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))

/-- The structure morphism of the generic fibre is the second projection of its defining
pullback square. -/
@[simp]
lemma genericFiber_hom (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    (genericFiber R K toBase).hom =
      pullback.snd toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) := rfl

/-- The structure morphism of the special fibre is the second projection of its defining
pullback square. -/
@[simp]
lemma specialFiber_hom (R : Type u) [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    (specialFiber R toBase).hom =
      pullback.snd toBase
        (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))) := rfl

/-- The generic-fibre projections satisfy their defining commutativity identity. -/
@[reassoc (attr := simp)]
lemma genericFiberι_toBase (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    genericFiberι R K toBase ≫ toBase =
      (genericFiber R K toBase).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R K)) :=
  pullback.condition

/-- The special-fibre projections satisfy their defining commutativity identity. -/
@[reassoc (attr := simp)]
lemma specialFiberι_toBase (R : Type u) [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    specialFiberι R toBase ≫ toBase =
      (specialFiber R toBase).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) :=
  pullback.condition

/-- The square defining the generic fibre is a pullback. -/
lemma isPullback_genericFiber (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    IsPullback (genericFiberι R K toBase) (genericFiber R K toBase).hom toBase
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  rw [genericFiber_hom]
  exact IsPullback.of_hasPullback _ _

/-- The square defining the special fibre is a pullback. -/
lemma isPullback_specialFiber (R : Type u) [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    IsPullback (specialFiberι R toBase) (specialFiber R toBase).hom toBase
      (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))) := by
  rw [specialFiber_hom]
  exact IsPullback.of_hasPullback _ _

/-- The morphism from the spectrum of a DVR's fraction ring is an open immersion. -/
lemma isOpenImmersion_Spec_map_fractionRing (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing K] [Algebra R K] [IsFractionRing R K] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let : IsLocalization.Away ϖ K :=
    hϖ.isLocalizationAway_fractionRing
  exact IsOpenImmersion.of_isLocalization ϖ

/-- The morphism from the spectrum of a local ring's residue field is a closed immersion. -/
lemma isClosedImmersion_Spec_map_residue (R : Type u) [CommRing R] [IsLocalRing R] :
    IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))) := by
  apply IsClosedImmersion.spec_of_surjective
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective (R := R) y
  exact ⟨x, by simp [ResidueField.algebraMap_eq]⟩

/-- The generic fibre of a scheme over a discrete valuation ring is an open subscheme of the
total space. -/
lemma isOpenImmersion_genericFiberι (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    IsOpenImmersion (genericFiberι R K toBase) := by
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    isOpenImmersion_Spec_map_fractionRing R K
  exact inferInstance

/-- The special fibre of a scheme over a local ring is a closed subscheme of the total space. -/
lemma isClosedImmersion_specialFiberι (R : Type u) [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    IsClosedImmersion (specialFiberι R toBase) := by
  let : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))) :=
    isClosedImmersion_Spec_map_residue R
  exact inferInstance

/-- The special fibre of a morphism locally of finite presentation is locally of finite
presentation over the residue field. -/
instance locallyOfFinitePresentation_specialFiber_hom {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation toBase] :
    LocallyOfFinitePresentation (specialFiber R toBase).hom := by
  rw [specialFiber_hom]
  infer_instance

/-- The special fibre of a proper scheme over a local ring is proper over its residue field. -/
instance isProper_specialFiber_over {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsProper toBase] :
    IsProper ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R))) := by
  rw [OverClass.fromOver_over, specialFiber_hom]
  infer_instance

section GenericPoint

variable (R : CommRingCat.{u}) (K : Type u) [IsDomain R]
variable [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- A chosen fraction ring of a domain is isomorphic to the residue field at its generic prime.

The generic prime of `Spec R` is represented here by the zero ideal. Mathlib's
`genericPoint_eq_bot_of_affine` identifies this point with `genericPoint (Spec R)`. -/
private noncomputable def fractionRingEquivResidueFieldGenericPrime :
    K ≃+* (Spec R).residueField (⟨⊥, inferInstance⟩ : Spec R) :=
  (IsFractionRing.ringEquivOfRingEquiv (K := K)
      (L := (⊥ : Ideal R).ResidueField) (.refl R)).trans
    (Scheme.Spec.residueFieldIso R
      (⟨⊥, inferInstance⟩ : Spec R)).commRingCatIsoToRingEquiv.symm

/-- The fraction-ring equivalence at the generic prime respects the maps from the domain. -/
@[simp]
private lemma fractionRingEquivResidueFieldGenericPrime_algebraMap (r : R) :
    fractionRingEquivResidueFieldGenericPrime R K (algebraMap R K r) =
      (Scheme.Spec.residueFieldIso R (⟨⊥, inferInstance⟩ : Spec R)).inv
        (algebraMap R (⊥ : Ideal R).ResidueField r) := by
  -- `Iso.commRingCatIsoToRingEquiv` has no `symm`-application lemma, so it is unfolded here,
  -- as in `Mathlib/Algebra/Category/Ring/Constructions.lean`.
  simp [fractionRingEquivResidueFieldGenericPrime, Iso.commRingCatIsoToRingEquiv]

/-- The spectrum of a chosen fraction ring is isomorphic to the spectrum of the residue field at
the generic prime. -/
private noncomputable def specFractionRingIsoResidueFieldGenericPrime :
    Spec (.of K) ≅
      Spec (.of ((Spec R).residueField (⟨⊥, inferInstance⟩ : Spec R))) :=
  Scheme.Spec.mapIso
    (fractionRingEquivResidueFieldGenericPrime R K).toCommRingCatIso.symm.op

/-- The spectrum isomorphism from the fraction ring to the generic residue field commutes with
the two canonical maps to `Spec R`. -/
@[reassoc (attr := simp)]
private lemma specFractionRingIsoResidueFieldGenericPrime_hom_fromSpecResidueField :
    (specFractionRingIsoResidueFieldGenericPrime R K).hom ≫
        (Spec R).fromSpecResidueField (⟨⊥, inferInstance⟩ : Spec R) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
  erw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  dsimp [specFractionRingIsoResidueFieldGenericPrime]
  rw [← Spec.map_comp_assoc]
  have h : CommRingCat.ofHom (algebraMap R (⊥ : Ideal R).ResidueField) ≫
        (Scheme.Spec.residueFieldIso R (⟨⊥, inferInstance⟩ : Spec R)).inv ≫
        (fractionRingEquivResidueFieldGenericPrime R K).toCommRingCatIso.inv =
      CommRingCat.ofHom (algebraMap R K) := by
    ext r
    simp only [RingEquiv.toCommRingCatIso_inv, CommRingCat.hom_comp,
      ConcreteCategory.hom_ofHom, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
    rw [← fractionRingEquivResidueFieldGenericPrime_algebraMap R K r,
      RingEquiv.symm_apply_apply]
  exact (Scheme.Spec.map_comp _ _).symm.trans (congrArg Spec.map h)

/-- The spectrum of a chosen fraction ring is isomorphic to the spectrum of the residue field at
the generic point. -/
noncomputable def specFractionRingIsoResidueFieldGenericPoint :
    Spec (.of K) ≅ Spec (.of ((Spec R).residueField (genericPoint (Spec R)))) :=
  specFractionRingIsoResidueFieldGenericPrime R K ≪≫
    Scheme.Spec.mapIso ((Spec R).residueFieldCongr
      (show genericPoint (Spec R) = (⟨⊥, inferInstance⟩ : Spec R) from
        genericPoint_eq_bot_of_affine R)).op

/-- The spectrum isomorphism from the fraction ring to the residue field at the generic point
commutes with the two canonical maps to `Spec R`. -/
@[reassoc (attr := simp)]
lemma specFractionRingIsoResidueFieldGenericPoint_hom_fromSpecResidueField :
    (specFractionRingIsoResidueFieldGenericPoint R K).hom ≫
        (Spec R).fromSpecResidueField (genericPoint (Spec R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
  rw [specFractionRingIsoResidueFieldGenericPoint, Iso.trans_hom, Category.assoc]
  exact (congrArg ((specFractionRingIsoResidueFieldGenericPrime R K).hom ≫ ·)
      (Scheme.residueFieldCongr_fromSpecResidueField
        (genericPoint_eq_bot_of_affine R))).trans
    (specFractionRingIsoResidueFieldGenericPrime_hom_fromSpecResidueField R K)

variable {R K} {X : Scheme.{u}} (toBase : X ⟶ Spec R)

/-- After identifying the fraction ring with the residue field at the generic point, the square
defining `genericFiber` is the square defining Mathlib's `Scheme.Hom.fiber`. -/
lemma isPullback_genericFiber_genericPoint :
    IsPullback (genericFiberι R K toBase)
      ((genericFiber R K toBase).hom ≫
        (specFractionRingIsoResidueFieldGenericPoint R K).hom)
      toBase ((Spec R).fromSpecResidueField (genericPoint (Spec R))) := by
  refine (isPullback_genericFiber R K toBase).of_iso (Iso.refl _) (Iso.refl _)
    (specFractionRingIsoResidueFieldGenericPoint R K) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · rfl
  · simp
  · simp

/-- The scalar-extension generic fibre is isomorphic to Mathlib's scheme-theoretic fibre at the
generic point. -/
noncomputable def genericFiberIsoFiberGenericPoint :
    (genericFiber R K toBase).left ≅ toBase.fiber (genericPoint (Spec R)) :=
  (isPullback_genericFiber_genericPoint toBase).isoIsPullback X
    (Spec (.of ((Spec R).residueField (genericPoint (Spec R)))))
    (IsPullback.of_hasPullback toBase
      ((Spec R).fromSpecResidueField (genericPoint (Spec R))))

/-- The generic-point fibre comparison commutes with the projections to the total space. -/
@[reassoc (attr := simp)]
lemma genericFiberIsoFiberGenericPoint_hom_fiberι :
    (genericFiberIsoFiberGenericPoint toBase).hom ≫
        toBase.fiberι (genericPoint (Spec R)) =
      genericFiberι R K toBase :=
  (isPullback_genericFiber_genericPoint toBase).isoIsPullback_hom_fst _ _
    (IsPullback.of_hasPullback toBase
      ((Spec R).fromSpecResidueField (genericPoint (Spec R))))

/-- The generic-point fibre comparison commutes with the projections to the residue-field
spectrum. -/
@[reassoc (attr := simp)]
lemma genericFiberIsoFiberGenericPoint_hom_fiberToSpecResidueField :
    (genericFiberIsoFiberGenericPoint toBase).hom ≫
        toBase.fiberToSpecResidueField (genericPoint (Spec R)) =
      (genericFiber R K toBase).hom ≫
        (specFractionRingIsoResidueFieldGenericPoint R K).hom :=
  (isPullback_genericFiber_genericPoint toBase).isoIsPullback_hom_snd _ _
    (IsPullback.of_hasPullback toBase
      ((Spec R).fromSpecResidueField (genericPoint (Spec R))))

/-- The inverse generic-point fibre comparison commutes with the projections to the total
space. -/
@[reassoc (attr := simp)]
lemma genericFiberIsoFiberGenericPoint_inv_genericFiberι :
    (genericFiberIsoFiberGenericPoint toBase).inv ≫ genericFiberι R K toBase =
      toBase.fiberι (genericPoint (Spec R)) :=
  (isPullback_genericFiber_genericPoint toBase).isoIsPullback_inv_fst _ _
    (IsPullback.of_hasPullback toBase
      ((Spec R).fromSpecResidueField (genericPoint (Spec R))))

/-- The inverse generic-point fibre comparison commutes with the projections to the
residue-field spectrum. -/
@[reassoc (attr := simp)]
lemma genericFiberIsoFiberGenericPoint_inv_hom :
    (genericFiberIsoFiberGenericPoint toBase).inv ≫
        pullback.snd toBase
          (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫
        (specFractionRingIsoResidueFieldGenericPoint R K).hom =
      toBase.fiberToSpecResidueField (genericPoint (Spec R)) :=
  (isPullback_genericFiber_genericPoint toBase).isoIsPullback_inv_snd _ _
    (IsPullback.of_hasPullback toBase
      ((Spec R).fromSpecResidueField (genericPoint (Spec R))))

end GenericPoint

/-- The image of `genericFiberι` over a domain `R` with fraction ring `K` is the preimage of the
generic point of `Spec R`. -/
theorem range_genericFiberι (R K : Type u) [CommRing R] [IsDomain R] [CommRing K] [Algebra R K]
    [IsFractionRing R K] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    Set.range (genericFiberι R K toBase) = toBase ⁻¹' {genericPoint (Spec (.of R))} := by
  have h1 := ((genericFiberIsoFiberGenericPoint (K := K) toBase).inv.surjective.range_comp
    (genericFiberι R K toBase)).symm
  have h2 : genericFiberι R K toBase ∘ (genericFiberIsoFiberGenericPoint (K := K) toBase).inv =
      toBase.fiberι (genericPoint (Spec (.of R))) := funext fun x ↦ by
    rw [Function.comp_apply, ← Scheme.Hom.comp_apply,
      genericFiberIsoFiberGenericPoint_inv_genericFiberι]
  rw [h1, h2, Scheme.Hom.range_fiberι]

section Tower

variable (R K L : Type u) [CommRing R] [CommRing K] [CommRing L]
variable [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- Direct scalar extension from `R` to `L` is naturally isomorphic to scalar extension first to
`K` and then to `L`. -/
noncomputable def genericFiberTowerNatIso :
    Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R L))) ≅
      Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⋙
        Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  eqToIso (by
    congr 2
    ext r
    exact IsScalarTower.algebraMap_apply R K L r) ≪≫
    TauCeti.AlgebraicGeometry.Over.pullbackSpecMapComp
      (CommRingCat.ofHom (algebraMap R K)) (CommRingCat.ofHom (algebraMap K L))

/-- Iterated scalar extension from `R` through `K` to `L` is a pullback of the direct map from
`R` to `L`. -/
lemma isPullback_genericFiberTower :
    IsPullback
      (genericFiberι K L (genericFiber R K toBase).hom ≫ genericFiberι R K toBase)
      (genericFiber K L (genericFiber R K toBase).hom).hom toBase
      (Spec.map (CommRingCat.ofHom (algebraMap R L))) := by
  have h := (isPullback_genericFiber K L (genericFiber R K toBase).hom).paste_horiz
    (isPullback_genericFiber R K toBase)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

/-- Iterated scalar extension is canonically isomorphic to direct scalar extension. -/
noncomputable def genericFiberTowerIso :
    (genericFiber K L (genericFiber R K toBase).hom).left ≅
      (genericFiber R L toBase).left :=
  (isPullback_genericFiberTower R K L toBase).isoIsPullback X (Spec (.of L))
    (isPullback_genericFiber R L toBase)

/-- The scalar-extension tower isomorphism commutes with the projections to the total space. -/
@[reassoc (attr := simp)]
lemma genericFiberTowerIso_hom_genericFiberι :
    (genericFiberTowerIso R K L toBase).hom ≫ genericFiberι R L toBase =
      genericFiberι K L (genericFiber R K toBase).hom ≫ genericFiberι R K toBase :=
  (isPullback_genericFiberTower R K L toBase).isoIsPullback_hom_fst _ _
    (isPullback_genericFiber R L toBase)

/-- The scalar-extension tower isomorphism commutes with the projections to `Spec L`. -/
@[reassoc (attr := simp)]
lemma genericFiberTowerIso_hom_hom :
    (genericFiberTowerIso R K L toBase).hom ≫
        pullback.snd toBase
          (Spec.map (CommRingCat.ofHom (algebraMap R L))) =
      (genericFiber K L (genericFiber R K toBase).hom).hom :=
  (isPullback_genericFiberTower R K L toBase).isoIsPullback_hom_snd _ _
    (isPullback_genericFiber R L toBase)

/-- The inverse scalar-extension tower isomorphism commutes with the projections to the total
space. -/
@[reassoc (attr := simp)]
lemma genericFiberTowerIso_inv_genericFiberι :
    (genericFiberTowerIso R K L toBase).inv ≫
        genericFiberι K L
          (pullback.snd toBase
            (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ≫
        genericFiberι R K toBase =
      genericFiberι R L toBase :=
  (isPullback_genericFiberTower R K L toBase).isoIsPullback_inv_fst _ _
    (isPullback_genericFiber R L toBase)

/-- The inverse scalar-extension tower isomorphism commutes with the projections to `Spec L`. -/
@[reassoc (attr := simp)]
lemma genericFiberTowerIso_inv_hom :
    (genericFiberTowerIso R K L toBase).inv ≫
        pullback.snd
          (pullback.snd toBase
            (Spec.map (CommRingCat.ofHom (algebraMap R K))))
          (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      (genericFiber R L toBase).hom :=
  (isPullback_genericFiberTower R K L toBase).isoIsPullback_inv_snd _ _
    (isPullback_genericFiber R L toBase)

end Tower

section AlgHom

variable (R : Type u) {K L : Type u} [CommRing R] [CommRing K] [CommRing L]
variable [Algebra R K] [Algebra R L] (φ : K →ₐ[R] L)
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- The comparison map from the scalar extension to `L` to the scalar extension to `K` along an
`R`-algebra map `φ : K → L`: the identity on the total space and `Spec φ` on the base. -/
noncomputable def genericFiberMap :
    (genericFiber R L toBase).left ⟶ (genericFiber R K toBase).left :=
  pullback.map toBase (Spec.map (CommRingCat.ofHom (algebraMap R L))) toBase
    (Spec.map (CommRingCat.ofHom (algebraMap R K))) (𝟙 X)
    (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _) (by simp)
    (by simp)

/-- The comparison map of scalar extensions commutes with the projections to the total space. -/
@[reassoc (attr := simp)]
lemma genericFiberMap_genericFiberι :
    genericFiberMap R φ toBase ≫ genericFiberι R K toBase = genericFiberι R L toBase := by
  simp [genericFiberMap]

/-- The comparison map of scalar extensions lies over `Spec φ`. -/
@[reassoc (attr := simp)]
lemma genericFiberMap_snd :
    genericFiberMap R φ toBase ≫
        pullback.snd toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      pullback.snd toBase (Spec.map (CommRingCat.ofHom (algebraMap R L))) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  pullback.lift_snd _ _ _

/-- **Scalar extension along an algebra map.** For an `R`-algebra map `φ : K → L`, the scalar
extension of a scheme over `R` to `L` is the base change along `Spec φ` of its scalar extension to
`K`, through the comparison map `TauCeti.genericFiberMap`. -/
lemma isPullback_genericFiberMap :
    IsPullback (genericFiberMap R φ toBase) (genericFiber R L toBase).hom
      (genericFiber R K toBase).hom (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
  IsPullback.of_right (by
      rw [genericFiberMap_genericFiberι, AlgHom.toRingHom_eq_coe,
        Spec.map_algHom_comp_map_algebraMap φ]
      exact isPullback_genericFiber R L toBase)
    (genericFiberMap_snd R φ toBase) (isPullback_genericFiber R K toBase)

/-- For a homomorphism `φ : K → L` of fields over `R`, the comparison map `X_L ⟶ X_K` is
surjective. -/
instance surjective_genericFiberMap {K L : Type u} [Field K] [Field L] [Algebra R K] [Algebra R L]
    (φ : K →ₐ[R] L) : Surjective (genericFiberMap R φ toBase) :=
  MorphismProperty.of_isPullback (P := @Surjective) (isPullback_genericFiberMap R φ toBase).flip
    inferInstance

/-- The comparison map of the identity algebra map is the identity. -/
@[simp]
lemma genericFiberMap_id : genericFiberMap R (AlgHom.id R K) toBase = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [genericFiberMap]

/-- **Comparison maps compose contravariantly.** For `R`-algebra maps `φ : K → L` and
`ψ : L → M`, the comparison map of `ψ ∘ φ` is that of `ψ` followed by that of `φ`. -/
lemma genericFiberMap_comp {M : Type u} [CommRing M] [Algebra R M] (ψ : L →ₐ[R] M) :
    genericFiberMap R (ψ.comp φ) toBase =
      genericFiberMap R ψ toBase ≫ genericFiberMap R φ toBase := by
  apply pullback.hom_ext <;>
    simp [genericFiberMap, AlgHom.comp_toRingHom, CommRingCat.ofHom_comp, Spec.map_comp]

variable (K) in
/-- **Automorphisms of the base act on the scalar extension.** An `R`-algebra automorphism `σ` of
`K` gives the automorphism `σ_X := genericFiberMap R σ toBase` of the scalar extension `X_K` over
`X`: the identity on `X` and `Spec σ` on `Spec K`, with inverse `(σ⁻¹)_X`. Since `Spec` is
contravariant, `(σ * τ)_X = σ_X ≫ τ_X`, that is `(στ)_X = τ_X ∘ σ_X`, so `σ ↦ σ_X` is a
homomorphism to the opposite of the automorphism group of `X_K` over `X`. -/
def genericFiberAut : (K ≃ₐ[R] K) →* (Aut (Over.mk (genericFiberι R K toBase)))ᵐᵒᵖ where
  toFun σ := .op <| .of <| Over.isoMk
    { hom := genericFiberMap R (σ : K →ₐ[R] K) toBase
      inv := genericFiberMap R (σ.symm : K →ₐ[R] K) toBase
      hom_inv_id := by simp [← genericFiberMap_comp]
      inv_hom_id := by simp [← genericFiberMap_comp] }
    (genericFiberMap_genericFiberι R _ toBase)
  map_one' := by
    refine MulOpposite.unop_injective (Aut.ext (Iso.ext (Over.OverMorphism.ext ?_)))
    simp only [MulOpposite.unop_op, Over.isoMk_hom_left, MulOpposite.unop_one, Aut.one_asIso,
      Iso.refl_hom, Over.id_left, Over.mk_left, AlgEquiv.aut_one, AlgEquiv.refl_toAlgHom,
      genericFiberMap_id]
  map_mul' σ τ := by
    refine MulOpposite.unop_injective (Aut.ext (Iso.ext (Over.OverMorphism.ext ?_)))
    -- `σ * τ = τ.trans σ` and `(σ * τ)_X = σ_X ≫ τ_X`: the order reverses twice.
    simp only [MulOpposite.unop_op, Over.isoMk_hom_left, MulOpposite.unop_mul, Aut.mul_asIso,
      Iso.trans_hom, Over.comp_left, AlgEquiv.aut_mul, ← genericFiberMap_comp]
    exact congrArg (genericFiberMap R · toBase) (AlgHom.ext (AlgEquiv.trans_apply τ σ))

/-- `σ ∈ Aut_R(K)` acts on `X_K` by the comparison map `genericFiberMap R σ toBase`. -/
@[simp]
lemma genericFiberAut_apply_unop_asIso_hom_left (σ : K ≃ₐ[R] K) :
    ((genericFiberAut R K toBase σ).unop.asIso.hom).left =
      genericFiberMap R (σ : K →ₐ[R] K) toBase :=
  (rfl)

end AlgHom

section OfHom

variable (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
variable {X X' : Scheme.{u}} {toBase : X ⟶ Spec (.of R)} {toBase' : X' ⟶ Spec (.of R)}
  (f : X' ⟶ X) (hf : f ≫ toBase = toBase')

/-- **Scalar extension of a morphism.** For a morphism `f : X' ⟶ X` of schemes over `R`, the
morphism `f_K = f × id : X'_K ⟶ X_K` of their scalar extensions to `K`, obtained by applying the
pullback functor that defines `TauCeti.genericFiber`. -/
noncomputable def genericFiberMapOfHom :
    (genericFiber R K toBase').left ⟶ (genericFiber R K toBase).left :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map (Over.homMk f hf)).left

/-- The scalar extension `f_K` of `f` is the underlying morphism of the pullback functor applied
to `f`, viewed as a morphism over `Spec R`. -/
lemma genericFiberMapOfHom_def :
    genericFiberMapOfHom R K f hf =
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map
        (Over.homMk f hf)).left :=
  (rfl)

/-- The scalar extension `f_K` of `f` lies over `f` on the total spaces. -/
@[reassoc (attr := simp)]
lemma genericFiberMapOfHom_genericFiberι :
    genericFiberMapOfHom R K f hf ≫ genericFiberι R K toBase = genericFiberι R K toBase' ≫ f :=
  pullback.lift_fst _ _ _

/-- The scalar extension `f_K` of `f` is a morphism over `Spec K`. -/
@[reassoc (attr := simp)]
lemma genericFiberMapOfHom_snd :
    genericFiberMapOfHom R K f hf ≫
        pullback.snd toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      pullback.snd toBase' (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
  pullback.lift_snd _ _ _

/-- **Scalar extension of a morphism is a base change.** For a morphism `f : X' ⟶ X` over `R`, the
scalar extension `X'_K` is the fibre product `X' ×_X X_K`, with projections the projection
`X'_K ⟶ X'` and the scalar extension `f_K : X'_K ⟶ X_K`. -/
lemma isPullback_genericFiberMapOfHom :
    IsPullback (genericFiberMapOfHom R K f hf) (genericFiberι R K toBase')
      (genericFiberι R K toBase) f := by
  refine IsPullback.of_right ?_ (genericFiberMapOfHom_genericFiberι R K f hf)
    (isPullback_genericFiber R K toBase).flip
  rw [genericFiber_hom, genericFiberMapOfHom_snd, hf]
  exact (isPullback_genericFiber R K toBase').flip

/-- The scalar extension of the identity is the identity. -/
@[simp]
lemma genericFiberMapOfHom_id :
    genericFiberMapOfHom R K (𝟙 X) (Category.id_comp toBase) = 𝟙 _ := by
  have h : (Over.homMk (𝟙 X) (Category.id_comp toBase) : Over.mk toBase ⟶ Over.mk toBase) =
      𝟙 _ := by
    ext
    simp
  rw [genericFiberMapOfHom_def, h, (Over.pullback _).map_id, Over.id_left]

/-- **Scalar extension of morphisms is functorial**: `(f ∘ f')_K = f_K ∘ f'_K`. -/
@[simp, reassoc]
lemma genericFiberMapOfHom_comp {X'' : Scheme.{u}} {toBase'' : X'' ⟶ Spec (.of R)}
    (f' : X'' ⟶ X') (hf' : f' ≫ toBase' = toBase'') :
    genericFiberMapOfHom R K (f' ≫ f) (by rw [Category.assoc, hf, hf']) =
      genericFiberMapOfHom R K f' hf' ≫ genericFiberMapOfHom R K f hf := by
  have h : (Over.homMk (f' ≫ f) (by simp [hf, hf']) :
      Over.mk toBase'' ⟶ Over.mk toBase) =
        (Over.homMk f' hf' : Over.mk toBase'' ⟶ Over.mk toBase') ≫
          (Over.homMk f hf : Over.mk toBase' ⟶ Over.mk toBase) := by
    ext
    simp
  simp only [genericFiberMapOfHom_def]
  rw [h, (Over.pullback _).map_comp, Over.comp_left]

/-- **Scalar extension of morphisms commutes with the comparison maps.** For an `R`-algebra map
`φ : K → L`, the comparison maps `X'_L ⟶ X'_K` and `X_L ⟶ X_K` intertwine `f_L` and `f_K`. In
particular, for an `R`-algebra automorphism `σ` of `K`, `f_K ∘ σ_{X'} = σ_X ∘ f_K`. -/
@[reassoc]
lemma genericFiberMap_genericFiberMapOfHom {L : Type u} [CommRing L] [Algebra R L]
    (φ : K →ₐ[R] L) :
    genericFiberMap R φ toBase' ≫ genericFiberMapOfHom R K f hf =
      genericFiberMapOfHom R L f hf ≫ genericFiberMap R φ toBase := by
  apply pullback.hom_ext <;> simp

end OfHom

section TowerMap

variable (R K : Type u) {L M : Type u} [CommRing R] [CommRing K] [CommRing L] [CommRing M]
variable [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [Algebra K M] [Algebra R M] [IsScalarTower R K M]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- **The tower isomorphism is natural in the top ring.** For a `K`-algebra map `ψ : L → M`, the
isomorphisms `(X_K)_L ≅ X_L` and `(X_K)_M ≅ X_M` intertwine the comparison map of `ψ` over `K`
with that of `ψ`, viewed as an `R`-algebra map, over `R`. -/
@[reassoc]
lemma genericFiberMap_genericFiberTowerIso_hom (ψ : L →ₐ[K] M) :
    genericFiberMap K ψ (genericFiber R K toBase).hom ≫ (genericFiberTowerIso R K L toBase).hom =
      (genericFiberTowerIso R K M toBase).hom ≫ genericFiberMap R (ψ.restrictScalars R) toBase := by
  apply pullback.hom_ext
  · simp
  · simp only [Over.mk_hom, Category.assoc, genericFiberMap_snd, genericFiberTowerIso_hom_hom,
      genericFiberTowerIso_hom_hom_assoc]
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_restrictScalars, ← AlgHom.toRingHom_eq_coe]
    exact genericFiberMap_snd K ψ (genericFiber R K toBase).hom

end TowerMap

end TauCeti
