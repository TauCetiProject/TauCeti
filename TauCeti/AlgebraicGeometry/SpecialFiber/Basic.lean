/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# The special fibre as the fibre at the closed point

For a scheme over a local ring, base change to the ring's residue field agrees with the
scheme-theoretic fibre at the closed point. The two residue fields are constructed differently:
one is the quotient by the maximal ideal, while the other is the residue field of the scheme
point. This file gives their canonical equivalence and the resulting comparison of fibres,
including its projection identities.

The comparison lets statements about the special fibre be transported between its base-change
presentation and the fibre over the closed point, while preserving both projections; in
particular, the underlying set of the special fibre is the preimage of the closed point
(`TauCeti.range_specialFiberι` and `TauCeti.range_fst_of_isPullback_residue`), which is closed
under specialization
(`AlgebraicGeometry.Scheme.Hom.closure_singleton_subset_preimage_closedPoint`).
`TauCeti.mem_iff_ne_section_on_closedFiber` identifies the complement of a closed section on
this fibre. For any omitted point, `TauCeti.preimage_eq_compl_singleton_on_closedFiber` describes
the corresponding open on a cartesian presentation of the fibre.

Every point of the spectrum of a local domain of Krull dimension at most one, such as a discrete
valuation ring, is its generic point or its closed point, which coincide when the ring is a field
(`IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top`). Combined with the generic-point comparison of
`TauCeti.AlgebraicGeometry.Fibers`, a property of morphisms invariant under isomorphism therefore
holds on every fibre of a scheme over such a ring exactly when it holds on the generic and the
special fibre (`TauCeti.forall_fiberToSpecResidueField_iff`). This turns
fibrewise criteria, such as the one for nodal curves, into conditions on these two fibres. The same
dichotomy identifies the image of `genericFiberι` over a non-field base with the complement of the
special fibre (`TauCeti.range_genericFiberι_eq_setOf_ne_closedPoint`,
`TauCeti.range_genericFiberι_of_isDiscreteValuationRing`), showing that any point outside the
special fibre witnesses nonemptiness of the generic fibre
(`AlgebraicGeometry.Scheme.Hom.nonempty_genericFiber_of_base_ne_closedPoint`).

For a local homomorphism `φ : R →+* R'` of local rings, the residue field map makes the square of
spectra `Spec κ(R') ⟶ Spec R' ⟶ Spec R = Spec κ(R') ⟶ Spec κ(R) ⟶ Spec R` commute
(`TauCeti.specMap_residue_comp_specMap`), so the special fibre over `R'` lies over the special fibre
over `R`.
-/

public section

noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry IsLocalRing

namespace TauCeti

universe u

section ClosedPoint

variable (R : CommRingCat.{u}) [IsLocalRing R]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec R)

-- The construction uses Mathlib's `Scheme.Spec.residueFieldIso` and
-- `Ideal.bijective_algebraMap_quotient_residueField`.
/-- The two constructions of the residue field at a local ring's closed point agree. -/
noncomputable def localResidueFieldEquiv :
    ResidueField R ≃+* (Spec R).residueField (closedPoint R) :=
  (RingEquiv.ofBijective (algebraMap (R ⧸ maximalIdeal R) (maximalIdeal R).ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField (maximalIdeal R))).trans
      (Scheme.Spec.residueFieldIso R (closedPoint R)).commRingCatIsoToRingEquiv.symm

/-- The closed-point residue-field equivalence respects the map from the local ring. -/
@[simp]
lemma localResidueFieldEquiv_algebraMap (r : R) :
    localResidueFieldEquiv R (residue R r) =
      (Scheme.Spec.residueFieldIso R (closedPoint R)).inv
        (algebraMap R (maximalIdeal R).ResidueField r) := by
  rw [← ResidueField.algebraMap_eq]
  simp only [localResidueFieldEquiv]
  rw [← Ideal.algebraMap_quotient_residueField_mk (maximalIdeal R) r]
  rfl

/-- The spectrum of a local ring's residue field is the spectrum of the residue field at its
closed point. -/
noncomputable def specLocalResidueFieldIso :
    Spec (.of (ResidueField R)) ≅
      Spec (.of ((Spec R).residueField (closedPoint R))) :=
  Scheme.Spec.mapIso (localResidueFieldEquiv R).toCommRingCatIso.symm.op

/-- The residue-field map from a local ring is the canonical map from its closed point,
after identifying the two presentations of the residue field. -/
@[reassoc (attr := simp)]
lemma specLocalResidueFieldIso_hom_fromSpecResidueField :
    (specLocalResidueFieldIso R).hom ≫
        (Spec R).fromSpecResidueField (closedPoint R) =
      Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) := by
  erw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  dsimp [specLocalResidueFieldIso]
  rw [← Spec.map_comp_assoc]
  have h : CommRingCat.ofHom (algebraMap R (maximalIdeal R).ResidueField) ≫
      (Scheme.Spec.residueFieldIso R (closedPoint R)).inv ≫
      (localResidueFieldEquiv R).toCommRingCatIso.inv =
        CommRingCat.ofHom (algebraMap R (ResidueField R)) := by
    ext r
    -- `CommRingCat` composition obscures the two residue-field equivalences.
    change (localResidueFieldEquiv R).symm
      ((Scheme.Spec.residueFieldIso R (closedPoint R)).inv
        (algebraMap R (maximalIdeal R).ResidueField r)) =
      algebraMap R (ResidueField R) r
    exact (localResidueFieldEquiv R).symm_apply_eq.mpr
      (localResidueFieldEquiv_algebraMap R r).symm
  exact (Scheme.Spec.map_comp _ _).symm.trans (congrArg Spec.map h)

-- The projection comparison follows the generic-point pattern in
-- `TauCeti/AlgebraicGeometry/Fibers.lean`.
/-- The square defining the special fibre is the scheme-theoretic fibre square over the
closed point of the base. -/
lemma isPullback_specialFiber_closedPoint :
    IsPullback (specialFiberι R toBase)
      ((specialFiber R toBase).hom ≫
        (specLocalResidueFieldIso R).hom)
      toBase ((Spec R).fromSpecResidueField (closedPoint R)) := by
  refine (isPullback_specialFiber R toBase).of_iso (Iso.refl _) (Iso.refl _)
    (specLocalResidueFieldIso R)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rfl
  · simp
  · exact (Category.comp_id _).trans
      (specLocalResidueFieldIso_hom_fromSpecResidueField R).symm

/-- The special fibre over the residue field of a local ring is canonically isomorphic to
Mathlib's fibre at the closed point. -/
noncomputable def specialFiberIsoFiberClosedPoint :
    (specialFiber R toBase).left ≅ toBase.fiber (closedPoint R) :=
  (isPullback_specialFiber_closedPoint R toBase).isoIsPullback X
    (Spec (.of ((Spec R).residueField (closedPoint R))))
    (IsPullback.of_hasPullback toBase
      ((Spec R).fromSpecResidueField (closedPoint R)))

/-- The closed-point fibre comparison preserves the maps to the total space. -/
@[reassoc (attr := simp)]
lemma specialFiberIsoFiberClosedPoint_hom_fiberι :
    (specialFiberIsoFiberClosedPoint R toBase).hom ≫
        toBase.fiberι (closedPoint R) = specialFiberι R toBase :=
  (isPullback_specialFiber_closedPoint R toBase).isoIsPullback_hom_fst _ _
    (IsPullback.of_hasPullback toBase
      ((Spec R).fromSpecResidueField (closedPoint R)))

/-- The closed-point fibre comparison preserves the maps to the residue-field spectrum. -/
@[reassoc (attr := simp)]
lemma specialFiberIsoFiberClosedPoint_hom_fiberToSpecResidueField :
    (specialFiberIsoFiberClosedPoint R toBase).hom ≫
        toBase.fiberToSpecResidueField (closedPoint R) =
      (specialFiber R toBase).hom ≫
        (specLocalResidueFieldIso R).hom :=
  (isPullback_specialFiber_closedPoint R toBase).isoIsPullback_hom_snd _ _
    (IsPullback.of_hasPullback toBase
      ((Spec R).fromSpecResidueField (closedPoint R)))

/-- The inverse closed-point fibre comparison preserves the maps to the total space. -/
@[reassoc (attr := simp)]
lemma specialFiberIsoFiberClosedPoint_inv_specialFiberι :
    (specialFiberIsoFiberClosedPoint R toBase).inv ≫ specialFiberι R toBase =
      toBase.fiberι (closedPoint R) :=
  (isPullback_specialFiber_closedPoint R toBase).isoIsPullback_inv_fst _ _
    (IsPullback.of_hasPullback toBase
      ((Spec R).fromSpecResidueField (closedPoint R)))

/-- The inverse closed-point fibre comparison preserves the maps to the residue-field
spectrum. The structure morphism `(specialFiber R toBase).hom` is written in its simp normal
form, the pullback projection given by `specialFiber_hom`. -/
@[simp, reassoc]
lemma specialFiberIsoFiberClosedPoint_inv_fiberToSpecResidueField :
    (specialFiberIsoFiberClosedPoint R toBase).inv ≫
        pullback.snd toBase (Spec.map (CommRingCat.ofHom (residue R))) ≫
          (specLocalResidueFieldIso R).hom =
      toBase.fiberToSpecResidueField (closedPoint R) := by
  have h := (isPullback_specialFiber_closedPoint R toBase).isoIsPullback_inv_snd _ _
    (IsPullback.of_hasPullback toBase ((Spec R).fromSpecResidueField (closedPoint R)))
  simp only [specialFiber_hom, ResidueField.algebraMap_eq] at h
  exact h

end ClosedPoint

/-- The special fibre of a scheme over a local ring is, as a set, the preimage of the closed
point: the special fibre is isomorphic over `X` to Mathlib's fibre of `toBase` at the closed
point. -/
theorem range_specialFiberι (R : Type u) [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    Set.range (specialFiberι R toBase) = toBase ⁻¹' {closedPoint R} :=
  calc Set.range (specialFiberι R toBase)
      = Set.range (specialFiberι R toBase ∘
          (specialFiberIsoFiberClosedPoint (.of R) toBase).inv) :=
        ((specialFiberIsoFiberClosedPoint (.of R) toBase).inv.surjective.range_comp _).symm
    _ = Set.range ((specialFiberIsoFiberClosedPoint (.of R) toBase).inv ≫
          specialFiberι R toBase) :=
        congrArg Set.range (funext fun x ↦ (Scheme.Hom.comp_apply _ _ x).symm)
    _ = Set.range (toBase.fiberι (closedPoint R)) :=
        congrArg (fun g : toBase.fiber (closedPoint R) ⟶ X ↦ Set.range g)
          (specialFiberIsoFiberClosedPoint_inv_specialFiberι (.of R) toBase)
    _ = toBase ⁻¹' {closedPoint R} := Scheme.Hom.range_fiberι toBase (closedPoint R)

/-- The image of any cartesian presentation of the special fibre is the preimage
of the closed point of the base. -/
theorem range_fst_of_isPullback_residue {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{u}} {π : X ⟶ Spec (.of R)} {g : Y ⟶ X}
    {f : Y ⟶ Spec (.of (ResidueField R))}
    (H : IsPullback g f π (Spec.map (CommRingCat.ofHom (residue R)))) :
    Set.range g = π ⁻¹' {closedPoint R} :=
  (Scheme.Pullback.range_fst_of_isPullback H).trans
    ((Scheme.Pullback.range_fst π (Spec.map (CommRingCat.ofHom (residue R)))).symm.trans
      (range_specialFiberι R π))

/-- Let `s` be a closed section over a local ring. If an open restricts on the special
fibre to the complement of the section, a point over the closed point belongs to the open
exactly when it differs from the value of `s` there. -/
theorem mem_iff_ne_section_on_closedFiber {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{u}} {π : X ⟶ Spec (.of R)} {s : Spec (.of R) ⟶ X} [IsClosedImmersion s]
    (hs : s ≫ π = 𝟙 _) {g : Y ⟶ X} {f : Y ⟶ Spec (.of (ResidueField R))}
    (H : IsPullback g f π (Spec.map (CommRingCat.ofHom (residue R))))
    (D : X.Opens) (hD : g ⁻¹ᵁ D = g ⁻¹ᵁ s.ker.support.compl)
    (q : X) (hq : π q = closedPoint R) :
    q ∈ D ↔ q ≠ s (closedPoint R) := by
  obtain ⟨v, rfl⟩ : q ∈ Set.range g := (range_fst_of_isPullback_residue H).ge hq
  rw [← Scheme.Hom.mem_preimage, hD, Scheme.Hom.mem_preimage]
  apply not_congr
  rw [Scheme.Hom.support_ker, s.isClosedEmbedding.isClosed_range.closure_eq]
  refine ⟨?_, fun h ↦ ⟨_, h.symm⟩⟩
  rintro ⟨x, hx⟩
  rw [← hx] at hq ⊢
  exact congrArg s ((AlgebraicGeometry.section_apply hs x).symm.trans hq)

/-- If an open misses exactly one point over the closed point of a local ring, its preimage
in any presentation of the special fibre is the complement of the corresponding singleton. -/
theorem preimage_eq_compl_singleton_on_closedFiber {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{u}} {π : X ⟶ Spec (.of R)} {x : X} (hx : π x = closedPoint R)
    {g : Y ⟶ X} {f : Y ⟶ Spec (.of (ResidueField R))}
    (H : IsPullback g f π (Spec.map (CommRingCat.ofHom (residue R)))) (D : X.Opens)
    (hD : ∀ q, π q = closedPoint R → (q ∈ D ↔ q ≠ x)) :
    ∃ a : Y, g a = x ∧ (g ⁻¹ᵁ D : Set Y) = {a}ᶜ := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (residue R))) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : IsClosedImmersion g := MorphismProperty.of_isPullback H.flip inferInstance
  have hr := range_fst_of_isPullback_residue H
  obtain ⟨a, ha⟩ : x ∈ Set.range g := hr.ge hx
  refine ⟨a, ha, Set.ext fun q ↦ ?_⟩
  exact (hD (g q) (hr.le ⟨q, rfl⟩)).trans (ha ▸ g.isClosedEmbedding.injective.ne_iff)

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} in
/-- Every point of the special fibre maps to the closed point of the local base. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.base_specialFiberι_eq_closedPoint
    (toBase : X ⟶ Spec (.of R)) (x : (specialFiber R toBase).left) :
    toBase (specialFiberι R toBase x) = closedPoint R := by
  have hx := Set.mem_range_self x (f := specialFiberι R toBase)
  rwa [range_specialFiberι] at hx

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} in
/-- **The special fibre is closed under specialization.** If a point of a scheme over a local ring
lies over the closed point, then so does every point of its closure. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.closure_singleton_subset_preimage_closedPoint
    (toBase : X ⟶ Spec (.of R)) {x : X} (hx : toBase x = closedPoint R) :
    closure {x} ⊆ toBase ⁻¹' {closedPoint R} :=
  ((isClosed_singleton_closedPoint R).preimage toBase.continuous).mem_iff_closure_subset.mp hx

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} in
/-- Over a local ring, an open of a universally closed scheme containing the entire
closed fibre is the whole scheme. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.eq_top_of_closedFiber_subset
    (p : X ⟶ Spec (.of R)) [UniversallyClosed p] (U : X.Opens)
    (h : ∀ x : X, p x = closedPoint R → x ∈ U) : U = ⊤ := by
  have ht := (closedPoint_mem_iff (p.fiberSubsetOpen U)).mp ((p.mem_fiberSubsetOpen U _).mpr h)
  exact top_unique ((p.le_fiberSubsetOpen_iff U ⊤).mp ht.ge)

section DimensionLEOne

variable {R : CommRingCat.{u}} [IsLocalRing R] [IsDomain R] [Ring.DimensionLEOne R]
variable (K : Type u) [CommRing K] [Algebra R K] [IsFractionRing R K]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec R)

/-- **Fibrewise properties over a local domain of dimension at most one.** A property of
morphisms invariant under isomorphism holds for every fibre `X_y ⟶ Spec κ(y)` of a scheme over
such a ring `R`, for instance a discrete valuation ring, exactly when it holds for the generic
fibre over the fraction field and for the special fibre over the residue field. -/
theorem forall_fiberToSpecResidueField_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso] :
    (∀ y, P (toBase.fiberToSpecResidueField y)) ↔
      P (genericFiber R K toBase).hom ∧ P (specialFiber R toBase).hom := by
  have hη : P (toBase.fiberToSpecResidueField (genericPoint (Spec R))) ↔
      P (genericFiber R K toBase).hom := by
    rw [← MorphismProperty.cancel_left_of_respectsIso P
      (genericFiberIsoFiberGenericPoint (K := K) toBase).hom,
      genericFiberIsoFiberGenericPoint_hom_fiberToSpecResidueField,
      MorphismProperty.cancel_right_of_respectsIso P]
  have hs : P (toBase.fiberToSpecResidueField (closedPoint R)) ↔
      P (specialFiber R toBase).hom := by
    rw [← MorphismProperty.cancel_left_of_respectsIso P
      (specialFiberIsoFiberClosedPoint R toBase).hom,
      specialFiberIsoFiberClosedPoint_hom_fiberToSpecResidueField,
      MorphismProperty.cancel_right_of_respectsIso P]
  refine ⟨fun h ↦ ⟨hη.mp (h _), hs.mp (h _)⟩, fun ⟨hg, hc⟩ y ↦ ?_⟩
  obtain rfl | rfl := IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top y
  exacts [genericPoint_eq_bot_of_affine R ▸ hη.mpr hg, hs.mpr hc]

end DimensionLEOne

/-- **The generic fibre is the complement of the special fibre.** Over a non-field local domain `R`
of dimension at most one with fraction ring `K`, `Set.range (genericFiberι R K toBase)` is the
complement of the special fibre. -/
theorem range_genericFiberι_eq_setOf_ne_closedPoint (R K : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [Ring.DimensionLEOne R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    (hR : maximalIdeal R ≠ ⊥) {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    Set.range (genericFiberι R K toBase) = {x : X | toBase x ≠ closedPoint R} := by
  rw [range_genericFiberι]; ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, genericPoint_eq_bot_of_affine]
  exact ⟨fun h hc ↦ hR (congrArg PrimeSpectrum.asIdeal (h.symm.trans hc)).symm, fun h ↦
    (IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top (toBase x)).resolve_right h⟩

/-- Over a DVR `R` with fraction ring `K`, the range of `genericFiberι` is the complement of the
special fibre. -/
theorem range_genericFiberι_of_isDiscreteValuationRing (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) :
    Set.range (genericFiberι R K toBase) = {x : X | toBase x ≠ closedPoint R} :=
  range_genericFiberι_eq_setOf_ne_closedPoint R K (IsDiscreteValuationRing.not_a_field R) toBase

/-- If a scheme over a local domain `R` of dimension at most one has a point outside the special
fibre, then its generic fibre `X_K` over a fraction ring `K` of `R` is nonempty. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.nonempty_genericFiber_of_base_ne_closedPoint
    {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R] [IsDomain R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
    (K : Type u) [CommRing K] [Algebra R K] [IsFractionRing R K]
    {x : X} (hx : toBase x ≠ closedPoint R) : Nonempty (genericFiber R K toBase).left := by
  obtain ⟨y, -⟩ : x ∈ Set.range (genericFiberι R K toBase) := by
    rw [range_genericFiberι, Set.mem_preimage, Set.mem_singleton_iff,
      genericPoint_eq_bot_of_affine]
    exact (IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top (toBase x)).resolve_right hx
  exact ⟨y⟩

/-- For a local homomorphism `φ : R →+* R'` of local rings, `Spec κ(R') ⟶ Spec R' ⟶ Spec R` is
`Spec κ(R') ⟶ Spec κ(R) ⟶ Spec R`: the special fibre over `R'` lies over the special fibre over
`R`. -/
@[reassoc]
theorem specMap_residue_comp_specMap {R R' : Type u} [CommRing R] [CommRing R'] [IsLocalRing R]
    [IsLocalRing R'] (φ : R →+* R') [IsLocalHom φ] :
    Spec.map (CommRingCat.ofHom (residue R')) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (ResidueField.map φ)) ≫
        Spec.map (CommRingCat.ofHom (residue R)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    ResidueField.map_comp_residue]

end TauCeti
