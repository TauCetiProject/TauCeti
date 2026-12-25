/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.RelativeSpec.Functor
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The relative spectrum of a presheaf of subalgebras of sections

Let `A` be a commutative `𝒪ₓ`-algebra on a scheme `X`. A `CommMon.SubalgebraPresheaf A` is a
family of `Γ(X, U)`-subalgebras `S.sections U` of the sections `Γ(A.X, U)`, stable under
restriction. Such a family is a presheaf of rings `S.sectionsPresheaf` on `X`, under the structure
presheaf and inside the sections of `A`. When it is coequifibered over the structure presheaf on
the affine opens (`CommMon.SubalgebraPresheaf.IsCoequifibered`), that is, when its sections over a
basic open of an affine open are localizations, the affine schemes `Spec (S.sections U)` glue, with
Mathlib's relative gluing on the small affine Zariski site, to a scheme `S.relativeSpec` affine over
`X`. For quasi-coherent `A`, the inclusions of the subalgebras glue to a morphism
`S.relativeSpecπ : A.relativeSpec ⟶ S.relativeSpec` over `X`, which over every affine open of `X`
is `Spec` of the inclusion.
Likewise an inclusion `S ≤ T` gives a morphism `T.relativeSpec ⟶ S.relativeSpec` over `X`, so a
monotone family of such presheaves gives a diagram of relative spectra.

This is the common construction behind the relative spectrum of an equalizer of quasi-coherent
algebras (`CommMon.equalizerSubalgebraPresheaf`) and the quotient of a scheme affine over `X` by a
finite group (`CommMon.invariantSubalgebraPresheaf`).

## Main declarations

* `CommMon.SubalgebraPresheaf A`: families of subalgebras of the sections of `A` stable under
  restriction, with the presheaf of rings `S.sectionsPresheaf`, its structure map
  `S.toSectionsPresheaf` and its inclusion `S.sectionsPresheafι` into the sections of `A`;
* `CommMon.SubalgebraPresheaf.IsCoequifibered`: the localization condition under which the spectra
  glue, with the criterion `CommMon.SubalgebraPresheaf.IsCoequifibered.of_isLocalizationAway`;
* `CommMon.SubalgebraPresheaf.relativeSpec`, with the affine structure morphism
  `CommMon.SubalgebraPresheaf.relativeSpecToBase`, the chart description
  `CommMon.SubalgebraPresheaf.isPullback_relativeSpecCover` and the chartwise criterion
  `CommMon.SubalgebraPresheaf.relativeSpecToBase_iff` for its local properties;
* `CommMon.SubalgebraPresheaf.relativeSpecπ`, with
  `CommMon.SubalgebraPresheaf.isPullback_relativeSpecπ` and
  `CommMon.SubalgebraPresheaf.relativeSpecMap_relativeSpecπ`, a scheme-theoretically dominant
  morphism;
* `CommMon.SubalgebraPresheaf.relativeSpecDesc`: the morphism `S.relativeSpec ⟶ B.relativeSpec`
  over `X` induced by an algebra morphism `B ⟶ A` with values in the subalgebras of `S`, through
  which the morphism `A.relativeSpec ⟶ B.relativeSpec` factors
  (`CommMon.SubalgebraPresheaf.relativeSpecπ_relativeSpecDesc`);
* the partial order on presheaves of subalgebras, and for `S ≤ T` the affine morphism
  `CommMon.SubalgebraPresheaf.relativeSpecMapOfLE : T.relativeSpec ⟶ S.relativeSpec` over `X`,
  which is `Spec` of the inclusion on affine charts, with its functoriality
  (`relativeSpecMapOfLE_refl`, `relativeSpecMapOfLE_comp`) and its compatibility
  `relativeSpecπ_relativeSpecMapOfLE` with the morphisms from `A.relativeSpec`.

## References

* The Stacks Project, [Tag 01LL](https://stacks.math.columbia.edu/tag/01LL) (relative
  spectrum via gluing).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Scheme.AffineZariskiSite

namespace CategoryTheory.CommMon

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- A family of `Γ(X, U)`-subalgebras of the sections of a commutative `𝒪ₓ`-algebra `A` over the
opens `U` of `X`, stable under restriction: a sub-presheaf of rings of the sections of `A` under
the structure presheaf. -/
structure SubalgebraPresheaf (A : CommMon X.Modules) where
  /-- The subalgebra of sections over `U`. -/
  sections (U : X.Opens) : Subalgebra Γ(X, U) Γ(A.X, U)
  /-- Restriction of sections preserves the subalgebras. -/
  restrictSections_mem {U V : X.Opens} (i : V ⟶ U) {x : Γ(A.X, U)} :
    x ∈ sections U → A.restrictSections i x ∈ sections V

namespace SubalgebraPresheaf

variable {A : CommMon X.Modules} (S : A.SubalgebraPresheaf)

/-- Two presheaves of subalgebras are equal when they have the same sections over every open. -/
@[ext]
lemma ext {S T : A.SubalgebraPresheaf}
    (h : ∀ (U : X.Opens) (x : Γ(A.X, U)), x ∈ S.sections U ↔ x ∈ T.sections U) : S = T := by
  obtain ⟨S, _⟩ := S
  obtain ⟨T, _⟩ := T
  congr
  exact funext fun U ↦ Subalgebra.ext (h U)

/-- Presheaves of subalgebras are ordered by inclusion of their sections over every open. -/
instance : PartialOrder A.SubalgebraPresheaf :=
  PartialOrder.lift sections fun S T h ↦ ext fun U x ↦ by rw [h]

/-- `S ≤ T` exactly when the sections of `S` over every open lie in those of `T`. -/
lemma le_def {S T : A.SubalgebraPresheaf} : S ≤ T ↔ ∀ U, S.sections U ≤ T.sections U :=
  Iff.rfl

/-- The presheaf of rings `U ↦ S.sections U`. -/
@[expose]
def sectionsPresheaf : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (S.sections U.unop)
  map i := CommRingCat.ofHom ((A.restrictSections i.unop).restrict _ _
    fun _ ↦ S.restrictSections_mem i.unop)
  map_id U := by
    ext x
    exact ConcreteCategory.congr_hom (A.sectionsPresheaf.map_id U) x.val
  map_comp i j := by
    ext x
    exact ConcreteCategory.congr_hom (A.sectionsPresheaf.map_comp i j) x.val

@[simp]
lemma sectionsPresheaf_obj (U : X.Opensᵒᵖ) :
    S.sectionsPresheaf.obj U = CommRingCat.of (S.sections U.unop) :=
  (rfl)

@[simp]
lemma sectionsPresheaf_map {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    S.sectionsPresheaf.map i =
      CommRingCat.ofHom ((A.restrictSections i.unop).restrict _ _
        fun _ ↦ S.restrictSections_mem i.unop) :=
  (rfl)

/-- The structure morphism from the structure presheaf of `X`: regular functions act on `A`
through the algebra map, whose image lies in every subalgebra. -/
def toSectionsPresheaf : X.presheaf ⟶ S.sectionsPresheaf where
  app U := CommRingCat.ofHom (algebraMap Γ(X, U.unop) (S.sections U.unop))
  naturality {U V} i := by
    ext r
    exact Subtype.ext (A.restrictSections_algebraMap i.unop r).symm

@[simp]
lemma toSectionsPresheaf_app (U : X.Opensᵒᵖ) :
    S.toSectionsPresheaf.app U =
      CommRingCat.ofHom (algebraMap Γ(X, U.unop) (S.sections U.unop)) :=
  (rfl)

/-- The inclusion of the subalgebras into all sections of `A`. -/
def sectionsPresheafι : S.sectionsPresheaf ⟶ A.sectionsPresheaf where
  app U := CommRingCat.ofHom (S.sections U.unop).val.toRingHom
  naturality _ _ _ := (rfl)

@[simp]
lemma sectionsPresheafι_app (U : X.Opensᵒᵖ) :
    S.sectionsPresheafι.app U = CommRingCat.ofHom (S.sections U.unop).val.toRingHom :=
  (rfl)

/-- The inclusion of the subalgebras is the algebra map of the subalgebra. -/
lemma sectionsPresheafι_app_eq_algebraMap (U : X.Opens) :
    S.sectionsPresheafι.app (op U) =
      CommRingCat.ofHom (algebraMap (S.sections U) Γ(A.X, U)) :=
  (rfl)

/-- The inclusion of the subalgebras is compatible with the structure maps from the structure
presheaf. -/
@[reassoc (attr := simp)]
lemma toSectionsPresheaf_comp_sectionsPresheafι :
    S.toSectionsPresheaf ≫ S.sectionsPresheafι = A.toSectionsPresheaf := by
  ext U r
  rw [NatTrans.comp_app, CommMon.toSectionsPresheaf_app]
  rfl

/-- If the algebra morphisms `f` and `g` agree on the subalgebras, the inclusion of the
subalgebras equalizes the morphisms of section rings they induce. -/
lemma sectionsPresheafι_comp_sectionsPresheafMap {B : CommMon X.Modules} {f g : A ⟶ B}
    (h : ∀ (U : X.Opens) (x : Γ(A.X, U)), x ∈ S.sections U →
      sectionsAlgHom f U x = sectionsAlgHom g U x) :
    S.sectionsPresheafι ≫ sectionsPresheafMap f = S.sectionsPresheafι ≫ sectionsPresheafMap g := by
  ext U x
  simp only [NatTrans.comp_app, sectionsPresheafMap_app, sectionsPresheafι_app]
  exact h _ _ x.property

section Lift

variable {B : CommMon X.Modules} (f : B ⟶ A)
  (hf : ∀ (U : X.Opens) (x : Γ(B.X, U)), sectionsAlgHom f U x ∈ S.sections U)

/-- The corestriction to `S.sectionsPresheaf` of an algebra morphism `f : B ⟶ A` with values in
the subalgebras `S.sections U`. -/
def sectionsPresheafLift : B.sectionsPresheaf ⟶ S.sectionsPresheaf where
  app U := CommRingCat.ofHom ((sectionsAlgHom f U.unop).codRestrict _ (hf U.unop)).toRingHom
  naturality _ _ i := by
    ext x
    exact Subtype.ext (sectionsAlgHom_restrictSections f i.unop x)

@[simp]
lemma sectionsPresheafLift_app (U : X.Opensᵒᵖ) :
    (S.sectionsPresheafLift f hf).app U =
      CommRingCat.ofHom ((sectionsAlgHom f U.unop).codRestrict _ (hf U.unop)).toRingHom :=
  (rfl)

/-- The corestriction followed by the inclusion is the original map on sections. -/
@[reassoc (attr := simp)]
lemma sectionsPresheafLift_comp_sectionsPresheafι :
    S.sectionsPresheafLift f hf ≫ S.sectionsPresheafι = sectionsPresheafMap f := by
  ext U : 2
  rw [NatTrans.comp_app, sectionsPresheafLift_app, sectionsPresheafι_app, sectionsPresheafMap_app]
  exact (CommRingCat.ofHom_comp _ _).symm.trans congr(CommRingCat.ofHom
    (AlgHom.toRingHom $(AlgHom.val_comp_codRestrict _ _ (hf U.unop))))

/-- The corestriction is compatible with the structure maps from the structure presheaf. -/
@[reassoc (attr := simp)]
lemma toSectionsPresheaf_comp_sectionsPresheafLift :
    B.toSectionsPresheaf ≫ S.sectionsPresheafLift f hf = S.toSectionsPresheaf := by
  ext U r
  simp only [NatTrans.comp_app, sectionsPresheafLift_app, toSectionsPresheaf_app,
    CommMon.toSectionsPresheaf_app]
  exact Subtype.ext ((sectionsAlgHom f U.unop).commutes r)

end Lift

/-- On the affine opens of `X`, the presheaf of rings `S.sectionsPresheaf` is coequifibered over
the structure presheaf: its sections over basic opens are localizations. This is the condition
under which Mathlib glues the spectra of its sections
(`AlgebraicGeometry.Scheme.AffineZariskiSite.relativeGluingData`). -/
class IsCoequifibered : Prop where
  /-- The structure map of `S`, restricted to the affine opens, is coequifibered. -/
  coequifibered_toSectionsPresheaf :
    ((toOpensFunctor X).op.whiskerLeft S.toSectionsPresheaf).Coequifibered

variable {S} in
/-- `S` is coequifibered when, over the basic open `X.basicOpen r` of every affine open `U`, its
subalgebra is the localization away from `r` of its subalgebra over `U`. -/
lemma IsCoequifibered.of_isLocalizationAway
    (h : ∀ {U : X.Opens} (_ : IsAffineOpen U) (r : Γ(X, U)),
      letI := ((A.restrictSections (homOfLE (X.basicOpen_le r))).restrict (S.sections U)
        (S.sections (X.basicOpen r)) fun _ ↦ S.restrictSections_mem _).toAlgebra
      IsLocalization.Away (algebraMap Γ(X, U) (S.sections U) r) (S.sections (X.basicOpen r))) :
    S.IsCoequifibered :=
  ⟨coequifibered_iff_forall_isLocalizationAway.mpr fun U r ↦ h U.property r⟩

variable [S.IsCoequifibered]

/-- The relative gluing datum of `S`: the affine schemes `Spec (S.sections U)` over the affine
opens `U` of `X`. -/
@[expose]
def relativeSpecGluingData : (directedCover X).RelativeGluingData :=
  relativeGluingData (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S))

/-- The gluing diagram of the relative spectrum of `S` is locally directed. -/
instance isLocallyDirected_relativeSpecGluingData :
    (S.relativeSpecGluingData.functor ⋙ Scheme.forget).IsLocallyDirected :=
  isLocallyDirected_relativeGluingData _

/-- The relative spectrum of a coequifibered presheaf of subalgebras of the sections of `A`, glued
from the affine schemes `Spec (S.sections U)` over the affine opens `U` of `X`. -/
@[expose]
def relativeSpec : Scheme.{u} :=
  S.relativeSpecGluingData.glued

/-- The structure morphism of the relative spectrum of `S`. -/
@[expose]
def relativeSpecToBase : S.relativeSpec ⟶ X :=
  S.relativeSpecGluingData.toBase

/-- The open cover of the relative spectrum of `S` by the spectra of its subalgebras over the
affine opens of `X`. -/
@[expose]
def relativeSpecCover : S.relativeSpec.OpenCover :=
  S.relativeSpecGluingData.cover

instance isOpenImmersion_relativeSpecCover_f (U : X.AffineZariskiSite) :
    IsOpenImmersion (S.relativeSpecCover.f U) :=
  isOpenImmersion_relativeGluingData_cover_f _ U

lemma relativeSpecCover_X (U : X.AffineZariskiSite) :
    S.relativeSpecCover.X U = Spec (CommRingCat.of (S.sections U.val)) :=
  relativeGluingData_cover_X _ U

/-- Over an affine open `U`, the structure morphism of the relative spectrum of `S` is `Spec` of
the structure map `Γ(X, U) ⟶ S.sections U`. -/
@[reassoc (attr := simp)]
lemma relativeSpecCover_f_relativeSpecToBase (U : X.AffineZariskiSite) :
    S.relativeSpecCover.f U ≫ S.relativeSpecToBase =
      Spec.map (S.toSectionsPresheaf.app (op U.val)) ≫ U.property.fromSpec :=
  relativeGluingData_cover_f_toBase (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S)) U

/-- The preimage of an affine open `U` under the structure morphism of the relative spectrum of
`S` is the image of its chart over `U`. -/
lemma relativeSpecToBase_preimage (U : X.AffineZariskiSite) :
    S.relativeSpecToBase ⁻¹ᵁ U.val = (S.relativeSpecCover.f U).opensRange :=
  relativeGluingData_toBase_preimage (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S)) U

/-- Over an affine open `U` of `X`, the relative spectrum of `S` is `Spec (S.sections U)`. -/
lemma isPullback_relativeSpecCover (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (S.toSectionsPresheaf.app (op U.val)) ≫ U.property.isoSpec.inv)
      (S.relativeSpecCover.f U) U.val.ι S.relativeSpecToBase :=
  isPullback_relativeGluingData_cover (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S)) U

/-- The structure morphism of the relative spectrum of `S` is affine. -/
instance isAffineHom_relativeSpecToBase : IsAffineHom S.relativeSpecToBase :=
  isAffineHom_relativeGluingData_toBase (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S))

/-- A morphism property which is local on the target holds for the structure morphism of the
relative spectrum of `S` exactly when it holds for `Spec` of the structure maps
`Γ(X, U) ⟶ S.sections U` over the affine opens `U` of `X`. -/
lemma relativeSpecToBase_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P S.relativeSpecToBase ↔ ∀ U : X.affineOpens,
      P (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.val) (S.sections U.val)))) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top X)]
  refine forall_congr' fun U ↦ ?_
  -- Over `U`, the restriction of the structure morphism is the chart of `S` over `U`.
  have h := S.isPullback_relativeSpecCover ⟨U.val, U.property⟩
  have h' := isPullback_morphismRestrict S.relativeSpecToBase U.val
  rw [← P.cancel_left_of_respectsIso (h.isoIsPullback _ _ h').hom,
    h.isoIsPullback_hom_fst _ _ h', P.cancel_right_of_respectsIso, toSectionsPresheaf_app]
  rfl

/-- Maps out of the relative spectrum of `S` are determined on its affine charts. -/
lemma relativeSpec_hom_ext {T : Scheme.{u}} {f g : S.relativeSpec ⟶ T}
    (h : ∀ U : X.AffineZariskiSite, S.relativeSpecCover.f U ≫ f = S.relativeSpecCover.f U ≫ g) :
    f = g :=
  colimit.hom_ext h

section Quasicoherent

variable [A.X.IsQuasicoherent]

/-- The morphism `Spec_X(A) ⟶ S.relativeSpec` over `X`, given on each affine chart by `Spec` of
the inclusion `S.sections U ⟶ Γ(A.X, U)`. -/
def relativeSpecπ : A.relativeSpec ⟶ S.relativeSpec :=
  relativeGluingDataMap (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S))
    A.coequifibered_toSectionsPresheaf
    ((toOpensFunctor X).op.whiskerLeft S.sectionsPresheafι)

/-- On an affine chart, `S.relativeSpecπ` is `Spec` of the inclusion of the subalgebra. -/
@[reassoc (attr := simp)]
lemma relativeSpecCover_f_relativeSpecπ (U : X.AffineZariskiSite) :
    A.relativeSpecCover.f U ≫ S.relativeSpecπ =
      Spec.map (S.sectionsPresheafι.app (op U.val)) ≫ S.relativeSpecCover.f U :=
  relativeGluingData_cover_f_relativeGluingDataMap _ _ _ U

/-- `S.relativeSpecπ` is a morphism over `X`. -/
@[reassoc (attr := simp)]
lemma relativeSpecπ_relativeSpecToBase :
    S.relativeSpecπ ≫ S.relativeSpecToBase = A.relativeSpecToBase :=
  relativeGluingDataMap_toBase _ _ (by
    rw [← Functor.whiskerLeft_comp, toSectionsPresheaf_comp_sectionsPresheafι])

/-- If the algebra morphisms `f` and `g` agree on the subalgebras, then `S.relativeSpecπ`
coequalizes the morphisms of relative spectra they induce. -/
lemma relativeSpecMap_relativeSpecπ {B : CommMon X.Modules} [B.X.IsQuasicoherent] {f g : A ⟶ B}
    (h : ∀ (U : X.Opens) (x : Γ(A.X, U)), x ∈ S.sections U →
      sectionsAlgHom f U x = sectionsAlgHom g U x) :
    relativeSpecMap f ≫ S.relativeSpecπ = relativeSpecMap g ≫ S.relativeSpecπ := by
  rw [relativeSpecMap_def, relativeSpecMap_def, relativeSpecπ]
  refine (relativeGluingDataMap_comp ..).trans (.trans ?_ (relativeGluingDataMap_comp ..).symm)
  rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp,
    S.sectionsPresheafι_comp_sectionsPresheafMap h]

/-- Over an affine open `U` of `X`, `S.relativeSpecπ` is `Spec` of the inclusion
`S.sections U ⟶ Γ(A.X, U)`: the square formed with the two charts over `U` is a pullback
square. -/
lemma isPullback_relativeSpecπ (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (S.sectionsPresheafι.app (op U.val))) (A.relativeSpecCover.f U)
      (S.relativeSpecCover.f U) S.relativeSpecπ := by
  refine IsPullback.of_right ?_ (S.relativeSpecCover_f_relativeSpecπ U).symm
    (S.isPullback_relativeSpecCover U)
  rw [relativeSpecπ_relativeSpecToBase, ← Spec.map_comp_assoc, ← NatTrans.comp_app,
    toSectionsPresheaf_comp_sectionsPresheafι]
  exact A.isPullback_relativeSpecCover U

/-- A morphism property which is local on the target holds for `S.relativeSpecπ` exactly when it
holds for `Spec` of the inclusions `S.sections U ⟶ Γ(A.X, U)` over the affine opens `U` of
`X`. -/
lemma relativeSpecπ_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P S.relativeSpecπ ↔ ∀ U : X.AffineZariskiSite,
      P (Spec.map (CommRingCat.ofHom (algebraMap (S.sections U.val) Γ(A.X, U.val)))) := by
  simp only [← sectionsPresheafι_app_eq_algebraMap]
  refine ⟨fun H U ↦ MorphismProperty.IsLocalAtTarget.of_isPullback S.relativeSpecCover U
    (S.isPullback_relativeSpecπ U).flip H,
    fun H ↦ MorphismProperty.IsLocalAtTarget.of_zeroHypercover S.relativeSpecCover
      fun U ↦ ?_⟩
  -- The second projection of the pullback is the chart of `S.relativeSpecπ`, up to isomorphism.
  have h := (S.isPullback_relativeSpecπ U).flip
  exact h.isoPullback_inv_snd ▸ (P.cancel_left_of_respectsIso h.isoPullback.inv _).mpr (H U)

/-- The morphism `A.relativeSpec ⟶ S.relativeSpec` is scheme-theoretically dominant, since `S`
consists of subalgebras. -/
instance isSchemeTheoreticallyDominant_relativeSpecπ :
    IsSchemeTheoreticallyDominant S.relativeSpecπ := by
  refine .of_openCover S.relativeSpecCover fun (U : X.AffineZariskiSite) ↦ ?_
  have h := (S.isPullback_relativeSpecπ U).flip
  have : IsSchemeTheoreticallyDominant (Spec.map (S.sectionsPresheafι.app (op U.val))) := by
    rw [isSchemeTheoreticallyDominant_SpecMap_iff, sectionsPresheafι_app_eq_algebraMap]
    exact Subtype.val_injective
  -- The second projection of the pullback is the chart of `S.relativeSpecπ`, up to isomorphism.
  have h' : IsSchemeTheoreticallyDominant
      (h.isoPullback.inv ≫ Spec.map (S.sectionsPresheafι.app (op U.val))) := inferInstance
  rw [h.isoPullback_inv_snd] at h'
  exact h'

end Quasicoherent

/-! ### Morphisms out of the relative spectrum

An algebra morphism `f : B ⟶ A` with values in the subalgebras `S.sections U` glues to a morphism
`S.relativeSpec ⟶ B.relativeSpec` over `X` through which `relativeSpecMap f` factors. -/

section Lift

variable {B : CommMon X.Modules} (f : B ⟶ A)
  (hf : ∀ (U : X.Opens) (x : Γ(B.X, U)), sectionsAlgHom f U x ∈ S.sections U)

variable [B.X.IsQuasicoherent]

/-- An algebra morphism `f : B ⟶ A` with values in the subalgebras `S.sections U` induces a
morphism `S.relativeSpec ⟶ B.relativeSpec`, given on each affine chart by `Spec` of the
corestriction of `f`. -/
def relativeSpecDesc : S.relativeSpec ⟶ B.relativeSpec :=
  relativeGluingDataMap B.coequifibered_toSectionsPresheaf
    (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S))
    ((toOpensFunctor X).op.whiskerLeft (S.sectionsPresheafLift f hf))

/-- On an affine chart, `S.relativeSpecDesc f hf` is `Spec` of the corestriction of `f`. -/
@[reassoc (attr := simp)]
lemma relativeSpecCover_f_relativeSpecDesc (U : X.AffineZariskiSite) :
    S.relativeSpecCover.f U ≫ S.relativeSpecDesc f hf =
      Spec.map ((S.sectionsPresheafLift f hf).app (op U.val)) ≫ B.relativeSpecCover.f U :=
  relativeGluingData_cover_f_relativeGluingDataMap _ _ _ U

/-- `S.relativeSpecDesc f hf` is a morphism over `X`. -/
@[reassoc (attr := simp)]
lemma relativeSpecDesc_relativeSpecToBase :
    S.relativeSpecDesc f hf ≫ B.relativeSpecToBase = S.relativeSpecToBase :=
  relativeGluingDataMap_toBase _ _ (by
    rw [← Functor.whiskerLeft_comp, toSectionsPresheaf_comp_sectionsPresheafLift])

/-- The morphism `S.relativeSpecDesc f hf` factors the morphism of relative spectra induced by `f`
through `S.relativeSpecπ`. -/
@[reassoc (attr := simp)]
lemma relativeSpecπ_relativeSpecDesc [A.X.IsQuasicoherent] :
    S.relativeSpecπ ≫ S.relativeSpecDesc f hf = relativeSpecMap f := by
  refine (relativeGluingDataMap_comp ..).trans ?_
  rw [← Functor.whiskerLeft_comp, sectionsPresheafLift_comp_sectionsPresheafι, relativeSpecMap_def]

end Lift

/-! ### Inclusions of presheaves of subalgebras

For `S ≤ T`, the inclusions `S.sections U ⟶ T.sections U` glue to a morphism of relative spectra
`T.relativeSpec ⟶ S.relativeSpec` over `X`, functorially in the inclusion. -/

section OfLE

variable {S T R : A.SubalgebraPresheaf}

/-- For `S ≤ T`, the inclusion of the presheaves of rings `S.sectionsPresheaf` into
`T.sectionsPresheaf`. -/
def sectionsPresheafInclusion (h : S ≤ T) : S.sectionsPresheaf ⟶ T.sectionsPresheaf where
  app U := CommRingCat.ofHom (Subalgebra.inclusion (h U.unop)).toRingHom
  naturality _ _ _ := (rfl)

/-- The components of `sectionsPresheafInclusion h` are the inclusions of the subalgebras. -/
@[simp]
lemma sectionsPresheafInclusion_app (h : S ≤ T) (U : X.Opensᵒᵖ) :
    (sectionsPresheafInclusion h).app U =
      CommRingCat.ofHom (Subalgebra.inclusion (h U.unop)).toRingHom :=
  (rfl)

/-- The inclusion of `S` into itself is the identity. -/
@[simp]
lemma sectionsPresheafInclusion_refl : sectionsPresheafInclusion (le_refl S) = 𝟙 _ := by
  ext U x
  rfl

/-- Inclusions of presheaves of subalgebras compose. -/
@[reassoc (attr := simp)]
lemma sectionsPresheafInclusion_comp_sectionsPresheafInclusion (hST : S ≤ T) (hTR : T ≤ R) :
    sectionsPresheafInclusion hST ≫ sectionsPresheafInclusion hTR =
      sectionsPresheafInclusion (hST.trans hTR) :=
  (rfl)

/-- The inclusion of `S` into `T` is compatible with the structure maps from the structure
presheaf. -/
@[reassoc (attr := simp)]
lemma toSectionsPresheaf_comp_sectionsPresheafInclusion (h : S ≤ T) :
    S.toSectionsPresheaf ≫ sectionsPresheafInclusion h = T.toSectionsPresheaf := by
  ext U r
  exact Subtype.ext (rfl)

/-- The inclusion of `S` into `T` is compatible with the inclusions into the sections of `A`. -/
@[reassoc (attr := simp)]
lemma sectionsPresheafInclusion_comp_sectionsPresheafι (h : S ≤ T) :
    sectionsPresheafInclusion h ≫ T.sectionsPresheafι = S.sectionsPresheafι :=
  (rfl)

variable [S.IsCoequifibered] [T.IsCoequifibered] [R.IsCoequifibered]

/-- For `S ≤ T`, the morphism `T.relativeSpec ⟶ S.relativeSpec` over `X`, given on each affine
chart by `Spec` of the inclusion `S.sections U ⟶ T.sections U`. -/
def relativeSpecMapOfLE (h : S ≤ T) : T.relativeSpec ⟶ S.relativeSpec :=
  relativeGluingDataMap (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S))
    (IsCoequifibered.coequifibered_toSectionsPresheaf (S := T))
    ((toOpensFunctor X).op.whiskerLeft (sectionsPresheafInclusion h))

/-- On an affine chart, `relativeSpecMapOfLE h` is `Spec` of the inclusion of the subalgebras. -/
@[reassoc (attr := simp)]
lemma relativeSpecCover_f_relativeSpecMapOfLE (h : S ≤ T) (U : X.AffineZariskiSite) :
    T.relativeSpecCover.f U ≫ relativeSpecMapOfLE h =
      Spec.map ((sectionsPresheafInclusion h).app (op U.val)) ≫ S.relativeSpecCover.f U :=
  relativeGluingData_cover_f_relativeGluingDataMap _ _ _ U

/-- `relativeSpecMapOfLE h` is a morphism over `X`. -/
@[reassoc (attr := simp)]
lemma relativeSpecMapOfLE_relativeSpecToBase (h : S ≤ T) :
    relativeSpecMapOfLE h ≫ S.relativeSpecToBase = T.relativeSpecToBase :=
  relativeGluingDataMap_toBase _ _ (by
    rw [← Functor.whiskerLeft_comp, toSectionsPresheaf_comp_sectionsPresheafInclusion])

/-- The morphism of relative spectra induced by `S ≤ S` is the identity. -/
@[simp]
lemma relativeSpecMapOfLE_refl : relativeSpecMapOfLE (le_refl S) = 𝟙 S.relativeSpec := by
  rw [relativeSpecMapOfLE, sectionsPresheafInclusion_refl, Functor.whiskerLeft_id']
  exact relativeGluingDataMap_id _

/-- The morphisms of relative spectra induced by inclusions compose. -/
@[reassoc (attr := simp)]
lemma relativeSpecMapOfLE_comp (hST : S ≤ T) (hTR : T ≤ R) :
    relativeSpecMapOfLE hTR ≫ relativeSpecMapOfLE hST = relativeSpecMapOfLE (hST.trans hTR) := by
  refine (relativeGluingDataMap_comp ..).trans ?_
  rw [← Functor.whiskerLeft_comp, sectionsPresheafInclusion_comp_sectionsPresheafInclusion,
    relativeSpecMapOfLE]

/-- The morphism `relativeSpecMapOfLE h` is affine, as a morphism between schemes affine over
`X`. -/
instance isAffineHom_relativeSpecMapOfLE (h : S ≤ T) : IsAffineHom (relativeSpecMapOfLE h) := by
  rw [← IsAffineHom.comp_iff (g := S.relativeSpecToBase), relativeSpecMapOfLE_relativeSpecToBase]
  infer_instance

/-- The morphisms `A.relativeSpec ⟶ S.relativeSpec` are compatible with the inclusions of
presheaves of subalgebras. -/
@[reassoc (attr := simp)]
lemma relativeSpecπ_relativeSpecMapOfLE [A.X.IsQuasicoherent] (h : S ≤ T) :
    T.relativeSpecπ ≫ relativeSpecMapOfLE h = S.relativeSpecπ := by
  refine (relativeGluingDataMap_comp ..).trans ?_
  rw [← Functor.whiskerLeft_comp, sectionsPresheafInclusion_comp_sectionsPresheafι, relativeSpecπ]

end OfLE

end SubalgebraPresheaf

end

end CategoryTheory.CommMon
