/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Basic
public import TauCeti.CategoryTheory.Subfunctor.Basic

import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import TauCeti.CategoryTheory.Adjunction.Representable
import TauCeti.Algebra.Category.CommAlgCat.Away.RestrictScalars
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits

/-!
# Base change of FOP schemes along a ring map

Let `R → R'` be a map of commutative rings. A presheaf `F` on the algebraic affine site
`(CommAlgCat R)ᵒᵖ` has a **base change** `F_{R'}` to `(CommAlgCat R')ᵒᵖ`: its value at an
`R'`-algebra `A'` is the value of `F` at `A'` regarded as an `R`-algebra. It is precomposition
with restriction of scalars `CommAlgCat R' ⥤ CommAlgCat R`, so it is functorial in `F` and
computed pointwise.

This file shows that base change sends FOP schemes over `R` to FOP schemes over `R'`:

* Restriction of scalars is continuous for the Zariski topologies: the localization of an
  `R'`-algebra `A'` at `f` is, as an `R`-algebra, the localization of `A'` at `f`, so
  principal-localization covers of `A'` are covers of the underlying `R`-algebra; and restriction
  of scalars preserves pushouts of algebras, that is, pullbacks in the affine sites. Hence base
  change preserves Zariski sheaves.
* An `R'`-algebra map `A' → B'` sends an ideal `I` of `A'` to the unit ideal, or kills it, exactly
  when it does so as an `R`-algebra map. Hence base change preserves open and closed subfunctors,
  and Zariski-jointly surjective families.
* Restriction of scalars is right adjoint to `A ↦ R' ⊗[R] A`, so the base change of the
  representable functor `h_A` is represented by `R' ⊗[R] A`.

Putting these together, the base change of a FOP scheme, with the base changes of its affine open
charts, is a FOP scheme over `R'`.

## Main declarations

* `TauCeti.FunctorOfPoints.baseChangeFunctor`, `TauCeti.FunctorOfPoints.baseChange`: base change
  of presheaves along `R → R'`.
* `TauCeti.FunctorOfPoints.yonedaCompBaseChangeFunctorIso`: the base change of `h_A` is
  `h_{R' ⊗[R] A}`, naturally in `A`.
* `TauCeti.FunctorOfPoints.isSheaf_baseChange`: base change preserves Zariski sheaves.
* `TauCeti.FunctorOfPoints.IsOpenSubfunctor.baseChangeSubfunctor`,
  `TauCeti.FunctorOfPoints.IsClosedSubfunctor.baseChangeSubfunctor`: base change preserves open
  and closed subfunctors.
* `TauCeti.FunctorOfPoints.IsLocallyRepresentable.baseChange`: the base change of a FOP scheme is
  a FOP scheme.
* `TauCeti.FunctorOfPoints.LocallyRepresentable.baseChange`: base change as a functor from FOP
  schemes over `R` to FOP schemes over `R'`, sending the affine FOP scheme of `A` to that of
  `R' ⊗[R] A` (`TauCeti.FunctorOfPoints.LocallyRepresentable.affineCompBaseChangeIso`).

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, chapter I, §1.
* J. C. Jantzen, *Representations of algebraic groups*, part I, chapter 1.
-/

public section

open CategoryTheory Opposite Limits _root_.CommAlgCat TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']

/-! ### Base change of presheaves -/

/-- **Base change** of presheaves on algebraic affine sites along `R → R'`: precomposition with
restriction of scalars, as a functor from presheaves on `(CommAlgCat R)ᵒᵖ` to presheaves on
`(CommAlgCat R')ᵒᵖ`. Its body is exposed because the values of a base change are,
definitionally, values of the original presheaf at restricted algebras. -/
@[expose] noncomputable def baseChangeFunctor :
    ((CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) ⥤ ((CommAlgCat.{u} R')ᵒᵖᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ _).obj
    (CommAlgCat.restrictScalars.{u} (algebraMap R R')).op.op

/-- The **base change** of a presheaf `F` on `(CommAlgCat R)ᵒᵖ` along `R → R'`: the presheaf on
`(CommAlgCat R')ᵒᵖ` whose value at an `R'`-algebra `A'` is the value of `F` at `A'` regarded as
an `R`-algebra. -/
noncomputable abbrev baseChange (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    (CommAlgCat.{u} R')ᵒᵖᵒᵖ ⥤ Type u :=
  (baseChangeFunctor R R').obj F

variable {R R'}

/-- Base change of a presheaf is its precomposition with restriction of scalars. -/
lemma baseChangeFunctor_obj (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    (baseChangeFunctor R R').obj F =
      (CommAlgCat.restrictScalars.{u} (algebraMap R R')).op.op ⋙ F :=
  (rfl)

/-- The value of the base change of `F` at an `R'`-algebra `A'` is the value of `F` at `A'`
regarded as an `R`-algebra. -/
lemma baseChange_obj (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) (A' : CommAlgCat.{u} R') :
    (baseChange R R' F).obj (op (op A')) =
      F.obj (op (op ((CommAlgCat.restrictScalars.{u} (algebraMap R R')).obj A'))) :=
  (rfl)

/-- An `R'`-algebra map acts on the base change of `F` as the underlying `R`-algebra map acts on
`F`. -/
@[simp]
lemma baseChange_map (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) {A' B' : CommAlgCat.{u} R'}
    (φ : A' ⟶ B') :
    (baseChange R R' F).map φ.op.op =
      F.map ((CommAlgCat.restrictScalars.{u} (algebraMap R R')).map φ).op.op :=
  (rfl)

/-- Base change of a morphism of presheaves is its whiskering by restriction of scalars. -/
@[simp]
lemma baseChangeFunctor_map_app {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G)
    (A' : (CommAlgCat.{u} R')ᵒᵖᵒᵖ) :
    ((baseChangeFunctor R R').map α).app A' =
      α.app (op (op ((CommAlgCat.restrictScalars.{u} (algebraMap R R')).obj
        A'.unop.unop))) :=
  (rfl)

/-! ### Representable presheaves -/

variable (R R') in
/-- The base change of the representable functor `h_A` is represented by `R' ⊗[R] A`, naturally
in `A`: restriction of scalars is right adjoint to extension of scalars. -/
noncomputable def yonedaCompBaseChangeFunctorIso :
    yoneda ⋙ baseChangeFunctor R R' ≅
      (CommAlgCat.extendScalars.{u, u, u} R R').op ⋙ yoneda :=
  (CommAlgCat.extendRestrictScalarsAdj.{u, u, u} R R').op.compYonedaIso.symm

/-- The identification of the base change of `h_A` with `h_{R' ⊗[R] A}` sends an `R`-algebra map
`A ⟶ A'` to the `R'`-algebra map `R' ⊗[R] A ⟶ A'` extending it. -/
@[simp]
lemma yonedaCompBaseChangeFunctorIso_hom_app_app (A : (CommAlgCat.{u} R)ᵒᵖ)
    (A' : (CommAlgCat.{u} R')ᵒᵖᵒᵖ)
    (x : (CommAlgCat.restrictScalars.{u} (algebraMap R R')).op.obj A'.unop ⟶ A) :
    dsimp% ((yonedaCompBaseChangeFunctorIso R R').hom.app A).app A' x =
      ((extendScalarsHomEquiv R R' A.unop A'.unop.unop).symm x.unop).op := by
  -- the components are those of `Adjunction.compYonedaIso` for the opposite adjunction
  refine (Adjunction.compYonedaIso_inv_app_app_apply
    (CommAlgCat.extendRestrictScalarsAdj.{u, u, u} R R').op A A' x).trans ?_
  rw [Adjunction.homEquiv_unit, Adjunction.op_unit_app, ← extendRestrictScalarsAdj_homEquiv,
    Adjunction.homEquiv_counit, op_comp]
  rfl

/-- The base change of a representable presheaf is representable. -/
instance isRepresentable_baseChange (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) [F.IsRepresentable] :
    (baseChange R R' F).IsRepresentable :=
  ((CommAlgCat.extendRestrictScalarsAdj.{u, u, u} R R').op.representableByComp
    F.representableBy).isRepresentable

/-! ### Zariski sheaves -/

/-- Restriction of scalars sends a principal-localization cover of an `R'`-algebra `A'` to a
family generating a Zariski covering sieve of `A'` regarded as an `R`-algebra: the localization
`A'[1/f]` regarded as an `R`-algebra is the localization of the restricted algebra at `f`
(`CommAlgCat.restrictScalarsAwayIso`). -/
theorem generate_map_principalLocalizationPresieve_mem_zariskiTopology
    {A' : CommAlgCat.{u} R'} {n : ℕ} {f : Fin n → A'} (hf : Ideal.span (Set.range f) = ⊤) :
    Sieve.generate ((principalLocalizationPresieve A' f).map
        (CommAlgCat.restrictScalars.{u} (algebraMap R R')).op) ∈
      zariskiTopology R (op ((CommAlgCat.restrictScalars.{u} (algebraMap R R')).obj A')) :=
  -- the elements `f i` of `A'` are elements of the restricted algebra, with the same span
  mem_zariskiTopology_of_away_mem (A := (CommAlgCat.restrictScalars (algebraMap R R')).obj A')
    f hf fun i ↦ ⟨_, (restrictScalarsAwayIso (algebraMap R R') A' (f i)).hom.op, _,
      Presieve.map.of (principalLocalizationPresieve_mk A' f i), Quiver.Hom.unop_inj
        (restrictScalars_map_principalLocalizationMap_comp_restrictScalarsAwayIso_hom _ A' (f i))⟩

/-- Restriction of scalars is continuous for the Zariski topologies. It sends principal
localization covers to covers (`generate_map_principalLocalizationPresieve_mem_zariskiTopology`),
and it preserves pullbacks of affine test objects, which are pushouts of algebras
(`TauCeti.CommAlgCat.preservesColimitsOfShape_restrictScalars_of_isConnected`). -/
instance isContinuous_restrictScalars_op :
    (CommAlgCat.restrictScalars.{u} (algebraMap R R')).op.IsContinuous
      (zariskiTopology R') (zariskiTopology R) where
  op_comp_isSheaf_of_types G := by
    have := preservesLimitsOfShape_op WalkingCospan
      (CommAlgCat.restrictScalars.{u} (algebraMap R R'))
    have hG := (isSheaf_iff_isSheaf_of_type _ _).1 G.property
    rw [← zariskiCoverage_toGrothendieck, Presieve.isSheaf_coverage]
    intro X T hT
    rw [zariskiCoverage_toPrecoverage] at hT
    obtain ⟨n, f, hf, rfl⟩ := mem_zariskiPrecoverage_iff.1 hT
    rw [Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks,
      Presieve.isSheafFor_iff_generate]
    exact hG _ (generate_map_principalLocalizationPresieve_mem_zariskiTopology hf)

/-- The base change of a Zariski sheaf is a Zariski sheaf. -/
theorem isSheaf_baseChange {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (zariskiTopology R) F) :
    Presheaf.IsSheaf (zariskiTopology R') (baseChange R R' F) :=
  (CommAlgCat.restrictScalars.{u} (algebraMap R R')).op.op_comp_isSheaf_of_isSheaf _ _ _ hF

variable (R R') in
/-- Base change as a functor from Zariski sheaves on `(CommAlgCat R)ᵒᵖ` to Zariski sheaves on
`(CommAlgCat R')ᵒᵖ`. Its body is exposed, like that of `baseChangeFunctor`, so that its values
and morphisms are, definitionally, base changes of presheaves and of their morphisms. -/
@[expose] noncomputable def baseChangeSheafFunctor :
    Sheaf (zariskiTopology R) (Type u) ⥤ Sheaf (zariskiTopology R') (Type u) :=
  (CommAlgCat.restrictScalars.{u} (algebraMap R R')).op.sheafPushforwardContinuous
    (Type u) (zariskiTopology R') (zariskiTopology R)

/-- The underlying presheaf of the base change of a Zariski sheaf is the base change of its
underlying presheaf. -/
@[simp]
lemma baseChangeSheafFunctor_obj_obj (F : Sheaf (zariskiTopology R) (Type u)) :
    ((baseChangeSheafFunctor R R').obj F).obj = baseChange R R' F.obj :=
  (rfl)

/-- The base change of a morphism of Zariski sheaves is the base change of the underlying
morphism of presheaves. -/
@[simp]
lemma baseChangeSheafFunctor_map_hom {F G : Sheaf (zariskiTopology R) (Type u)} (α : F ⟶ G) :
    ((baseChangeSheafFunctor R R').map α).hom = (baseChangeFunctor R R').map α.hom :=
  (rfl)

/-! ### Open and closed subfunctors -/

variable (R') in
/-- The **base change** of a subfunctor `G` of `F` along `R → R'`: the subfunctor of the base
change of `F` whose value at an `R'`-algebra `A'` is the value of `G` at `A'` regarded as an
`R`-algebra. -/
noncomputable def baseChangeSubfunctor {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (G : Subfunctor F) : Subfunctor (baseChange R R' F) :=
  G.whiskerLeft (CommAlgCat.restrictScalars.{u} (algebraMap R R')).op.op

/-- A point of the base change of `F` at `A'` lies in the base change of `G` exactly when, as a
point of `F` at `A'` regarded as an `R`-algebra, it lies in `G`. -/
@[simp]
lemma mem_baseChangeSubfunctor_obj_iff {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (G : Subfunctor F)
    {A' : CommAlgCat.{u} R'} (x : (baseChange R R' F).obj (op (op A'))) :
    x ∈ (baseChangeSubfunctor R' G).obj (op (op A')) ↔
      x ∈ G.obj (op (op ((CommAlgCat.restrictScalars.{u} (algebraMap R R')).obj A'))) :=
  Subfunctor.mem_whiskerLeft_obj_iff _ _ x

/-- The base change of the supremum of a family of subfunctors is the supremum of their base
changes. -/
lemma baseChangeSubfunctor_iSup {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {ι : Sort*}
    (U : ι → Subfunctor F) :
    baseChangeSubfunctor R' (⨆ i, U i) = ⨆ i, baseChangeSubfunctor R' (U i) :=
  Subfunctor.whiskerLeft_iSup _ U

/-- The base change of an open subfunctor is open: an `R'`-algebra map sends an ideal to the unit
ideal exactly when the underlying `R`-algebra map does. -/
theorem IsOpenSubfunctor.baseChangeSubfunctor {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    {G : Subfunctor F} (hG : IsOpenSubfunctor G) : IsOpenSubfunctor (baseChangeSubfunctor R' G) :=
  (isOpenSubfunctor_iff _).2 fun A' x ↦
    -- an ideal of the restricted algebra is an ideal of `A'`, and restriction of scalars does not
    -- change the underlying ring maps, so the condition at `A'` is that of `G` at `A'` regarded as
    -- an `R`-algebra
    let ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG _ x
    ⟨I, fun _ φ ↦ by
      rw [mem_baseChangeSubfunctor_obj_iff, baseChange_map]
      exact hI _ ((CommAlgCat.restrictScalars (algebraMap R R')).map φ)⟩

/-- The base change of a closed subfunctor is closed: an `R'`-algebra map kills an ideal exactly
when the underlying `R`-algebra map does. -/
theorem IsClosedSubfunctor.baseChangeSubfunctor {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    {G : Subfunctor F} (hG : IsClosedSubfunctor G) :
    IsClosedSubfunctor (baseChangeSubfunctor R' G) :=
  (isClosedSubfunctor_iff _).2 fun A' x ↦
    -- as for open subfunctors, the condition at `A'` is that of `G` at `A'` regarded as an
    -- `R`-algebra
    let ⟨I, hI⟩ := (isClosedSubfunctor_iff G).1 hG _ x
    ⟨I, fun _ φ ↦ by
      rw [mem_baseChangeSubfunctor_obj_iff, baseChange_map]
      exact hI _ ((CommAlgCat.restrictScalars (algebraMap R R')).map φ)⟩

/-- The base changes of a Zariski-jointly surjective family of subfunctors are Zariski-jointly
surjective: a principal-localization cover of the underlying `R`-algebra of `A'` is a
principal-localization cover of `A'`. -/
theorem JointlySurjectiveZariski.baseChangeSubfunctor {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    {ι : Type*} {U : ι → Subfunctor F} (hU : JointlySurjectiveZariski U) :
    JointlySurjectiveZariski fun i ↦ baseChangeSubfunctor R' (U i) := by
  rw [jointlySurjectiveZariski_iff] at hU ⊢
  -- a point of the base change at `A'` is a point of `F` at the restricted algebra
  intro A' (x : F.obj (op (op ((CommAlgCat.restrictScalars (algebraMap R R')).obj A'))))
  obtain ⟨n, f, hf, hk⟩ := hU _ x
  refine ⟨n, f, hf, fun k ↦ ?_⟩
  obtain ⟨i, hi⟩ := hk k
  -- restrict along `A'[1/fₖ] ≅ (restricted A')[1/fₖ]`
  have h := (U i).map
    (CommAlgCat.restrictScalarsAwayIso (algebraMap R R') A' (f k)).inv.op.op hi
  rw [Set.mem_preimage, ← types_comp_apply (F.map _) (F.map _), ← F.map_comp, ← op_comp,
    ← op_comp, principalLocalizationMap_comp_restrictScalarsAwayIso_inv] at h
  exact ⟨i, (mem_baseChangeSubfunctor_obj_iff _ _).2 h⟩

/-- The base change of a representable subfunctor is representable. -/
instance isRepresentable_baseChangeSubfunctor {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (G : Subfunctor F) [G.toFunctor.IsRepresentable] :
    (baseChangeSubfunctor R' G).toFunctor.IsRepresentable :=
  have : ((CommAlgCat.restrictScalars.{u} (algebraMap R R')).op.op ⋙
      G.toFunctor).IsRepresentable := isRepresentable_baseChange G.toFunctor
  isRepresentable_of_natIso _
    (G.whiskerLeftToFunctorIso (CommAlgCat.restrictScalars.{u} (algebraMap R R')).op.op)

/-! ### FOP schemes -/

variable (R') in
/-- **The base change of a FOP scheme is a FOP scheme.** The base changes of its affine open
charts are affine open charts of the base change. -/
theorem IsLocallyRepresentable.baseChange {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (hF : IsLocallyRepresentable F) : IsLocallyRepresentable (baseChange R R' F) where
  isSheaf := isSheaf_baseChange hF.isSheaf
  exists_cover := by
    obtain ⟨ι, U, hopen, hrep, hcov⟩ := hF.exists_cover
    exact ⟨ι, fun i ↦ baseChangeSubfunctor R' (U i),
      fun i ↦ (hopen i).baseChangeSubfunctor, fun i ↦ have := hrep i; inferInstance,
      hcov.baseChangeSubfunctor⟩

namespace LocallyRepresentable

variable (R R') in
/-- Base change along `R → R'` as a functor from FOP schemes over `R` to FOP schemes over
`R'`. Its body is exposed, like that of `TauCeti.FunctorOfPoints.baseChangeFunctor`, so that the
underlying presheaves and morphisms are, definitionally, base changes. -/
@[expose] noncomputable def baseChange : LocallyRepresentable R ⥤ LocallyRepresentable R' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ baseChangeSheafFunctor R R') fun X ↦
    X.isLocallyRepresentable.baseChange R'

/-- The underlying presheaf of the base change of a FOP scheme is the base change of its
underlying presheaf. -/
@[simp]
lemma baseChange_obj_obj_obj (X : LocallyRepresentable R) :
    ((baseChange R R').obj X).obj.obj = FunctorOfPoints.baseChange R R' X.obj.obj :=
  (rfl)

/-- The base change of a morphism of FOP schemes is the base change of the underlying morphism of
presheaves. -/
@[simp]
lemma baseChange_map_hom_hom {X Y : LocallyRepresentable R} (α : X ⟶ Y) :
    ((baseChange R R').map α).hom.hom = (baseChangeFunctor R R').map α.hom.hom :=
  (rfl)

variable (R R') in
/-- On underlying presheaves, base change of FOP schemes is base change of presheaves. -/
noncomputable def baseChangeCompToPresheafIso :
    baseChange R R' ⋙ toPresheaf R' ≅ toPresheaf R ⋙ baseChangeFunctor R R' :=
  Iso.refl _

variable (R R') in
/-- **Base change of affine FOP schemes.** The base change of the affine FOP scheme of an
`R`-algebra `A` is the affine FOP scheme of `R' ⊗[R] A`, naturally in `A`. -/
noncomputable def affineCompBaseChangeIso :
    affine R ⋙ baseChange R R' ≅
      (CommAlgCat.extendScalars.{u, u, u} R R').op ⋙ affine R' :=
  ((fullyFaithfulToPresheaf R').whiskeringRight _).preimageIso <|
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (baseChangeCompToPresheafIso R R') ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (affineCompToPresheafIso R) _ ≪≫
      yonedaCompBaseChangeFunctorIso R R' ≪≫
      Functor.isoWhiskerLeft _ (affineCompToPresheafIso R').symm ≪≫
      (Functor.associator _ _ _).symm

/-- On underlying presheaves, `affineCompBaseChangeIso` is the identification
`yonedaCompBaseChangeFunctorIso` of the base change of `h_A` with `h_{R' ⊗[R] A}`, transported
along the identifications `affineCompToPresheafIso` of affine FOP schemes with representable
functors. -/
lemma toPresheaf_map_affineCompBaseChangeIso_hom_app (A : (CommAlgCat.{u} R)ᵒᵖ) :
    (toPresheaf R').map ((affineCompBaseChangeIso R R').hom.app A) =
      (baseChangeFunctor R R').map ((affineCompToPresheafIso R).hom.app A) ≫
        (yonedaCompBaseChangeFunctorIso R R').hom.app A ≫
          (affineCompToPresheafIso R').inv.app _ :=
  (NatTrans.congr_app (((fullyFaithfulToPresheaf R').whiskeringRight _).map_preimage _) A).trans
    -- the first component is that of `baseChangeCompToPresheafIso`, an identity
    (by simp only [Iso.trans_hom, NatTrans.comp_app]; exact Category.id_comp _)

end LocallyRepresentable

end TauCeti.FunctorOfPoints
