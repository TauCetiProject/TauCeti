/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Neron.BaseChange
public import TauCeti.AlgebraicGeometry.Neron.Localization
public import TauCeti.AlgebraicGeometry.Neron.GroupLaw
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.RingTheory.Kaehler.Section
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank

/-!
# The invariant-differential lattice of a Néron model

For a Néron model `M` of an abelian variety over a base `S`, the sheaf of invariant differentials
is `ω_M = e^* Ω¹_{M/S}`, where `e : S → M` is the identity section. This file defines that
sheaf and its determinant, the integral Hodge line. It compares invariant differentials with the
generic fibre, with base changes and localizations, and with the conormal module of an affine
chart through the identity section. It also proves functoriality of pullback along extended
homomorphisms of Néron models and computes the rank over a connected base.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj TensorProduct
open KaehlerDifferential

namespace TauCeti.AlgebraicGeometry.Neron

variable {T S : Scheme.{u}} {j : T ⟶ S} {A : Over T} [MonObj A]

/-- The identity section of a model, the unique section extending the unit of the generic fibre. -/
noncomputable def unitSection (M : NeronModel j A) : Over.mk (𝟙 S) ⟶ M.model :=
  (M.existsUnique_section (P := @Smooth) inferInstance η[A]).choose

/-- The identity section restricts to the unit section of the generic fibre. -/
theorem unitSection_spec (M : NeronModel j A) :
    j ≫ (unitSection M).left = (η[A]).left ≫ M.genericι :=
  (M.existsUnique_section (P := @Smooth) inferInstance η[A]).choose_spec.1

/-- Any section of the model extending the unit section of the generic fibre is the identity. -/
theorem unitSection_unique (M : NeronModel j A) {s : Over.mk (𝟙 S) ⟶ M.model}
    (hs : j ≫ s.left = (η[A]).left ≫ M.genericι) : s = unitSection M :=
  (M.existsUnique_section (P := @Smooth) inferInstance η[A]).choose_spec.2 s hs

/-- The unit projection lemma for a base change of a monoid object. -/
private lemma unit_left_comp_fst {S S' : Scheme.{u}} (g : S' ⟶ S) (G : Over S) [MonObj G] :
    (η[(Over.pullback g).obj G]).left ≫ pullback.fst G.hom g = g ≫ (η[G]).left := by
  rw [Functor.obj.η_def]
  simp only [Over.comp_left, Over.pullback_map_left, Over.ε_pullback_left]
  simp only [Over.tensorUnit_left, Over.pullback_obj_left, Over.tensorUnit_hom, Category.assoc,
    limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app,
    pullback_inv_snd_fst_of_left_isIso_assoc, IsIso.inv_id, Category.id_comp]

/-- The base change of the identity section along a morphism of bases. -/
noncomputable def baseChangeUnitSection {S' : Scheme.{u}} (M : NeronModel j A) (g : S' ⟶ S) :
    Over.mk (𝟙 S') ⟶ (Over.pullback g).obj M.model :=
  Over.homMk (pullback.lift (g ≫ (unitSection M).left) (𝟙 S')
    (by simp [Over.w (unitSection M)])) (by simp)

/-- The base-changed identity section composed with the projection to the original model is the
original identity section composed with the base-change morphism. -/
@[simp] theorem baseChangeUnitSection_left_fst {S' : Scheme.{u}} (M : NeronModel j A)
    (g : S' ⟶ S) :
    ((baseChangeUnitSection M g).left) ≫ pullback.fst M.model.hom g =
      g ≫ (unitSection M).left :=
  pullback.lift_fst _ _ _

/-- The base-changed identity section projects to the identity of the new base. -/
@[simp] theorem baseChangeUnitSection_left_snd {S' : Scheme.{u}} (M : NeronModel j A)
    (g : S' ⟶ S) :
    ((baseChangeUnitSection M g).left) ≫ pullback.snd M.model.hom g = 𝟙 S' :=
  pullback.lift_snd _ _ _


/-- The identity section of a base change of a Néron model is the base change of the identity
section. -/
theorem baseChange_unitSection {T' S' : Scheme.{u}} {j' : T' ⟶ S'} {g' : T' ⟶ T}
    {g : S' ⟶ S} (sq : IsPullback j' g' g j) [Smooth g] (M : NeronModel j A) :
    (unitSection (NeronModel.baseChange sq M)).left = (baseChangeUnitSection M g).left := by
  let s : Over.mk (𝟙 S') ⟶ (NeronModel.baseChange sq M).model := baseChangeUnitSection M g
  have hs_fst : s.left ≫ pullback.fst M.model.hom g = g ≫ (unitSection M).left :=
    baseChangeUnitSection_left_fst M g
  have hs_snd : s.left ≫ pullback.snd M.model.hom g = 𝟙 S' :=
    baseChangeUnitSection_left_snd M g
  have hOver : s = unitSection (NeronModel.baseChange sq M) := by
    refine unitSection_unique (M := NeronModel.baseChange sq M) (s := s) ?_
    apply pullback.hom_ext (f := M.model.hom) (g := g)
    · change j' ≫ (s.left ≫ pullback.fst M.model.hom g) =
        (η[(Over.pullback g').obj A]).left ≫
          ((NeronModel.baseChange sq M).genericι ≫ pullback.fst M.model.hom g)
      rw [hs_fst, NeronModel.baseChange_genericι_comp_fst sq M]
      calc j' ≫ (g ≫ (unitSection M).left)
          = (j' ≫ g) ≫ (unitSection M).left := by rw [← Category.assoc]
        _ = (g' ≫ j) ≫ (unitSection M).left := by rw [sq.w]
        _ = g' ≫ (j ≫ (unitSection M).left) := by rw [Category.assoc]
        _ = g' ≫ ((η[A]).left ≫ M.genericι) := by rw [unitSection_spec M]
        _ = (g' ≫ (η[A]).left) ≫ M.genericι := by rw [← Category.assoc]
        _ = ((η[(Over.pullback g').obj A]).left ≫ pullback.fst A.hom g') ≫ M.genericι := by
              rw [unit_left_comp_fst g' A]
        _ = (η[(Over.pullback g').obj A]).left ≫
              (pullback.fst A.hom g' ≫ M.genericι) := by rw [Category.assoc]
    · change j' ≫ (s.left ≫ pullback.snd M.model.hom g) =
        (η[(Over.pullback g').obj A]).left ≫
          ((NeronModel.baseChange sq M).genericι ≫ pullback.snd M.model.hom g)
      rw [hs_snd]
      change j' ≫ 𝟙 S' =
        (η[(Over.pullback g').obj A]).left ≫
          ((NeronModel.baseChange sq M).genericι ≫
            (NeronModel.baseChange sq M).model.hom)
      rw [(NeronModel.baseChange sq M).genericι_comp_hom]
      calc j' ≫ 𝟙 S'
          = j' := by rw [Category.comp_id]
        _ = (𝟙 T') ≫ j' := by rw [Category.id_comp]
        _ = ((η[(Over.pullback g').obj A]).left ≫ ((Over.pullback g').obj A).hom) ≫ j' := by
              rw [Over.w (η[(Over.pullback g').obj A])]
              simp [Over.tensorUnit_hom]
        _ = (η[(Over.pullback g').obj A]).left ≫
              (((Over.pullback g').obj A).hom ≫ j') := by rw [Category.assoc]
  have hleft : s.left = (unitSection (NeronModel.baseChange sq M)).left :=
    congrArg Over.Hom.left hOver
  exact hleft.symm

/-- The identity section of a localized Néron model is the base change of the identity section. -/
theorem localize_unitSection {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [MonObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (unitSection (M.localize s)).left =
      (baseChangeUnitSection M (S.fromSpecStalk s)).left := by
  let L : Over.mk (𝟙 (Spec (S.presheaf.stalk s))) ⟶ (M.localize s).model :=
    baseChangeUnitSection M (S.fromSpecStalk s)
  have hL_fst : L.left ≫ pullback.fst M.model.hom (S.fromSpecStalk s) =
      S.fromSpecStalk s ≫ (unitSection M).left :=
    baseChangeUnitSection_left_fst M (S.fromSpecStalk s)
  have hL_snd : L.left ≫ pullback.snd M.model.hom (S.fromSpecStalk s) =
      𝟙 (Spec (S.presheaf.stalk s)) :=
    baseChangeUnitSection_left_snd M (S.fromSpecStalk s)
  have hOver : L = unitSection (M.localize s) := by
    refine unitSection_unique (M := M.localize s) (s := L) ?_
    apply pullback.hom_ext (f := M.model.hom) (g := S.fromSpecStalk s)
    · change S.specFunctionFieldToSpecStalk s ≫
          (L.left ≫ pullback.fst M.model.hom (S.fromSpecStalk s)) =
        (η[A]).left ≫
          ((M.localize s).genericι ≫ pullback.fst M.model.hom (S.fromSpecStalk s))
      rw [hL_fst, NeronModel.localize_genericι_comp_fst]
      calc S.specFunctionFieldToSpecStalk s ≫
            (S.fromSpecStalk s ≫ (unitSection M).left)
          = (S.specFunctionFieldToSpecStalk s ≫ S.fromSpecStalk s) ≫
              (unitSection M).left := by rw [← Category.assoc]
        _ = S.fromSpecStalk (genericPoint S) ≫ (unitSection M).left := by
              rw [S.specFunctionFieldToSpecStalk_fromSpecStalk s]
        _ = (η[A]).left ≫ M.genericι := by rw [unitSection_spec M]
    · change S.specFunctionFieldToSpecStalk s ≫
          (L.left ≫ pullback.snd M.model.hom (S.fromSpecStalk s)) =
        (η[A]).left ≫
          ((M.localize s).genericι ≫ pullback.snd M.model.hom (S.fromSpecStalk s))
      rw [hL_snd]
      change S.specFunctionFieldToSpecStalk s ≫ 𝟙 (Spec (S.presheaf.stalk s)) =
        (η[A]).left ≫ ((M.localize s).genericι ≫ (M.localize s).model.hom)
      rw [(M.localize s).genericι_comp_hom]
      calc S.specFunctionFieldToSpecStalk s ≫ 𝟙 (Spec (S.presheaf.stalk s))
          = S.specFunctionFieldToSpecStalk s := by rw [Category.comp_id]
        _ = (𝟙 (Spec S.functionField)) ≫ S.specFunctionFieldToSpecStalk s := by
              rw [Category.id_comp]
        _ = ((η[A]).left ≫ A.hom) ≫ S.specFunctionFieldToSpecStalk s := by
              rw [Over.w (η[A])]
              simp [Over.tensorUnit_hom]
        _ = (η[A]).left ≫ (A.hom ≫ S.specFunctionFieldToSpecStalk s) := by
              rw [Category.assoc]
  exact (congrArg Over.Hom.left hOver).symm

/-- The sheaf of invariant differentials of a Néron model, `ω_M = e^* Ω¹_{M/S}`, where `e` is
the identity section. -/
noncomputable abbrev DifferentialLattice (M : NeronModel j A) : S.Modules :=
  (Scheme.Modules.pullback (unitSection M).left).obj M.model.hom.relativeDifferentials

namespace NeronDifferentials

/-- The invariant differentials of a Néron model, as a finite locally free sheaf on the base. -/
noncomputable abbrev bundle (M : NeronModel j A) : FiniteLocallyFreeSheaf S :=
  (FiniteLocallyFreeSheaf.pullback (unitSection M).left).obj
    M.model.hom.relativeDifferentialsBundle

/-- The underlying sheaf of the finite locally free bundle is `ω_M`. -/
theorem bundle_obj (M : NeronModel j A) : (bundle M).obj = DifferentialLattice M :=
  (FiniteLocallyFreeSheaf.pullback_obj_obj (unitSection M).left
    M.model.hom.relativeDifferentialsBundle).trans <|
    congrArg (Scheme.Modules.pullback (unitSection M).left).obj
      M.model.hom.relativeDifferentialsBundle_obj

/-- The determinant of the invariant differentials of a Néron model: the integral Hodge line. -/
noncomputable abbrev det (M : NeronModel j A) : InvertibleSheaf S :=
  FiniteLocallyFreeSheaf.det (bundle M)

/-- The identity section of a Néron model pulls back its invariant differentials to those of
the generic fibre. -/
noncomputable def genericIso (M : NeronModel j A) :
    (Scheme.Modules.pullback j).obj (DifferentialLattice M) ≅
      TauCeti.GroupScheme.invariantDifferentials A := by
  let H : IsPullback M.genericι A.hom M.model.hom j := M.isPullback_genericι
  have hunit : j ≫ (unitSection M).left = (η[A]).left ≫ M.genericι :=
    unitSection_spec M
  -- Pull back Ω_{M/S} along the identity section, then along `j`.
  let i1 : (Scheme.Modules.pullback j).obj
        ((Scheme.Modules.pullback (unitSection M).left).obj
          M.model.hom.relativeDifferentials) ≅
      (Scheme.Modules.pullback (j ≫ (unitSection M).left)).obj
        M.model.hom.relativeDifferentials :=
    (Scheme.Modules.pullbackComp j (unitSection M).left).app
      M.model.hom.relativeDifferentials
  let i2 : (Scheme.Modules.pullback (j ≫ (unitSection M).left)).obj
        M.model.hom.relativeDifferentials ≅
      (Scheme.Modules.pullback ((η[A]).left ≫ M.genericι)).obj
        M.model.hom.relativeDifferentials :=
    (Scheme.Modules.pullbackCongr hunit).app M.model.hom.relativeDifferentials
  let i3 : (Scheme.Modules.pullback ((η[A]).left ≫ M.genericι)).obj
        M.model.hom.relativeDifferentials ≅
      (Scheme.Modules.pullback (η[A]).left).obj
        ((Scheme.Modules.pullback M.genericι).obj M.model.hom.relativeDifferentials) :=
    ((Scheme.Modules.pullbackComp (η[A]).left M.genericι).app
      M.model.hom.relativeDifferentials).symm
  let i4 : (Scheme.Modules.pullback (η[A]).left).obj
        ((Scheme.Modules.pullback M.genericι).obj M.model.hom.relativeDifferentials) ≅
      (Scheme.Modules.pullback (η[A]).left).obj A.hom.relativeDifferentials :=
    (Scheme.Modules.pullback (η[A]).left).mapIso H.relativeDifferentialsBaseChangeIso
  exact i1 ≪≫ i2 ≪≫ i3 ≪≫ i4 ≪≫
    eqToIso (TauCeti.GroupScheme.invariantDifferentials_def A).symm

/-- Base change of the invariant differentials of a Néron model along a smooth morphism of
bases. -/
noncomputable def baseChangeIso {T' S' : Scheme.{u}} {j' : T' ⟶ S'} {g' : T' ⟶ T}
    {g : S' ⟶ S} (sq : IsPullback j' g' g j) [Smooth g] (M : NeronModel j A) :
    (Scheme.Modules.pullback g).obj (DifferentialLattice M) ≅
      DifferentialLattice (NeronModel.baseChange sq M) := by
  let N := NeronModel.baseChange sq M
  let p := pullback.fst M.model.hom g
  let H : IsPullback p N.model.hom M.model.hom g := IsPullback.of_hasPullback M.model.hom g
  have hunit : (unitSection N).left = (baseChangeUnitSection M g).left :=
    baseChange_unitSection sq M
  have hleft : (unitSection N).left ≫ p = g ≫ (unitSection M).left := by
    rw [hunit]
    exact baseChangeUnitSection_left_fst M g
  let i1 : (Scheme.Modules.pullback g).obj
        ((Scheme.Modules.pullback (unitSection M).left).obj
          M.model.hom.relativeDifferentials) ≅
      (Scheme.Modules.pullback (g ≫ (unitSection M).left)).obj
        M.model.hom.relativeDifferentials :=
    (Scheme.Modules.pullbackComp g (unitSection M).left).app
      M.model.hom.relativeDifferentials
  let i2 : (Scheme.Modules.pullback (g ≫ (unitSection M).left)).obj
        M.model.hom.relativeDifferentials ≅
      (Scheme.Modules.pullback ((unitSection N).left ≫ p)).obj
        M.model.hom.relativeDifferentials :=
    (Scheme.Modules.pullbackCongr hleft.symm).app M.model.hom.relativeDifferentials
  let i3 : (Scheme.Modules.pullback ((unitSection N).left ≫ p)).obj
        M.model.hom.relativeDifferentials ≅
      (Scheme.Modules.pullback (unitSection N).left).obj
        ((Scheme.Modules.pullback p).obj M.model.hom.relativeDifferentials) :=
    ((Scheme.Modules.pullbackComp (unitSection N).left p).app
      M.model.hom.relativeDifferentials).symm
  let i4 : (Scheme.Modules.pullback (unitSection N).left).obj
        ((Scheme.Modules.pullback p).obj M.model.hom.relativeDifferentials) ≅
      (Scheme.Modules.pullback (unitSection N).left).obj N.model.hom.relativeDifferentials :=
    (Scheme.Modules.pullback (unitSection N).left).mapIso H.relativeDifferentialsBaseChangeIso
  exact i1 ≪≫ i2 ≪≫ i3 ≪≫ i4

/-- Localization of the invariant differentials of a Néron model at a point of the base. -/
noncomputable def localize {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [MonObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (Scheme.Modules.pullback (S.fromSpecStalk s)).obj (DifferentialLattice M) ≅
      DifferentialLattice (M.localize s) := by
  let g := S.fromSpecStalk s
  let N := M.localize s
  let p := pullback.fst M.model.hom g
  let H : IsPullback p N.model.hom M.model.hom g := IsPullback.of_hasPullback M.model.hom g
  have hunit : (unitSection N).left = (baseChangeUnitSection M g).left :=
    localize_unitSection M s
  have hleft : (unitSection N).left ≫ p = g ≫ (unitSection M).left := by
    rw [hunit]
    exact baseChangeUnitSection_left_fst M g
  let i1 : (Scheme.Modules.pullback g).obj
        ((Scheme.Modules.pullback (unitSection M).left).obj
          M.model.hom.relativeDifferentials) ≅
      (Scheme.Modules.pullback (g ≫ (unitSection M).left)).obj
        M.model.hom.relativeDifferentials :=
    (Scheme.Modules.pullbackComp g (unitSection M).left).app
      M.model.hom.relativeDifferentials
  let i2 : (Scheme.Modules.pullback (g ≫ (unitSection M).left)).obj
        M.model.hom.relativeDifferentials ≅
      (Scheme.Modules.pullback ((unitSection N).left ≫ p)).obj
        M.model.hom.relativeDifferentials :=
    (Scheme.Modules.pullbackCongr hleft.symm).app M.model.hom.relativeDifferentials
  let i3 : (Scheme.Modules.pullback ((unitSection N).left ≫ p)).obj
        M.model.hom.relativeDifferentials ≅
      (Scheme.Modules.pullback (unitSection N).left).obj
        ((Scheme.Modules.pullback p).obj M.model.hom.relativeDifferentials) :=
    ((Scheme.Modules.pullbackComp (unitSection N).left p).app
      M.model.hom.relativeDifferentials).symm
  let i4 : (Scheme.Modules.pullback (unitSection N).left).obj
        ((Scheme.Modules.pullback p).obj M.model.hom.relativeDifferentials) ≅
      (Scheme.Modules.pullback (unitSection N).left).obj N.model.hom.relativeDifferentials :=
    (Scheme.Modules.pullback (unitSection N).left).mapIso H.relativeDifferentialsBaseChangeIso
  exact i1 ≪≫ i2 ≪≫ i3 ≪≫ i4

/-- The determinant (integral Hodge line) commutes with localization of a Néron model. -/
noncomputable def detLocalize {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [MonObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (InvertibleSheaf.pullback (S.fromSpecStalk s)).obj (det M) ≅
      det (M.localize s) := by
  let g := S.fromSpecStalk s
  let eModule : ((FiniteLocallyFreeSheaf.pullback g).obj (bundle M)).obj ≅
      (bundle (M.localize s)).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g (bundle M)) ≪≫
      eqToIso (congrArg (Scheme.Modules.pullback g).obj (bundle_obj M)) ≪≫
      localize M s ≪≫
      eqToIso (bundle_obj (M.localize s)).symm
  let e : (FiniteLocallyFreeSheaf.pullback g).obj (bundle M) ≅ bundle (M.localize s) :=
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree (Spec (S.presheaf.stalk s)))
      eModule
  exact FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g e

/-- Base change of invariant differentials along an étale morphism of bases. -/
noncomputable def etaleBasechange {T' S' : Scheme.{u}} {j' : T' ⟶ S'} {g' : T' ⟶ T}
    {g : S' ⟶ S} (sq : IsPullback j' g' g j) [Etale g] (M : NeronModel j A) :
    (Scheme.Modules.pullback g).obj (DifferentialLattice M) ≅
      DifferentialLattice (NeronModel.baseChange sq M) :=
  baseChangeIso sq M

omit [MonObj A] in
/-- The commutative square expressing that a morphism of model schemes is over the base. -/
private theorem pullbackMapCommSq {B : Over T} {M : NeronModel j A} {N : NeronModel j B}
    (f : M.model ⟶ N.model) : CommSq f.left M.model.hom N.model.hom (𝟙 S) :=
  CommSq.mk (by rw [Over.w f, Category.comp_id])

/-- The comparison from the iterated pullback along a model morphism and the identity section
to the invariant differentials of the source model. -/
private noncomputable def pullbackMapFactor {B : Over T}
    (M : NeronModel j A) (N : NeronModel j B) (f : M.model ⟶ N.model) :
    (Scheme.Modules.pullback ((unitSection M).left ≫ f.left)).obj
        N.model.hom.relativeDifferentials ⟶ DifferentialLattice M :=
  (Scheme.Modules.pullbackComp (unitSection M).left f.left).inv.app
      N.model.hom.relativeDifferentials ≫
    (Scheme.Modules.pullback (unitSection M).left).map
      (pullbackMapCommSq f).relativeDifferentialsPullbackHom

/-- The map on invariant differentials induced by a morphism of models extending the identity on
the base, compatible with the identity sections. -/
noncomputable def pullbackMap (M : NeronModel j A) {B : Over T} [MonObj B]
    (N : NeronModel j B) (f : M.model ⟶ N.model)
    (hleft : (unitSection M).left ≫ f.left = (unitSection N).left) :
    DifferentialLattice N ⟶ DifferentialLattice M :=
  ((Scheme.Modules.pullbackCongr hleft).symm.app
      N.model.hom.relativeDifferentials).hom ≫
    pullbackMapFactor M N f

/-- The map induced on invariant differentials by an extended homomorphism of Néron models. -/
noncomputable def pullback {B : Over T} [MonObj B] {M : NeronModel j A}
    {N : NeronModel j B} (φ : A ⟶ B) [IsMonHom φ] :
    DifferentialLattice N ⟶ DifferentialLattice M :=
  let f : M.model ⟶ N.model := NeronModel.extendHom M N φ
  have hleft : (unitSection M).left ≫ f.left = (unitSection N).left := by
    have hsec : unitSection M ≫ f = unitSection N := by
      apply unitSection_unique
      change j ≫ ((unitSection M).left ≫ f.left) = (η[B]).left ≫ N.genericι
      have hφ : (η[A]).left ≫ φ.left = (η[B]).left := by
        have h := congrArg Over.Hom.left (IsMonHom.one_hom φ)
        rwa [Over.comp_left] at h
      rw [← Category.assoc, unitSection_spec M, Category.assoc,
        NeronModel.genericι_comp_extendHom_left, ← Category.assoc, hφ]
    exact congrArg Over.Hom.left hsec
  pullbackMap M N f hleft

private lemma extendHom_unitSection {B : Over T} [MonObj B] {M : NeronModel j A}
    {N : NeronModel j B} (φ : A ⟶ B) [IsMonHom φ] :
    (unitSection M).left ≫ (NeronModel.extendHom M N φ).left = (unitSection N).left := by
  have hsec : unitSection M ≫ NeronModel.extendHom M N φ = unitSection N := by
    apply unitSection_unique
    change j ≫ ((unitSection M).left ≫ (NeronModel.extendHom M N φ).left) =
      (η[B]).left ≫ N.genericι
    have hφ : (η[A]).left ≫ φ.left = (η[B]).left := by
      have h := congrArg Over.Hom.left (IsMonHom.one_hom φ)
      rwa [Over.comp_left] at h
    rw [← Category.assoc, unitSection_spec M, Category.assoc,
      NeronModel.genericι_comp_extendHom_left, ← Category.assoc, hφ]
  exact congrArg Over.Hom.left hsec

private lemma pullbackCongr_symm_app_hom_eq {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (Ω : Y.Modules) :
    ((Scheme.Modules.pullbackCongr h).symm.app Ω).hom =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj Ω) h.symm) := by
  simp only [Scheme.Modules.pullbackCongr, eqToIso, Iso.symm, Iso.app, eqToHom_app]

private lemma pullbackMapFactor_apply_pullbackSections {B : Over T}
    (M : NeronModel j A) (N : NeronModel j B) (f : M.model ⟶ N.model)
    (U : N.model.left.Opens) (a : Γ(N.model.left, U)) :
    (pullbackMapFactor M N f).app (((unitSection M).left ≫ f.left) ⁻¹ᵁ U)
      (((unitSection M).left ≫ f.left).pullbackSections N.model.hom.relativeDifferentials U
        (N.model.hom.universalDerivation.d (X := .op U) a)) =
    (unitSection M).left.pullbackSectionsLE M.model.hom.relativeDifferentials
      (f.left ⁻¹ᵁ U) (((unitSection M).left ≫ f.left) ⁻¹ᵁ U)
      (le_of_eq (Scheme.Hom.comp_preimage (unitSection M).left f.left U))
      ((pullbackMapCommSq f).relativeDifferentialsPullbackHom.app (f.left ⁻¹ᵁ U)
        (f.left.pullbackSectionsLE N.model.hom.relativeDifferentials U
          (f.left ⁻¹ᵁ U) le_rfl
          (N.model.hom.universalDerivation.d (X := .op U) a))) := by
  unfold pullbackMapFactor
  rw [Scheme.Modules.Hom.comp_app]
  have h := Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE f.left
    N.model.hom.relativeDifferentials U (unitSection M).left (f.left ⁻¹ᵁ U) le_rfl
    (pullbackMapCommSq f).relativeDifferentialsPullbackHom
    (le_of_eq (Scheme.Hom.comp_preimage (unitSection M).left f.left U))
    (N.model.hom.universalDerivation.d (X := .op U) a)
  rw [Scheme.Hom.pullbackSectionsLE_self ((unitSection M).left ≫ f.left)
    N.model.hom.relativeDifferentials U
    (N.model.hom.universalDerivation.d (X := .op U) a)] at h
  exact h

private lemma pullbackMap_apply_pullbackSections {B : Over T} [MonObj B]
    (M : NeronModel j A) (N : NeronModel j B)
    (f : M.model ⟶ N.model)
    (hleft : (unitSection M).left ≫ f.left = (unitSection N).left)
    (U : N.model.left.Opens) (a : Γ(N.model.left, U)) :
    (pullbackMap M N f hleft).app ((unitSection N).left ⁻¹ᵁ U)
      ((unitSection N).left.pullbackSections N.model.hom.relativeDifferentials U
        (N.model.hom.universalDerivation.d (X := .op U) a)) =
    (unitSection M).left.pullbackSectionsLE M.model.hom.relativeDifferentials
      (f.left ⁻¹ᵁ U) ((unitSection N).left ⁻¹ᵁ U)
      (by
        have hEq : (unitSection M).left ⁻¹ᵁ (f.left ⁻¹ᵁ U) =
            (unitSection N).left ⁻¹ᵁ U := by
          rw [← Scheme.Hom.comp_preimage, hleft]
        exact hEq.ge)
      (M.model.hom.universalDerivation.d (X := .op (f.left ⁻¹ᵁ U))
        (f.left.app U a)) := by
  let ΩN := N.model.hom.relativeDifferentials
  let ΩM := M.model.hom.relativeDifferentials
  let eM := (unitSection M).left
  let eN := (unitSection N).left
  let V := eN ⁻¹ᵁ U
  rw [show pullbackMap M N f hleft =
      ((Scheme.Modules.pullbackCongr hleft).symm.app ΩN).hom ≫
        pullbackMapFactor M N f from rfl]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackCongr_symm_app_hom_eq hleft ΩN]
  change ((eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ΩN) hleft.symm) ≫
      pullbackMapFactor M N f).app V)
    (eN.pullbackSections ΩN U (N.model.hom.universalDerivation.d (X := .op U) a)) = _
  rw [Scheme.Modules.eqToHom_comp_app_pullbackSections hleft.symm ΩN
    (pullbackMapFactor M N f) U (N.model.hom.universalDerivation.d (X := .op U) a)]
  rw [pullbackMapFactor_apply_pullbackSections M N f U a]
  rw [CommSq.relativeDifferentialsPullbackHom_app_pullbackSectionsLE_d]
  rw [Scheme.Hom.appLE_eq_app]
  have hVle : V ≤ ((eM ≫ f.left) ⁻¹ᵁ U) := by
    rw [show V = (eM ≫ f.left) ⁻¹ᵁ U from
      congrArg (fun k ↦ k ⁻¹ᵁ U) hleft.symm]
  convert Scheme.Hom.presheaf_map_pullbackSectionsLE eM ΩM (f.left ⁻¹ᵁ U)
    ((eM ≫ f.left) ⁻¹ᵁ U) (le_of_eq (Scheme.Hom.comp_preimage eM f.left U))
    (homOfLE hVle)
    (M.model.hom.universalDerivation.d (X := .op (f.left ⁻¹ᵁ U))
      (f.left.app U a)) using 2
  congr 1

private lemma pullbackMap_apply_pullbackSectionsLE {B : Over T} [MonObj B]
    (M : NeronModel j A) (N : NeronModel j B)
    (f : M.model ⟶ N.model)
    (hleft : (unitSection M).left ≫ f.left = (unitSection N).left)
    (V : N.model.left.Opens) (W : S.Opens)
    (hW : W ≤ (unitSection N).left ⁻¹ᵁ V) (b : Γ(N.model.left, V)) :
    (pullbackMap M N f hleft).app W
      ((unitSection N).left.pullbackSectionsLE N.model.hom.relativeDifferentials V W hW
        (N.model.hom.universalDerivation.d (X := .op V) b)) =
    (unitSection M).left.pullbackSectionsLE M.model.hom.relativeDifferentials
      (f.left ⁻¹ᵁ V) W
      (by rw [← Scheme.Hom.comp_preimage, hleft]; exact hW)
      (M.model.hom.universalDerivation.d (X := .op (f.left ⁻¹ᵁ V))
        (f.left.app V b)) := by
  let ΩN : N.model.left.Modules := N.model.hom.relativeDifferentials
  let ΩM : M.model.left.Modules := M.model.hom.relativeDifferentials
  change (pullbackMap M N f hleft).app W
      ((unitSection N).left.pullbackSectionsLE ΩN V W hW
        (N.model.hom.universalDerivation.d (X := .op V) b)) =
    (unitSection M).left.pullbackSectionsLE ΩM (f.left ⁻¹ᵁ V) W
      (by rw [← Scheme.Hom.comp_preimage, hleft]; exact hW)
      (M.model.hom.universalDerivation.d (X := .op (f.left ⁻¹ᵁ V)) (f.left.app V b))
  rw [Scheme.Hom.pullbackSectionsLE_apply (unitSection N).left ΩN V W hW
    (N.model.hom.universalDerivation.d (X := .op V) b)]
  rw [Scheme.Modules.Hom.naturality_apply (pullbackMap M N f hleft) (homOfLE hW)
    ((unitSection N).left.pullbackSections ΩN V
      (N.model.hom.universalDerivation.d (X := .op V) b))]
  rw [show (pullbackMap M N f hleft).app ((unitSection N).left ⁻¹ᵁ V)
      ((unitSection N).left.pullbackSections ΩN V
        (N.model.hom.universalDerivation.d (X := .op V) b)) =
      (unitSection M).left.pullbackSectionsLE ΩM (f.left ⁻¹ᵁ V)
        ((unitSection N).left ⁻¹ᵁ V)
        (by rw [← Scheme.Hom.comp_preimage, hleft])
        (M.model.hom.universalDerivation.d (X := .op (f.left ⁻¹ᵁ V))
          (f.left.app V b)) from
    pullbackMap_apply_pullbackSections M N f hleft V b]
  rw [Scheme.Hom.presheaf_map_pullbackSectionsLE (unitSection M).left ΩM
    (f.left ⁻¹ᵁ V) ((unitSection N).left ⁻¹ᵁ V)
    (by rw [← Scheme.Hom.comp_preimage, hleft])
    (homOfLE hW)
    (M.model.hom.universalDerivation.d (X := .op (f.left ⁻¹ᵁ V)) (f.left.app V b))]

private lemma pullbackMap_congr {B : Over T} [MonObj B] {M : NeronModel j A}
    {N : NeronModel j B} {f g : M.model ⟶ N.model} (hfg : f = g)
    (hf : (unitSection M).left ≫ f.left = (unitSection N).left)
    (hg : (unitSection M).left ≫ g.left = (unitSection N).left) :
    pullbackMap M N f hf = pullbackMap M N g hg := by
  subst hfg
  rw [Subsingleton.elim hf hg]

private lemma pullbackMap_hleft_irrel {B : Over T} [MonObj B] (M : NeronModel j A)
    (N : NeronModel j B) (f : M.model ⟶ N.model)
    (hf hg : (unitSection M).left ≫ f.left = (unitSection N).left) :
    pullbackMap M N f hf = pullbackMap M N f hg := by
  rw [Subsingleton.elim hf hg]

private lemma pullback_eq_pullbackMap {B : Over T} [MonObj B] {M : NeronModel j A}
    {N : NeronModel j B} (φ : A ⟶ B) [IsMonHom φ]
    (hleft : (unitSection M).left ≫ (NeronModel.extendHom M N φ).left =
      (unitSection N).left) :
    pullback (M := M) (N := N) φ =
      pullbackMap M N (NeronModel.extendHom M N φ) hleft := by
  unfold pullback
  dsimp only

private lemma pullbackMap_id (M : NeronModel j A)
    (hleft : (unitSection M).left ≫ Over.Hom.left (𝟙 M.model) = (unitSection M).left) :
    pullbackMap M M (𝟙 M.model) hleft = 𝟙 (DifferentialLattice M) := by
  unfold pullbackMap pullbackMapFactor
  simp only [Over.id_left, CommSq.relativeDifferentialsPullbackHom_id]
  rw [Scheme.Modules.pseudofunctor_left_unitality_app]
  simp only [Scheme.Modules.pullbackCongr, eqToIso, Iso.symm, Iso.app,
    eqToHom_app, eqToHom_trans, eqToHom_refl]

/-- Pullback of invariant differentials along the identity of a model is the identity. -/
theorem map_id (M : NeronModel j A) :
    pullback (M := M) (N := M) (A := A) (B := A) (𝟙 A) = 𝟙 (DifferentialLattice M) := by
  let f : M.model ⟶ M.model := M.extendHom M (𝟙 A)
  have hf : (unitSection M).left ≫ f.left = (unitSection M).left := by
    rw [show f = 𝟙 M.model from NeronModel.extendHom_id M]
    rfl
  have hg : (unitSection M).left ≫ Over.Hom.left (𝟙 M.model) = (unitSection M).left := rfl
  rw [pullback_eq_pullbackMap (M := M) (N := M) (𝟙 A) hf]
  rw [pullbackMap_congr (A := A) (M := M) (N := M) (f := f)
    (g := 𝟙 M.model) (NeronModel.extendHom_id M) hf hg]
  exact pullbackMap_id M hg

/-- Pullback of invariant differentials is contravariantly functorial in the morphism of models. -/
theorem map_comp {B C : Over T} [MonObj B] [MonObj C]
    {M : NeronModel j A} {N : NeronModel j B} {P : NeronModel j C}
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ] :
    pullback (M := M) (N := P) (φ ≫ ψ) =
      pullback (M := N) (N := P) ψ ≫ pullback (M := M) (N := N) φ := by
  have : IsMonHom (φ ≫ ψ) := inferInstance
  let fφ := NeronModel.extendHom M N φ
  let fψ := NeronModel.extendHom N P ψ
  let fcomp := NeronModel.extendHom M P (φ ≫ ψ)
  have hfcomp : fcomp = fφ ≫ fψ := (NeronModel.extendHom_comp M N P φ ψ).symm
  let hcomp : (unitSection M).left ≫ fcomp.left = (unitSection P).left :=
    extendHom_unitSection (M := M) (N := P) (φ ≫ ψ)
  have hcomp' : (unitSection M).left ≫ (fφ ≫ fψ).left = (unitSection P).left := by
    rw [← hfcomp]
    exact hcomp
  rw [pullback_eq_pullbackMap (M := M) (N := P) (φ ≫ ψ) hcomp]
  rw [pullbackMap_congr (f := fcomp) (g := fφ ≫ fψ) hfcomp hcomp hcomp']
  rw [show pullback (M := N) (N := P) ψ ≫ pullback (M := M) (N := N) φ =
      pullbackMap N P fψ (extendHom_unitSection (M := N) (N := P) ψ) ≫
        pullbackMap M N fφ (extendHom_unitSection (M := M) (N := N) φ) from by
    rw [pullback_eq_pullbackMap (M := N) (N := P) ψ
        (extendHom_unitSection (M := N) (N := P) ψ),
      pullback_eq_pullbackMap (M := M) (N := N) φ
        (extendHom_unitSection (M := M) (N := N) φ)]]
  apply Scheme.Hom.pullback_relativeDifferentials_hom_ext P.model.hom
    (g' := (unitSection P).left) (M := DifferentialLattice M)
  intro U a
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackMap_apply_pullbackSections M P (fφ ≫ fψ) hcomp' U a]
  rw [pullbackMap_apply_pullbackSections N P fψ
    (extendHom_unitSection (M := N) (N := P) ψ) U a]
  rw [pullbackMap_apply_pullbackSectionsLE M N fφ
    (extendHom_unitSection (M := M) (N := N) φ) (fψ.left ⁻¹ᵁ U)
    ((unitSection P).left ⁻¹ᵁ U)
    (by rw [← Scheme.Hom.comp_preimage, show (unitSection N).left ≫ fψ.left =
      (unitSection P).left from extendHom_unitSection (M := N) (N := P) ψ])
    (fψ.left.app U a)]
  simp only [Over.comp_left, Scheme.Hom.comp_preimage, Scheme.Hom.comp_app]
  congr 1

/-- The invariant differentials of a Néron model of an abelian variety have rank its dimension at
every point of a connected base. -/
theorem rank {K : Type u} [Field K] {S : Scheme.{u}} {j : Spec (.of K) ⟶ S}
    [PreconnectedSpace S] (A : AbelianVariety K) (M : NeronModel j A.toOver)
    {g : ℕ} (hg : A.dim = g) (s : S) :
    (bundle M).rank s = g := by
  have hdim : Module.finrank K A.TangentSpace = g := by
    have h : (Module.finrank K A.TangentSpace : WithBot ℕ∞) = A.dim :=
      A.finrank_tangentSpace_eq_dim
    have h2 : (Module.finrank K A.TangentSpace : WithBot ℕ∞) = (g : WithBot ℕ∞) := by
      rw [h, hg]
    exact_mod_cast h2
  obtain ⟨x⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hpb : ((FiniteLocallyFreeSheaf.pullback j).obj (bundle M)).rank x =
      (TauCeti.GroupScheme.invariantDifferentialsBundle A.toOver).rank x := by
    let e : (Scheme.Modules.pullback j).obj (DifferentialLattice M) ≅
        TauCeti.GroupScheme.invariantDifferentials A.toOver := genericIso M
    let eB : ((FiniteLocallyFreeSheaf.pullback j).obj (bundle M)).obj ≅
        (TauCeti.GroupScheme.invariantDifferentialsBundle A.toOver).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j (bundle M)) ≪≫
        eqToIso (congrArg (Scheme.Modules.pullback j).obj (bundle_obj M)) ≪≫
        e ≪≫
        eqToIso (TauCeti.GroupScheme.invariantDifferentialsBundle_obj A.toOver).symm
    rw [FiniteLocallyFreeSheaf.rank_eq_of_iso eB]
  have hrankA : (TauCeti.GroupScheme.invariantDifferentialsBundle A.toOver).rank x =
      Module.finrank K A.TangentSpace := by
    simpa using TauCeti.GroupScheme.rank_invariantDifferentialsBundle_apply
      (G := A.toOver) (n := Module.finrank K A.TangentSpace) x
  have h0 : (bundle M).rank (j x) = g := by
    rw [← FiniteLocallyFreeSheaf.rank_pullback_apply j (bundle M) x, hpb, hrankA, hdim]
  exact ((bundle M).rank.apply_eq_of_preconnectedSpace s (j x)).trans h0

/-- On an affine base `S = Spec R`, the invariant-differential lattice is a finite projective
`R`-module. It is naturally a lattice in the generic fibre; freeness is not asserted. -/
theorem finite_projective {R : Type u} [CommRing R] {T : Scheme.{u}}
    {j : T ⟶ Spec (.of R)} {A : Over T} [MonObj A] (M : NeronModel j A) :
    Module.Finite R
        ((AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj (bundle M).obj) ∧
      Module.Projective R
        ((AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj (bundle M).obj) :=
  FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ (bundle M)

/-- The identification of the section of the invariant-differential bundle over an affine chart
with the affine global-sections module of pulled-back relative differentials. -/
private noncomputable def affineColieSectionsIso {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {T : Scheme.{u}} {j : T ⟶ Spec (.of R)} {A : Over T} [MonObj A]
    (M : NeronModel j A) (chart : Spec (.of B) ⟶ M.model.left) [IsOpenImmersion chart]
    (hchart : chart ≫ M.model.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = (unitSection M).left) :
    (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj (bundle M).obj ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).obj
          (tilde (ModuleCat.of B Ω[B⁄R]))) := by
  let ΩM := M.model.hom.relativeDifferentials
  let ΩB := (ModuleCat.of B Ω[B⁄R])
  let εR : CommRingCat.of B ⟶ CommRingCat.of R := CommRingCat.ofHom (ε : B →+* R)
  let u : Spec (.of R) ⟶ Spec (.of B) := Spec.map εR
  let stB : Spec (.of B) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R B))
  let idR : Spec (.of R) ⟶ Spec (.of R) := 𝟙 (Spec (.of R))
  let sq : CommSq chart stB M.model.hom idR :=
    CommSq.mk (by rw [hchart, Category.comp_id])
  have hzero : IsZero idR.relativeDifferentials :=
    Scheme.Hom.isZero_relativeDifferentials_of_isOpenImmersion idR
  let chartIso : (Scheme.Modules.pullback chart).obj ΩM ≅ stB.relativeDifferentials :=
    @asIso _ _ _ _ sq.relativeDifferentialsPullbackHom
      (CommSq.isIso_relativeDifferentialsPullbackHom_of_isOpenImmersion sq hzero)
  let specIso : stB.relativeDifferentials ≅ tilde ΩB :=
    AlgebraicGeometry.Scheme.relativeDifferentialsOverSpecIso (Spec (.of B)) R ≪≫
      AlgebraicGeometry.relativeDifferentialsSpecIso R (CommRingCat.of B)
  let p1 : DifferentialLattice M ≅
      (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback chart).obj ΩM) :=
    ((Scheme.Modules.pullbackComp u chart).app ΩM ≪≫
      (Scheme.Modules.pullbackCongr hu).app ΩM).symm
  let p2 : (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback chart).obj ΩM) ≅
      (Scheme.Modules.pullback u).obj (tilde ΩB) :=
    (Scheme.Modules.pullback u).mapIso (chartIso ≪≫ specIso)
  let bIso : (bundle M).obj ≅ DifferentialLattice M := eqToIso (bundle_obj M)
  exact (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).mapIso
    (bIso ≪≫ p1 ≪≫ p2)

/-- **The conormal module at the identity is the invariant-differential lattice.** On an affine
base `S = Spec R`, let `chart : Spec B ⟶ M` be an affine open chart of a Néron model `M` through the
identity section, with augmentation `ε : B →ₐ[R] R` given by the identity section. Then the
conormal module `ker ε / (ker ε)²` is the module of global sections of `ω_M`. The chart is an
arbitrary affine open, not necessarily a group scheme. -/
noncomputable def affineColie {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {T : Scheme.{u}} {j : T ⟶ Spec (.of R)} {A : Over T} [MonObj A]
    (M : NeronModel j A) (chart : Spec (.of B) ⟶ M.model.left) [IsOpenImmersion chart]
    (hchart : chart ≫ M.model.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = (unitSection M).left) :
    (RingHom.ker (ε : B →+* R)).Cotangent ≃ₗ[R]
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        (bundle M).obj := by
  let ΩB := (ModuleCat.of B Ω[B⁄R])
  let εR : CommRingCat.of B ⟶ CommRingCat.of R := CommRingCat.ofHom (ε : B →+* R)
  let Ψ := affineColieSectionsIso M chart hchart ε hu
  letI : Algebra B R := (ε : B →+* R).toAlgebra
  haveI : IsScalarTower R B R :=
    IsScalarTower.of_algebraMap_eq' (by ext r; exact (ε.commutes r).symm)
  let tildeIso : ΩB ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of B)).obj (tilde ΩB) :=
    (AlgebraicGeometry.tilde.toTildeΓNatIso (R := CommRingCat.of B)).app ΩB
  let Ωiso : ModuleCat.of R (R ⊗[B] Ω[B⁄R]) ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).obj
          (tilde ΩB)) :=
    (ModuleCat.extendScalarsAlgebraMapIso (R := B) (S := R) ΩB).symm ≪≫
      (ModuleCat.extendScalars (ε : B →+* R)).mapIso tildeIso ≪≫
      CommRingCat.Hom.moduleSpecΓPullbackIso εR (tilde ΩB)
  exact ε.kerCotangentEquivTensorKaehler ≪≫ₗ
    (Ωiso ≪≫ Ψ.symm).toLinearEquiv

end NeronDifferentials

end TauCeti.AlgebraicGeometry.Neron
