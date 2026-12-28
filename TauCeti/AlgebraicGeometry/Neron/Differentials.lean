/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Affine
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Pullback
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Neron.GroupLaw
public import TauCeti.AlgebraicGeometry.Neron.Localization

/-!
# The invariant-differential lattice of a Néron model

For a Néron model `M` of an abelian variety over a base `S`, the sheaf of invariant differentials
is `ω_M = e^* Ω¹_{M/S}`, where `e : S → M` is the identity section; it is the module of invariant
differentials of the group scheme `M`. This file defines the determinant of `ω_M`, the integral
Hodge line, computes the rank of `ω_M` over a connected base and identifies its sections using an
affine chart. It compares invariant differentials with the generic fibre, with base changes and
localizations, and with the conormal module of an affine chart through the identity section. It
also proves functoriality of pullback along extended homomorphisms of Néron models.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj

namespace TauCeti.AlgebraicGeometry.Neron

variable {T S : Scheme.{u}} {j : T ⟶ S} {A : Over T} [GrpObj A]

namespace NeronDifferentials

/-- The determinant of the invariant differentials of a Néron model: the integral Hodge line. -/
noncomputable abbrev det (M : NeronModel j A) : InvertibleSheaf S :=
  FiniteLocallyFreeSheaf.det (TauCeti.GroupScheme.invariantDifferentialsBundle M.model)

/-- The pullback along `j : T ⟶ S` identifies the invariant differentials of a Néron model with
those of its generic fibre. -/
noncomputable def genericIso (M : NeronModel j A) :
    (Scheme.Modules.pullback j).obj
        (TauCeti.GroupScheme.invariantDifferentials M.model) ≅
      TauCeti.GroupScheme.invariantDifferentials A :=
  TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso j M.model A
    M.genericι M.isPullback_genericι (one_left_comp_genericι M)

/-- On underlying modules, `genericIso` is the base-change comparison of invariant differentials
along the cartesian square of the marking. -/
theorem genericIso_hom (M : NeronModel j A) :
    (genericIso M).hom =
      (Scheme.Modules.pullback j).map
          (TauCeti.GroupScheme.invariantDifferentialsIso M.model).inv ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨(one_left_comp_genericι M).symm⟩).hom.app
          M.model.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback η[A].left).map
          M.isPullback_genericι.relativeDifferentialsBaseChangeIso.hom ≫
        (TauCeti.GroupScheme.invariantDifferentialsIso A).hom := by
  rw [genericIso, TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_hom]

/-- The unit section of the base change of a Néron model projects to the base change of its unit
section. -/
theorem baseChange_one_left_fst {T S T' S' : Scheme.{u}} {j : T ⟶ S}
    {j' : T' ⟶ S'} {g' : T' ⟶ T} {g : S' ⟶ S} {A : Over T} [GrpObj A]
    (sq : IsPullback j' g' g j) [Smooth g] (M : NeronModel j A) :
    η[(NeronModel.baseChange sq M).model].left ≫ pullback.fst M.model.hom g =
      g ≫ η[M.model].left := by
  rw [show η[(NeronModel.baseChange sq M).model] =
    η[(Over.pullback g).obj M.model] from one_baseChange_model sq M]
  exact Over.baseChange_section_left_fst g (η[M.model])

/-- Base change of the invariant differentials of a Néron model along a smooth morphism of
bases. -/
noncomputable def baseChangeIso {T' S' : Scheme.{u}} {j' : T' ⟶ S'} {g' : T' ⟶ T}
    {g : S' ⟶ S} (sq : IsPullback j' g' g j) [Smooth g] (M : NeronModel j A) :
    (Scheme.Modules.pullback g).obj
        (TauCeti.GroupScheme.invariantDifferentials M.model) ≅
      TauCeti.GroupScheme.invariantDifferentials
        (NeronModel.baseChange sq M).model :=
  TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso g M.model
    (NeronModel.baseChange sq M).model (pullback.fst M.model.hom g)
    (IsPullback.of_hasPullback M.model.hom g) (baseChange_one_left_fst sq M)

/-- On underlying modules, `baseChangeIso` is the base-change comparison of invariant
differentials along the square of the base change. -/
theorem baseChangeIso_hom {T' S' : Scheme.{u}} {j' : T' ⟶ S'} {g' : T' ⟶ T}
    {g : S' ⟶ S} (sq : IsPullback j' g' g j) [Smooth g] (M : NeronModel j A) :
    (baseChangeIso sq M).hom =
      (Scheme.Modules.pullback g).map
          (TauCeti.GroupScheme.invariantDifferentialsIso M.model).inv ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq
          ⟨(baseChange_one_left_fst sq M).symm⟩).hom.app
            M.model.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback
          η[(NeronModel.baseChange sq M).model].left).map
          (IsPullback.of_hasPullback (f := M.model.hom)
            (g := g)).relativeDifferentialsBaseChangeIso.hom ≫
        (TauCeti.GroupScheme.invariantDifferentialsIso
          (NeronModel.baseChange sq M).model).hom := by
  exact TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_hom
    (g := g) (G := M.model) (G' := (NeronModel.baseChange sq M).model)
    (p := pullback.fst M.model.hom g)
    (H := IsPullback.of_hasPullback M.model.hom g)
    (hunit := baseChange_one_left_fst sq M)

/-- Localization of the invariant differentials of a Néron model at a point of the base. -/
noncomputable def localize {T S : Scheme.{u}} {j : T ⟶ S} {A : Over T} [GrpObj A]
    (M : NeronModel j A) (s : S) :
    (Scheme.Modules.pullback (S.fromSpecStalk s)).obj
        (TauCeti.GroupScheme.invariantDifferentials M.model) ≅
      TauCeti.GroupScheme.invariantDifferentials
        ((Over.pullback (S.fromSpecStalk s)).obj M.model) :=
  TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso (S.fromSpecStalk s) M.model
    ((Over.pullback (S.fromSpecStalk s)).obj M.model)
    (pullback.fst M.model.hom (S.fromSpecStalk s))
    (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
    (Over.baseChange_section_left_fst (S.fromSpecStalk s) (η[M.model]))

/-- On underlying modules, `localize` is the base-change comparison of invariant differentials
along the localization morphism. -/
theorem localize_hom {T S : Scheme.{u}} {j : T ⟶ S} {A : Over T} [GrpObj A]
    (M : NeronModel j A) (s : S) :
    (localize M s).hom =
      (Scheme.Modules.pullback (S.fromSpecStalk s)).map
          (TauCeti.GroupScheme.invariantDifferentialsIso M.model).inv ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq
          ⟨(Over.baseChange_section_left_fst (S.fromSpecStalk s) (η[M.model])).symm⟩).hom.app
            M.model.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback
          η[(Over.pullback (S.fromSpecStalk s)).obj M.model].left).map
          (IsPullback.of_hasPullback (f := M.model.hom)
            (g := S.fromSpecStalk s)).relativeDifferentialsBaseChangeIso.hom ≫
        (TauCeti.GroupScheme.invariantDifferentialsIso
          ((Over.pullback (S.fromSpecStalk s)).obj M.model)).hom := by
  rw [localize, TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_hom]

/-- The unit section of the localization of a Néron model projects to the base change of its unit
section. -/
theorem localize_one_left_fst {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    η[(M.localize s).model].left ≫ pullback.fst M.model.hom (S.fromSpecStalk s) =
      S.fromSpecStalk s ≫ η[M.model].left := by
  rw [show η[(M.localize s).model] =
    η[(Over.pullback (S.fromSpecStalk s)).obj M.model] from one_localize_model M s]
  exact Over.baseChange_section_left_fst (S.fromSpecStalk s) (η[M.model])

/-- Localization of the invariant differentials at a point of an integral quasi-separated base,
targeting the localized Néron model. -/
noncomputable def localizeModel {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (Scheme.Modules.pullback (S.fromSpecStalk s)).obj
        (TauCeti.GroupScheme.invariantDifferentials M.model) ≅
      TauCeti.GroupScheme.invariantDifferentials (M.localize s).model :=
  TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso (S.fromSpecStalk s) M.model
    (M.localize s).model (pullback.fst M.model.hom (S.fromSpecStalk s))
    (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
    (localize_one_left_fst M s)

/-- On underlying modules, `localizeModel` is the base-change comparison of invariant
differentials along the localization morphism, with the unit of the localized model. -/
theorem localizeModel_hom {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (localizeModel M s).hom =
      (Scheme.Modules.pullback (S.fromSpecStalk s)).map
          (TauCeti.GroupScheme.invariantDifferentialsIso M.model).inv ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq
          ⟨(localize_one_left_fst M s).symm⟩).hom.app
            M.model.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback η[(M.localize s).model].left).map
          (IsPullback.of_hasPullback (f := M.model.hom)
            (g := S.fromSpecStalk s)).relativeDifferentialsBaseChangeIso.hom ≫
        (TauCeti.GroupScheme.invariantDifferentialsIso
          (M.localize s).model).hom := by
  exact TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_hom
    (g := S.fromSpecStalk s) (G := M.model) (G' := (M.localize s).model)
    (p := pullback.fst M.model.hom (S.fromSpecStalk s))
    (H := IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
    (hunit := localize_one_left_fst M s)

/-- The determinant (integral Hodge line) commutes with localization of a Néron model. -/
noncomputable def detLocalize {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (InvertibleSheaf.pullback (S.fromSpecStalk s)).obj (det M) ≅
      FiniteLocallyFreeSheaf.det
        (TauCeti.GroupScheme.invariantDifferentialsBundle (M.localize s).model) :=
  TauCeti.GroupScheme.invariantDifferentialsDetBaseChangeIso (S.fromSpecStalk s) M.model
    (M.localize s).model (pullback.fst M.model.hom (S.fromSpecStalk s))
    (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
    (localize_one_left_fst M s)

/-- `detLocalize` is the pullback comparison of determinants followed by the determinant of the
base-change comparison of invariant-differential bundles. -/
theorem detLocalize_eq {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    detLocalize M s =
      FiniteLocallyFreeSheaf.pullbackDetIsoOfIso (S.fromSpecStalk s)
        (TauCeti.GroupScheme.invariantDifferentialsBundleBaseChangeIso
          (S.fromSpecStalk s) M.model (M.localize s).model
          (pullback.fst M.model.hom (S.fromSpecStalk s))
          (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
          (localize_one_left_fst M s)) := by
  exact TauCeti.GroupScheme.invariantDifferentialsDetBaseChangeIso_def
    (g := S.fromSpecStalk s) (G := M.model) (G' := (M.localize s).model)
    (p := pullback.fst M.model.hom (S.fromSpecStalk s))
    (H := IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
    (hunit := localize_one_left_fst M s)

/-- On invertible sheaves, `detLocalize` is the pullback comparison of determinants followed by
the determinant of the base-change comparison of invariant-differential bundles. -/
theorem detLocalize_hom {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (detLocalize M s).hom =
      (FiniteLocallyFreeSheaf.pullbackDetIso (S.fromSpecStalk s)
          (TauCeti.GroupScheme.invariantDifferentialsBundle M.model)).hom ≫
        (FiniteLocallyFreeSheaf.detCongr
          (TauCeti.GroupScheme.invariantDifferentialsBundleBaseChangeIso
            (S.fromSpecStalk s) M.model (M.localize s).model
            (pullback.fst M.model.hom (S.fromSpecStalk s))
            (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
            (localize_one_left_fst M s))).hom := by
  rw [detLocalize_eq, FiniteLocallyFreeSheaf.pullbackDetIsoOfIso_def]
  rfl

/-- The map on invariant differentials induced by a morphism of models extending the identity on
the base, compatible with the identity sections. -/
noncomputable def pullbackMap {B : Over T} [GrpObj B] (M : NeronModel j A)
    (N : NeronModel j B) (f : M.model ⟶ N.model)
    (hleft : η[M.model].left ≫ f.left = η[N.model].left) :
    TauCeti.GroupScheme.invariantDifferentials N.model ⟶
      TauCeti.GroupScheme.invariantDifferentials M.model :=
  TauCeti.GroupScheme.pullbackMap M.model N.model f hleft

/-- The map induced on invariant differentials by an extended homomorphism of Néron models. -/
noncomputable def pullback {B : Over T} [GrpObj B] {M : NeronModel j A}
    {N : NeronModel j B} (φ : A ⟶ B) [IsMonHom φ] :
    TauCeti.GroupScheme.invariantDifferentials N.model ⟶
      TauCeti.GroupScheme.invariantDifferentials M.model :=
  let f : M.model ⟶ N.model := NeronModel.extendHom M N φ
  TauCeti.GroupScheme.pullbackMap M.model N.model f
    (congrArg Over.Hom.left (IsMonHom.one_hom f))

/-- The extension of an extended homomorphism agrees with the general pullback map on invariant
differentials. -/
theorem pullback_eq_pullbackMap {B : Over T} [GrpObj B] {M : NeronModel j A}
    {N : NeronModel j B} (φ : A ⟶ B) [IsMonHom φ]
    (hleft : η[M.model].left ≫ (NeronModel.extendHom M N φ).left =
      η[N.model].left) :
    pullback (M := M) (N := N) φ =
      TauCeti.GroupScheme.pullbackMap M.model N.model (NeronModel.extendHom M N φ) hleft := by
  unfold pullback
  dsimp only

/-- Pullback of invariant differentials along the identity of a model is the identity. -/
@[simp]
theorem map_id (M : NeronModel j A) :
    pullback (M := M) (N := M) (A := A) (B := A) (𝟙 A) =
      𝟙 (TauCeti.GroupScheme.invariantDifferentials M.model) := by
  let f : M.model ⟶ M.model := M.extendHom M (𝟙 A)
  have hf : η[M.model].left ≫ f.left = η[M.model].left := by
    rw [show f = 𝟙 M.model from NeronModel.extendHom_id M]
    simp only [Over.id_left, Category.comp_id]
  have hg : η[M.model].left ≫ Over.Hom.left (𝟙 M.model) = η[M.model].left := by
    rw [Over.id_left, Category.comp_id]
  rw [pullback_eq_pullbackMap (M := M) (N := M) (𝟙 A) hf]
  rw [TauCeti.GroupScheme.pullbackMap_congr M.model M.model (f := f)
    (g := 𝟙 M.model) (NeronModel.extendHom_id M) hf hg]
  exact TauCeti.GroupScheme.pullbackMap_id M.model hg

/-- Pullback of invariant differentials is contravariantly functorial in the morphism of models. -/
theorem map_comp {B C : Over T} [GrpObj B] [GrpObj C]
    {M : NeronModel j A} {N : NeronModel j B} {P : NeronModel j C}
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ] :
    pullback (M := M) (N := P) (φ ≫ ψ) =
      pullback (M := N) (N := P) ψ ≫ pullback (M := M) (N := N) φ := by
  have : IsMonHom (φ ≫ ψ) := inferInstance
  let fφ := NeronModel.extendHom M N φ
  let fψ := NeronModel.extendHom N P ψ
  let fcomp := NeronModel.extendHom M P (φ ≫ ψ)
  have hfcomp : fcomp = fφ ≫ fψ := (NeronModel.extendHom_comp M N P φ ψ).symm
  have hφ : η[M.model].left ≫ fφ.left = η[N.model].left :=
    congrArg Over.Hom.left (IsMonHom.one_hom fφ)
  have hψ : η[N.model].left ≫ fψ.left = η[P.model].left :=
    congrArg Over.Hom.left (IsMonHom.one_hom fψ)
  have hcomp : η[M.model].left ≫ fcomp.left = η[P.model].left :=
    congrArg Over.Hom.left (IsMonHom.one_hom fcomp)
  have hcomp' : η[M.model].left ≫ (fφ ≫ fψ).left = η[P.model].left := by
    rw [← hfcomp]
    exact hcomp
  rw [pullback_eq_pullbackMap (M := M) (N := P) (φ ≫ ψ) hcomp]
  rw [TauCeti.GroupScheme.pullbackMap_congr M.model P.model (f := fcomp)
    (g := fφ ≫ fψ) hfcomp hcomp hcomp']
  rw [show pullback (M := N) (N := P) ψ ≫ pullback (M := M) (N := N) φ =
      TauCeti.GroupScheme.pullbackMap N.model P.model fψ hψ ≫
        TauCeti.GroupScheme.pullbackMap M.model N.model fφ hφ from by
    rw [pullback_eq_pullbackMap (M := N) (N := P) ψ hψ,
      pullback_eq_pullbackMap (M := M) (N := N) φ hφ]]
  exact TauCeti.GroupScheme.pullbackMap_comp fφ fψ hφ hψ

/-- The invariant differentials of a Néron model of an abelian variety have rank its dimension at
every point of a connected base. -/
theorem rank {K : Type u} [Field K] {S : Scheme.{u}} {j : Spec (.of K) ⟶ S}
    [PreconnectedSpace S] (A : AbelianVariety K) (M : NeronModel j A.toOver)
    {g : ℕ} (hg : A.dim = g) (s : S) :
    (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank s = g := by
  have : SmoothOfRelativeDimension g A.toOver.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom hg
  obtain ⟨x⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hrankA : (TauCeti.GroupScheme.invariantDifferentialsBundle A.toOver).rank x = g :=
    TauCeti.GroupScheme.rank_invariantDifferentialsBundle_apply (G := A.toOver) (n := g) x
  have h0 : (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank (j x) = g := by
    rw [← TauCeti.GroupScheme.rank_invariantDifferentialsBundle_baseChange j M.model A.toOver
      M.genericι M.isPullback_genericι (one_left_comp_genericι M) x]
    exact hrankA
  exact ((TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank
    |>.apply_eq_of_preconnectedSpace s (j x)).trans h0

/-- **The conormal module at the identity is the invariant-differential lattice.** On an affine
base `S = Spec R`, let `chart : Spec B ⟶ M` be an affine open chart of a Néron model `M` through the
identity section, with augmentation `ε : B →ₐ[R] R` given by the identity section. Then the
conormal module `ker ε / (ker ε)²` is the module of global sections of `ω_M`. The chart is an
arbitrary affine open, not necessarily a group scheme. -/
noncomputable def affineColie {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {T : Scheme.{u}} {j : T ⟶ Spec (.of R)} {A : Over T} [GrpObj A]
    (M : NeronModel j A) (chart : Spec (.of B) ⟶ M.model.left) [IsOpenImmersion chart]
    (hchart : chart ≫ M.model.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[M.model].left) :
    (RingHom.ker (ε : B →+* R)).Cotangent ≃ₗ[R]
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).obj := by
  exact (TauCeti.GroupScheme.affineColie (G := M.model) chart hchart ε hu) ≪≫ₗ
    ((AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).mapIso
      (eqToIso (TauCeti.GroupScheme.invariantDifferentialsBundle_obj M.model).symm)).toLinearEquiv

end NeronDifferentials

end TauCeti.AlgebraicGeometry.Neron
