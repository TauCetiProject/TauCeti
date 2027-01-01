/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Neron.Localization

/-!
# The invariant-differential lattice of a Néron model

For a Néron model `M` of an abelian variety over a base `S`, the sheaf of invariant differentials
is `ω_M = e^* Ω¹_{M/S}`, where `e : S → M` is the identity section; it is the module of invariant
differentials of the group scheme `M`. This file defines the determinant of `ω_M`, the integral
Hodge line, and computes the rank of `ω_M` over a connected base. It compares invariant
differentials with the generic fibre, with smooth base changes and localizations. The conormal
comparison of an affine chart through the identity section is the general group-scheme API
`TauCeti.GroupScheme.affineColie` in `GroupScheme/InvariantDifferentials/Affine.lean`. It also
proves functoriality of pullback along extended homomorphisms of Néron models.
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
    M.genericι M.isPullback_genericι M.one_left_comp_genericι

/-- `genericIso` is the base-change comparison of invariant differentials along the cartesian
square of the marking. -/
theorem genericIso_def (M : NeronModel j A) :
    genericIso M =
      TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso j M.model A
        M.genericι M.isPullback_genericι M.one_left_comp_genericι :=
  (rfl)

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
    (IsPullback.of_hasPullback M.model.hom g) (M.baseChange_one_left_fst sq)

/-- `baseChangeIso` is the base-change comparison of invariant differentials along the square of
the base change. -/
theorem baseChangeIso_def {T' S' : Scheme.{u}} {j' : T' ⟶ S'} {g' : T' ⟶ T}
    {g : S' ⟶ S} (sq : IsPullback j' g' g j) [Smooth g] (M : NeronModel j A) :
    baseChangeIso sq M =
      TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso g M.model
        (NeronModel.baseChange sq M).model (pullback.fst M.model.hom g)
        (IsPullback.of_hasPullback M.model.hom g) (M.baseChange_one_left_fst sq) :=
  (rfl)

/-- Localization of the invariant differentials at a point of an integral quasi-separated base,
targeting the localized Néron model. -/
noncomputable def localize {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (Scheme.Modules.pullback (S.fromSpecStalk s)).obj
        (TauCeti.GroupScheme.invariantDifferentials M.model) ≅
      TauCeti.GroupScheme.invariantDifferentials (M.localize s).model :=
  TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso (S.fromSpecStalk s) M.model
    (M.localize s).model (pullback.fst M.model.hom (S.fromSpecStalk s))
    (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
    (M.localize_one_left_fst s)

/-- `localize` is the base-change comparison of invariant differentials along the localization
morphism, with the unit of the localized model. -/
theorem localize_def {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    localize M s =
      TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso (S.fromSpecStalk s) M.model
        (M.localize s).model (pullback.fst M.model.hom (S.fromSpecStalk s))
        (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
        (M.localize_one_left_fst s) :=
  (rfl)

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
    (M.localize_one_left_fst s)

/-- `detLocalize` is the pullback comparison of determinants followed by the determinant of the
base-change comparison of invariant-differential bundles. -/
theorem detLocalize_def {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    detLocalize M s =
      FiniteLocallyFreeSheaf.pullbackDetIsoOfIso (S.fromSpecStalk s)
        (TauCeti.GroupScheme.invariantDifferentialsBundleBaseChangeIso
          (S.fromSpecStalk s) M.model (M.localize s).model
          (pullback.fst M.model.hom (S.fromSpecStalk s))
          (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
          (M.localize_one_left_fst s)) := by
  exact TauCeti.GroupScheme.invariantDifferentialsDetBaseChangeIso_def
    (g := S.fromSpecStalk s) (G := M.model) (G' := (M.localize s).model)
    (p := pullback.fst M.model.hom (S.fromSpecStalk s))
    (H := IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
    (hunit := M.localize_one_left_fst s)

/-- The map induced on invariant differentials by an extended homomorphism of Néron models. -/
noncomputable def pullback {B : Over T} [GrpObj B]
    (M : NeronModel j A) (N : NeronModel j B) (φ : A ⟶ B) [IsMonHom φ] :
    TauCeti.GroupScheme.invariantDifferentials N.model ⟶
      TauCeti.GroupScheme.invariantDifferentials M.model :=
  let f : M.model ⟶ N.model := NeronModel.extendHom M N φ
  TauCeti.GroupScheme.invariantDifferentialsMap M.model N.model f (Over.one_hom_left f)

/-- The pullback along an extended homomorphism agrees with the general pullback map applied to
the extension of `φ`. -/
theorem pullback_eq_invariantDifferentialsMap {B : Over T} [GrpObj B]
    (M : NeronModel j A) (N : NeronModel j B) (φ : A ⟶ B) [IsMonHom φ] :
    pullback M N φ =
      TauCeti.GroupScheme.invariantDifferentialsMap M.model N.model
        (NeronModel.extendHom M N φ)
        (Over.one_hom_left (NeronModel.extendHom M N φ)) := by
  unfold pullback
  dsimp only

/-- The generic fibre of the pullback along an extended homomorphism agrees with the pullback of
the generic homomorphism. -/
@[reassoc]
theorem genericIso_pullback {B : Over T} [GrpObj B] {M : NeronModel j A}
    {N : NeronModel j B} (φ : A ⟶ B) [IsMonHom φ] :
    (Scheme.Modules.pullback j).map (pullback M N φ) ≫ (genericIso M).hom =
      (genericIso N).hom ≫
        TauCeti.GroupScheme.invariantDifferentialsMap A B φ (Over.one_hom_left φ) := by
  rw [pullback_eq_invariantDifferentialsMap M N φ, genericIso_def M, genericIso_def N]
  exact TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_invariantDifferentialsMap
    (S := S) (S' := T) (g := j) M.model N.model (NeronModel.extendHom M N φ)
    (Over.one_hom_left _) A B M.genericι M.isPullback_genericι M.one_left_comp_genericι
    N.genericι N.isPullback_genericι N.one_left_comp_genericι φ
    (NeronModel.genericι_comp_extendHom_left (M := M) N φ)

/-- The pullback along an extended homomorphism is compatible with smooth base change of Néron
models. -/
@[reassoc]
theorem baseChangeIso_pullback {T' S' : Scheme.{u}} {j' : T' ⟶ S'} {g' : T' ⟶ T}
    {g : S' ⟶ S} (sq : IsPullback j' g' g j) [Smooth g]
    {B : Over T} [GrpObj B] {M : NeronModel j A} {N : NeronModel j B}
    (φ : A ⟶ B) [IsMonHom φ] :
    (Scheme.Modules.pullback g).map (pullback M N φ) ≫ (baseChangeIso sq M).hom =
      (baseChangeIso sq N).hom ≫
        pullback (NeronModel.baseChange sq M) (NeronModel.baseChange sq N)
          ((Over.pullback g').map φ) := by
  have hf : pullback.fst M.model.hom g ≫ (NeronModel.extendHom M N φ).left =
      ((NeronModel.baseChange sq M).extendHom (NeronModel.baseChange sq N)
        ((Over.pullback g').map φ)).left ≫ pullback.fst N.model.hom g := by
    rw [← NeronModel.pullback_map_extendHom sq M N φ]
    exact (Over.isPullback_pullback_map_left g (NeronModel.extendHom M N φ)).w.symm
  rw [pullback_eq_invariantDifferentialsMap M N φ,
    pullback_eq_invariantDifferentialsMap (NeronModel.baseChange sq M)
      (NeronModel.baseChange sq N)
      ((Over.pullback g').map φ),
    baseChangeIso_def, baseChangeIso_def]
  exact TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_invariantDifferentialsMap
    (S := S) (S' := S') (g := g) M.model N.model (NeronModel.extendHom M N φ)
    (Over.one_hom_left _) (NeronModel.baseChange sq M).model
    (NeronModel.baseChange sq N).model
    (pullback.fst M.model.hom g) (IsPullback.of_hasPullback M.model.hom g)
    (M.baseChange_one_left_fst sq) (pullback.fst N.model.hom g)
    (IsPullback.of_hasPullback N.model.hom g) (N.baseChange_one_left_fst sq)
    ((NeronModel.baseChange sq M).extendHom (NeronModel.baseChange sq N)
      ((Over.pullback g').map φ)) hf

/-- The pullback along an extended homomorphism is compatible with localization of Néron
models. -/
@[reassoc]
theorem localize_pullback {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A B : Over (Spec S.functionField)} [GrpObj A] [GrpObj B]
    {M : NeronModel (S.fromSpecStalk (genericPoint S)) A}
    {N : NeronModel (S.fromSpecStalk (genericPoint S)) B}
    (φ : A ⟶ B) [IsMonHom φ] (s : S) :
    (Scheme.Modules.pullback (S.fromSpecStalk s)).map (pullback M N φ) ≫
        (localize M s).hom =
      (localize N s).hom ≫ pullback (M.localize s) (N.localize s) φ := by
  have hf : pullback.fst M.model.hom (S.fromSpecStalk s) ≫
      (NeronModel.extendHom M N φ).left =
      ((M.localize s).extendHom (N.localize s) φ).left ≫
        pullback.fst N.model.hom (S.fromSpecStalk s) := by
    rw [← NeronModel.pullback_map_extendHom_localize M N φ s]
    exact (Over.isPullback_pullback_map_left (S.fromSpecStalk s)
      (NeronModel.extendHom M N φ)).w.symm
  rw [pullback_eq_invariantDifferentialsMap M N φ,
    pullback_eq_invariantDifferentialsMap (M.localize s) (N.localize s) φ,
    localize_def, localize_def]
  exact TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_invariantDifferentialsMap
    (S := S) (g := S.fromSpecStalk s) M.model N.model (NeronModel.extendHom M N φ)
    (Over.one_hom_left _) (M.localize s).model (N.localize s).model
    (pullback.fst M.model.hom (S.fromSpecStalk s))
    (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
    (M.localize_one_left_fst s) (pullback.fst N.model.hom (S.fromSpecStalk s))
    (IsPullback.of_hasPullback N.model.hom (S.fromSpecStalk s))
    (N.localize_one_left_fst s) ((M.localize s).extendHom (N.localize s) φ) hf

/-- Pullback of invariant differentials along the extension of the identity of `A` is the
identity. -/
@[simp]
theorem map_id (M : NeronModel j A) :
    pullback M M (𝟙 A) =
      𝟙 (TauCeti.GroupScheme.invariantDifferentials M.model) := by
  let f : M.model ⟶ M.model := M.extendHom M (𝟙 A)
  have hf : f = 𝟙 M.model := NeronModel.extendHom_id M
  rw [pullback_eq_invariantDifferentialsMap M M (𝟙 A)]
  rw [TauCeti.GroupScheme.invariantDifferentialsMap_congr M.model M.model (f := f)
    (g := 𝟙 M.model) hf (Over.one_hom_left f) (Over.one_hom_left (𝟙 M.model))]
  exact TauCeti.GroupScheme.invariantDifferentialsMap_id M.model

/-- Pullback of invariant differentials is contravariantly functorial in the homomorphism of
generic group objects. -/
theorem map_comp {B C : Over T} [GrpObj B] [GrpObj C]
    {M : NeronModel j A} {N : NeronModel j B} {P : NeronModel j C}
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ] :
    pullback M P (φ ≫ ψ) =
      pullback N P ψ ≫ pullback M N φ := by
  have : IsMonHom (φ ≫ ψ) := inferInstance
  let fφ := NeronModel.extendHom M N φ
  let fψ := NeronModel.extendHom N P ψ
  let fcomp := NeronModel.extendHom M P (φ ≫ ψ)
  have hfcomp : fcomp = fφ ≫ fψ := (NeronModel.extendHom_comp M N P φ ψ).symm
  rw [pullback_eq_invariantDifferentialsMap M P (φ ≫ ψ)]
  rw [TauCeti.GroupScheme.invariantDifferentialsMap_congr M.model P.model (f := fcomp)
    (g := fφ ≫ fψ) hfcomp (Over.one_hom_left fcomp) (Over.one_hom_left (fφ ≫ fψ))]
  rw [show pullback N P ψ ≫ pullback M N φ =
      TauCeti.GroupScheme.invariantDifferentialsMap N.model P.model fψ
          (Over.one_hom_left fψ) ≫
        TauCeti.GroupScheme.invariantDifferentialsMap M.model N.model fφ
          (Over.one_hom_left fφ) from by
    rw [pullback_eq_invariantDifferentialsMap N P ψ,
      pullback_eq_invariantDifferentialsMap M N φ]]
  exact TauCeti.GroupScheme.invariantDifferentialsMap_comp fφ fψ
    (Over.one_hom_left fφ) (Over.one_hom_left fψ)

/-- Let `T` be nonempty and `S` connected. The invariant differentials of a Néron model over `S` of
a smooth group object over `T` of relative dimension `g` have rank `g` at every point of `S`. -/
theorem rank_of_smoothOfRelativeDimension {T S : Scheme.{u}} {j : T ⟶ S} {A : Over T}
    [GrpObj A] [Nonempty T] [PreconnectedSpace S] {g : ℕ}
    [SmoothOfRelativeDimension g A.hom] (M : NeronModel j A) (s : S) :
    (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank s = g := by
  have : Smooth A.hom := SmoothOfRelativeDimension.smooth g A.hom
  obtain ⟨x⟩ : Nonempty T := inferInstance
  have hrankA : (TauCeti.GroupScheme.invariantDifferentialsBundle A).rank x = g :=
    TauCeti.GroupScheme.rank_invariantDifferentialsBundle_apply (G := A) (n := g) x
  have h0 : (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank (j x) = g := by
    rw [← TauCeti.GroupScheme.rank_invariantDifferentialsBundle_baseChange j M.model A
      M.genericι M.isPullback_genericι M.one_left_comp_genericι x]
    exact hrankA
  exact ((TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank
    |>.apply_eq_of_preconnectedSpace s (j x)).trans h0

/-- The invariant differentials of a Néron model of an abelian variety have rank its dimension at
every point of a connected base. -/
theorem rank {K : Type u} [Field K] {S : Scheme.{u}} {j : Spec (.of K) ⟶ S}
    [PreconnectedSpace S] (A : AbelianVariety K) (M : NeronModel j A.toOver)
    {g : ℕ} (hg : A.dim = g) (s : S) :
    (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank s = g := by
  have : SmoothOfRelativeDimension g A.toOver.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom hg
  exact rank_of_smoothOfRelativeDimension (j := j) (A := A.toOver) M s

end NeronDifferentials

end TauCeti.AlgebraicGeometry.Neron
