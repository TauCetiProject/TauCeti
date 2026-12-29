/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Affine
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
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
open scoped CategoryTheory.Obj MonObj TensorProduct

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

/-- `genericIso` is the base-change comparison of invariant differentials along the cartesian
square of the marking. -/
theorem genericIso_eq (M : NeronModel j A) :
    genericIso M =
      TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso j M.model A
        M.genericι M.isPullback_genericι (one_left_comp_genericι M) :=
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
    (IsPullback.of_hasPullback M.model.hom g) (baseChange_one_left_fst sq M)

/-- `baseChangeIso` is the base-change comparison of invariant differentials along the square of
the base change. -/
theorem baseChangeIso_eq {T' S' : Scheme.{u}} {j' : T' ⟶ S'} {g' : T' ⟶ T}
    {g : S' ⟶ S} (sq : IsPullback j' g' g j) [Smooth g] (M : NeronModel j A) :
    baseChangeIso sq M =
      TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso g M.model
        (NeronModel.baseChange sq M).model (pullback.fst M.model.hom g)
        (IsPullback.of_hasPullback M.model.hom g) (baseChange_one_left_fst sq M) :=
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
    (localize_one_left_fst M s)

/-- `localize` is the base-change comparison of invariant differentials along the localization
morphism, with the unit of the localized model. -/
theorem localize_eq {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    localize M s =
      TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso (S.fromSpecStalk s) M.model
        (M.localize s).model (pullback.fst M.model.hom (S.fromSpecStalk s))
        (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
        (localize_one_left_fst M s) :=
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

/-- The map induced on invariant differentials by an extended homomorphism of Néron models. -/
noncomputable def pullback {B : Over T} [GrpObj B]
    (M : NeronModel j A) (N : NeronModel j B) (φ : A ⟶ B) [IsMonHom φ] :
    TauCeti.GroupScheme.invariantDifferentials N.model ⟶
      TauCeti.GroupScheme.invariantDifferentials M.model :=
  let f : M.model ⟶ N.model := NeronModel.extendHom M N φ
  TauCeti.GroupScheme.pullbackMap M.model N.model f (Over.one_hom_left f)

/-- The pullback along an extended homomorphism agrees with the general pullback map applied to
the extension of `φ`. -/
theorem pullback_eq_pullbackMap {B : Over T} [GrpObj B]
    (M : NeronModel j A) (N : NeronModel j B) (φ : A ⟶ B) [IsMonHom φ] :
    pullback M N φ =
      TauCeti.GroupScheme.pullbackMap M.model N.model (NeronModel.extendHom M N φ)
        (Over.one_hom_left (NeronModel.extendHom M N φ)) := by
  unfold pullback
  dsimp only

/-- The generic fibre of the pullback along an extended homomorphism agrees with the pullback of
the generic homomorphism. -/
theorem genericIso_pullback {B : Over T} [GrpObj B] {M : NeronModel j A}
    {N : NeronModel j B} (φ : A ⟶ B) [IsMonHom φ] :
    (Scheme.Modules.pullback j).map (pullback M N φ) ≫ (genericIso M).hom =
      (genericIso N).hom ≫
        TauCeti.GroupScheme.pullbackMap A B φ (Over.one_hom_left φ) := by
  rw [pullback_eq_pullbackMap M N φ]
  exact TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_pullbackMap
    (S := S) (S' := T) (g := j) M.model N.model (NeronModel.extendHom M N φ)
    (Over.one_hom_left _) A B M.genericι M.isPullback_genericι (one_left_comp_genericι M)
    N.genericι N.isPullback_genericι (one_left_comp_genericι N) φ (Over.one_hom_left φ)
    (NeronModel.genericι_comp_extendHom_left (M := M) N φ)

/-- The pullback along an extended homomorphism is compatible with smooth base change of Néron
models. -/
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
  rw [pullback_eq_pullbackMap M N φ,
    pullback_eq_pullbackMap (NeronModel.baseChange sq M) (NeronModel.baseChange sq N)
      ((Over.pullback g').map φ),
    baseChangeIso_eq, baseChangeIso_eq]
  exact TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_pullbackMap
    (S := S) (S' := S') (g := g) M.model N.model (NeronModel.extendHom M N φ)
    (Over.one_hom_left _) (NeronModel.baseChange sq M).model
    (NeronModel.baseChange sq N).model
    (pullback.fst M.model.hom g) (IsPullback.of_hasPullback M.model.hom g)
    (baseChange_one_left_fst sq M) (pullback.fst N.model.hom g)
    (IsPullback.of_hasPullback N.model.hom g) (baseChange_one_left_fst sq N)
    ((NeronModel.baseChange sq M).extendHom (NeronModel.baseChange sq N)
      ((Over.pullback g').map φ)) (Over.one_hom_left _) hf

/-- The pullback along an extended homomorphism is compatible with localization of Néron
models. -/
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
  rw [pullback_eq_pullbackMap M N φ,
    pullback_eq_pullbackMap (M.localize s) (N.localize s) φ,
    localize_eq, localize_eq]
  exact TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_pullbackMap
    (S := S) (g := S.fromSpecStalk s) M.model N.model (NeronModel.extendHom M N φ)
    (Over.one_hom_left _) (M.localize s).model (N.localize s).model
    (pullback.fst M.model.hom (S.fromSpecStalk s))
    (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s))
    (localize_one_left_fst M s) (pullback.fst N.model.hom (S.fromSpecStalk s))
    (IsPullback.of_hasPullback N.model.hom (S.fromSpecStalk s))
    (localize_one_left_fst N s) ((M.localize s).extendHom (N.localize s) φ)
    (Over.one_hom_left _) hf

/-- Pullback of invariant differentials along the identity of a model is the identity. -/
@[simp]
theorem map_id (M : NeronModel j A) :
    pullback M M (𝟙 A) =
      𝟙 (TauCeti.GroupScheme.invariantDifferentials M.model) := by
  let f : M.model ⟶ M.model := M.extendHom M (𝟙 A)
  have hf : f = 𝟙 M.model := NeronModel.extendHom_id M
  rw [pullback_eq_pullbackMap M M (𝟙 A)]
  rw [TauCeti.GroupScheme.pullbackMap_congr M.model M.model (f := f)
    (g := 𝟙 M.model) hf (Over.one_hom_left f) (Over.one_hom_left (𝟙 M.model))]
  exact TauCeti.GroupScheme.pullbackMap_id M.model

/-- Pullback of invariant differentials is contravariantly functorial in the morphism of models. -/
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
  rw [pullback_eq_pullbackMap M P (φ ≫ ψ)]
  rw [TauCeti.GroupScheme.pullbackMap_congr M.model P.model (f := fcomp)
    (g := fφ ≫ fψ) hfcomp (Over.one_hom_left fcomp) (Over.one_hom_left (fφ ≫ fψ))]
  rw [show pullback N P ψ ≫ pullback M N φ =
      TauCeti.GroupScheme.pullbackMap N.model P.model fψ (Over.one_hom_left fψ) ≫
        TauCeti.GroupScheme.pullbackMap M.model N.model fφ (Over.one_hom_left fφ) from by
    rw [pullback_eq_pullbackMap N P ψ, pullback_eq_pullbackMap M N φ]]
  exact TauCeti.GroupScheme.pullbackMap_comp fφ fψ
    (Over.one_hom_left fφ) (Over.one_hom_left fψ)

/-- The invariant differentials of a Néron model of a smooth group object of relative dimension
`g` have rank `g` at every point of a connected base. -/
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
      M.genericι M.isPullback_genericι (one_left_comp_genericι M) x]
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

/-- **The conormal module at the identity is the module of invariant differentials.** On an
affine base `S = Spec R`, let `chart : Spec B ⟶ M` be a formally étale affine chart of a Néron
model `M` through the identity section, with augmentation `ε : B →ₐ[R] R` given by the identity
section. Then the conormal module `ker ε / (ker ε)²` is the module of global sections of `ω_M`.
The chart is an arbitrary affine chart, not necessarily a group scheme. -/
noncomputable def affineColie {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {T : Scheme.{u}} {j : T ⟶ Spec (.of R)} {A : Over T} [GrpObj A]
    (M : NeronModel j A) (chart : Spec (.of B) ⟶ M.model.left)
    [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ M.model.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[M.model].left) :
    (RingHom.ker (ε : B →+* R)).Cotangent ≃ₗ[R]
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        (TauCeti.GroupScheme.invariantDifferentials M.model) :=
  TauCeti.GroupScheme.affineColie (G := M.model) chart hchart ε hu

/-- `NeronDifferentials.affineColie` is the general conormal comparison. -/
theorem affineColie_eq {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {T : Scheme.{u}} {j : T ⟶ Spec (.of R)} {A : Over T} [GrpObj A]
    (M : NeronModel j A) (chart : Spec (.of B) ⟶ M.model.left)
    [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ M.model.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[M.model].left) :
    affineColie (M := M) chart hchart ε hu =
      TauCeti.GroupScheme.affineColie (G := M.model) chart hchart ε hu :=
  (rfl)

/-- The conormal class of an element of `ker ε` maps under `affineColie` to the chart comparison
of its Kähler differential. -/
@[simp]
theorem affineColie_toCotangent {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {T : Scheme.{u}} {j : T ⟶ Spec (.of R)} {A : Over T} [GrpObj A]
    (M : NeronModel j A) (chart : Spec (.of B) ⟶ M.model.left)
    [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ M.model.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[M.model].left)
    (x : RingHom.ker (ε : B →+* R)) :
    letI : Algebra B R := (ε : B →+* R).toAlgebra
    affineColie (M := M) chart hchart ε hu ((RingHom.ker (ε : B →+* R)).toCotangent x) =
      (TauCeti.GroupScheme.affineColieSectionsIso (G := M.model) chart hchart ε hu).inv
        (((CommRingCat.ofHom (ε : B →+* R)).moduleSpecΓPullbackTildeIso
            (ModuleCat.of B Ω[B⁄R])).hom
          (1 ⊗ₜ[B] KaehlerDifferential.D R B (x : B))) := by
  let _ : Algebra B R := (ε : B →+* R).toAlgebra
  exact TauCeti.GroupScheme.affineColie_toCotangent (G := M.model) chart hchart ε hu x

end NeronDifferentials

end TauCeti.AlgebraicGeometry.Neron
