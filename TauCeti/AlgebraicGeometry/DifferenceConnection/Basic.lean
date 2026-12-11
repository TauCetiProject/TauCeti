/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFibre

/-!
# Rational difference connections and the generic fibre equivalence

Let `X` be an integral scheme with an automorphism `σ : X ≅ X`, and let `σ_K : k(X) ⟶ k(X)` be
the induced endomorphism of the function field `k(X)`. A *rational difference connection* on
`(X, σ)` consists of a finite locally free sheaf `E` on `X` together with an isomorphism
`A : E_η ≅ (σ^* E)_η` on the generic fibre (`RationalDifferenceConnection`).

Its *regular horizontal morphisms* are morphisms `f : E ⟶ F` of finite locally free sheaves whose
generic-fibre map satisfies `(σ^* f)_η ∘ A_E = A_F ∘ f_η`. Allowing all `k(X)`-linear maps on the
generic fibre that satisfy this horizontal equation defines the category
`RationalDifferenceConnection.WithRationalHom` with rational horizontal morphisms, into which the
regular category embeds faithfully.

Passing to the generic fibre with semilinear operator `Φ = A⁻¹ ∘ σ_X` — realized as a linearization
`k(X) ⊗_{k(X), σ_K} E_η ≅ (σ^* E)_η ≅ E_η` — yields an equivalence
`RationalDifferenceConnection.genericFibreEquivalence` from `WithRationalHom` to the category of
finite-dimensional difference modules over `(k(X), σ_K)`. Every finite-dimensional difference module
is realized by a trivial vector bundle `𝒪_X^I` equipped with a rational basis
(`RationalDifferenceConnection.ofBasis`).

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]

-- Every automorphism of an integral scheme is an open immersion from a nonempty scheme,
-- hence dominant.
local instance {σ : X ≅ X} : IsDominant σ.hom :=
  isDominant_of_isOpenImmersion σ.hom

/-- A *rational difference connection* on an integral scheme `X` equipped with an automorphism
`σ : X ≅ X`: a finite locally free sheaf `bundle` together with an isomorphism `connectionIso` on
the generic fibre between `bundle` and `σ^* bundle`. -/
@[ext]
structure RationalDifferenceConnection (σ : X ≅ X) where
  /-- The underlying finite locally free sheaf. -/
  bundle : FiniteLocallyFreeSheaf X
  /-- The rational connection isomorphism `A : E_η ≅ (σ^* E)_η` on the generic fibre. -/
  connectionIso :
    (genericFibre X).obj bundle ≅
      (genericFibre X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj bundle)

namespace RationalDifferenceConnection

variable {σ : X ≅ X}

/-- The linearization `k(X) ⊗_{k(X), σ_K} E_η ≅ E_η` attached to a rational difference connection
via `Φ = A⁻¹ ∘ σ_X`. -/
def genericLinearization (E : RationalDifferenceConnection σ) :
    (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).obj
        ((genericFibre X).obj E.bundle).obj ≅
      ((genericFibre X).obj E.bundle).obj :=
  genericFibrePullbackIso σ.hom E.bundle ≪≫
    (finiteProjectiveModules X.functionField).ι.mapIso E.connectionIso.symm

/-- The generic linearization evaluates on `1 ⊗ v` via `A⁻¹ ∘ σ_X`. -/
@[simp]
theorem genericLinearization_hom_tmul (E : RationalDifferenceConnection σ)
    (v : ((genericFibre X).obj E.bundle).obj) :
    E.genericLinearization.hom ((1 : X.functionField) ⊗ₜ v) =
      E.connectionIso.inv.hom ((genericFibrePullbackIso σ.hom E.bundle).hom
        ((1 : X.functionField) ⊗ₜ v)) :=
  (rfl)

/-- The finite-dimensional difference module over `(k(X), σ_K)` associated with a rational
difference connection, with semilinear operator `Φ = A⁻¹ ∘ σ_X`. -/
-- Exposed so its carrier and linearization reduce to `genericFibre` and `genericLinearization`.
abbrev toFrobeniusModule (E : RationalDifferenceConnection σ) :
    (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory :=
  ⟨{ carrier := ((genericFibre X).obj E.bundle).obj
     linearization := E.genericLinearization },
    FrobeniusModuleCat.isFiniteProjective_iff.mpr
      ⟨(finiteProjectiveModules_iff.mp ((genericFibre X).obj E.bundle).property).1,
        (finiteProjectiveModules_iff.mp ((genericFibre X).obj E.bundle).property).2⟩⟩

/-- The semilinear operator of `E.toFrobeniusModule` is `Φ = A⁻¹ ∘ σ_X`. -/
theorem toFrobeniusModule_frobenius_apply (E : RationalDifferenceConnection σ)
    (v : ((genericFibre X).obj E.bundle).obj) :
    E.toFrobeniusModule.obj.frobenius v =
      E.connectionIso.inv.hom ((genericFibrePullbackIso σ.hom E.bundle).hom
        ((1 : X.functionField) ⊗ₜ v)) := by
  rw [FrobeniusModuleCat.frobenius_apply]
  exact E.genericLinearization_hom_tmul v

/-- A regular horizontal morphism of rational difference connections: a morphism of finite locally
free sheaves whose generic-fibre map intertwines the connection isomorphisms. -/
@[ext]
structure Hom (E F : RationalDifferenceConnection σ) where
  /-- The underlying morphism of finite locally free sheaves. -/
  hom : E.bundle ⟶ F.bundle
  /-- The horizontal compatibility condition `(σ^* f)_η ∘ A_E = A_F ∘ f_η`. -/
  comm :
    E.connectionIso.hom ≫ (genericFibre X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map hom) =
      (genericFibre X).map hom ≫ F.connectionIso.hom

attribute [reassoc (attr := simp)] Hom.comm

instance : Category (RationalDifferenceConnection σ) where
  Hom E F := Hom E F
  id E :=
    { hom := 𝟙 E.bundle
      comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := by simp [Hom.comm_assoc] }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The underlying bundle map of the identity morphism is the identity. -/
@[simp]
theorem id_hom (E : RationalDifferenceConnection σ) : (𝟙 E : E ⟶ E).hom = 𝟙 E.bundle :=
  (rfl)

/-- The underlying bundle map of a composite is the composite of the underlying maps. -/
@[simp, reassoc]
theorem comp_hom {E F G : RationalDifferenceConnection σ} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  (rfl)

/-- Construct an isomorphism of rational difference connections from an isomorphism of underlying
bundles satisfying the horizontal compatibility condition. -/
def isoMk {E F : RationalDifferenceConnection σ} (e : E.bundle ≅ F.bundle)
    (h : E.connectionIso.hom ≫
        (genericFibre X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map e.hom) =
      (genericFibre X).map e.hom ≫ F.connectionIso.hom) :
    E ≅ F where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_epi ((genericFibre X).map e.hom), ← Category.assoc, ← h, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, e.hom_inv_id]
    simp [← Functor.map_comp_assoc]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- The underlying forward bundle map of `isoMk e h` is `e.hom`. -/
@[simp]
theorem isoMk_hom_hom {E F : RationalDifferenceConnection σ} (e : E.bundle ≅ F.bundle) (h) :
    (isoMk e h).hom.hom = e.hom :=
  (rfl)

/-- The underlying inverse bundle map of `isoMk e h` is `e.inv`. -/
@[simp]
theorem isoMk_inv_hom {E F : RationalDifferenceConnection σ} (e : E.bundle ≅ F.bundle) (h) :
    (isoMk e h).inv.hom = e.inv :=
  (rfl)

variable (σ) in
/-- Forgetting the connection isomorphism maps a rational difference connection to its underlying
finite locally free sheaf. -/
def forgetBundle : RationalDifferenceConnection σ ⥤ FiniteLocallyFreeSheaf X where
  obj E := E.bundle
  map f := f.hom

/-- The forgetful functor to finite locally free sheaves is faithful. -/
instance : (forgetBundle σ).Faithful where
  map_injective h := Hom.ext h

section WithRationalHom

variable (σ) in
/-- A rational difference connection viewed as an object of the category with rational horizontal
morphisms (`RationalDifferenceConnection.WithRationalHom σ`). -/
@[ext]
structure WithRationalHom where
  /-- The underlying rational difference connection. -/
  conn : RationalDifferenceConnection σ

/-- The `k(X)`-linear map `(σ^* E)_η ⟶ (σ^* F)_η` induced by a rational map `f : E_η ⟶ F_η`
via scalar extension along `σ_K` and the generic-fibre pullback comparison. -/
def pullbackGenericMap {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFibre X).obj E ⟶ (genericFibre X).obj F) :
    ((genericFibre X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E)).obj ⟶
      ((genericFibre X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj F)).obj :=
  (genericFibrePullbackIso σ.hom E).inv ≫
    (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
      (genericFibrePullbackIso σ.hom F).hom

/-- Pulling back the identity map on generic fibres gives the identity. -/
@[simp]
theorem pullbackGenericMap_id (E : FiniteLocallyFreeSheaf X) :
    pullbackGenericMap (σ := σ) (𝟙 ((genericFibre X).obj E)) = 𝟙 _ := by
  simp [pullbackGenericMap]

/-- Pulling back generic-fibre maps respects composition. -/
@[simp, reassoc]
theorem pullbackGenericMap_comp {E F G : FiniteLocallyFreeSheaf X}
    (f : (genericFibre X).obj E ⟶ (genericFibre X).obj F)
    (g : (genericFibre X).obj F ⟶ (genericFibre X).obj G) :
    pullbackGenericMap (σ := σ) (f ≫ g) =
      pullbackGenericMap (σ := σ) f ≫ pullbackGenericMap (σ := σ) g := by
  simp [pullbackGenericMap]

/-- For a regular bundle morphism `φ : E ⟶ F`, the generic-fibre pullback of `φ_η` agrees with
the generic fibre of `σ^* φ`. -/
@[simp]
theorem pullbackGenericMap_map {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    pullbackGenericMap (σ := σ) ((genericFibre X).map φ) =
      ((genericFibre X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map φ)).hom := by
  rw [pullbackGenericMap, Iso.inv_comp_eq, genericFibrePullbackIso_naturality]

/-- A rational horizontal morphism between rational difference connections: a `k(X)`-linear map
between their generic fibres satisfying `(σ^* f) ∘ A_E = A_F ∘ f`. -/
@[ext]
structure WithRationalHom.Hom (E F : WithRationalHom σ) where
  /-- The underlying `k(X)`-linear map between generic fibres. -/
  hom : (genericFibre X).obj E.conn.bundle ⟶ (genericFibre X).obj F.conn.bundle
  /-- The rational horizontal equation `(σ^* f) ∘ A_E = A_F ∘ f`. -/
  comm :
    E.conn.connectionIso.hom.hom ≫ pullbackGenericMap (σ := σ) hom =
      hom.hom ≫ F.conn.connectionIso.hom.hom

attribute [reassoc (attr := simp)] WithRationalHom.Hom.comm

instance : Category (WithRationalHom σ) where
  Hom E F := WithRationalHom.Hom E F
  id E :=
    { hom := 𝟙 _
      comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := by simp [WithRationalHom.Hom.comm_assoc] }
  id_comp _ := WithRationalHom.Hom.ext (Category.id_comp _)
  comp_id _ := WithRationalHom.Hom.ext (Category.comp_id _)
  assoc _ _ _ := WithRationalHom.Hom.ext (Category.assoc _ _ _)

/-- The generic-fibre map of the identity rational horizontal morphism is the identity. -/
@[simp]
theorem WithRationalHom.id_hom (E : WithRationalHom σ) :
    (𝟙 E : E ⟶ E).hom = 𝟙 ((genericFibre X).obj E.conn.bundle) :=
  (rfl)

/-- The generic-fibre map of a composite of rational horizontal morphisms is the composite of the
underlying maps. -/
@[simp, reassoc]
theorem WithRationalHom.comp_hom {E F G : WithRationalHom σ} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  (rfl)

variable (σ) in
/-- Every regular horizontal morphism gives a rational horizontal morphism by passing to the
generic fibre. -/
def toWithRationalHom : RationalDifferenceConnection σ ⥤ WithRationalHom σ where
  obj E := ⟨E⟩
  map {E F} f :=
    { hom := (genericFibre X).map f.hom
      comm := by
        rw [pullbackGenericMap_map]
        exact congrArg (fun x ↦ x.hom) f.comm }

/-- The inclusion of regular horizontal morphisms into rational horizontal morphisms is faithful,
since the generic-fibre functor is faithful on finite locally free sheaves. -/
instance : (toWithRationalHom σ).Faithful where
  map_injective h := Hom.ext ((genericFibre X).map_injective (congrArg WithRationalHom.Hom.hom h))

end WithRationalHom

section Equivalence

/-- A `k(X)`-linear map between generic fibres satisfies the rational horizontal equation
`(σ^* f) ∘ A_E = A_F ∘ f` if and only if it intertwines the linearizations `A⁻¹ ∘ σ_X`. -/
theorem comm_iff_linearization_comm (E F : RationalDifferenceConnection σ)
    (f : (genericFibre X).obj E.bundle ⟶ (genericFibre X).obj F.bundle) :
    E.connectionIso.hom.hom ≫ pullbackGenericMap (σ := σ) f =
        f.hom ≫ F.connectionIso.hom.hom ↔
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
          F.genericLinearization.hom =
        E.genericLinearization.hom ≫ f.hom := by
  let aE := (finiteProjectiveModules X.functionField).ι.mapIso E.connectionIso
  let aF := (finiteProjectiveModules X.functionField).ι.mapIso F.connectionIso
  let pE := genericFibrePullbackIso σ.hom E.bundle
  let pF := genericFibrePullbackIso σ.hom F.bundle
  change aE.hom ≫ pE.inv ≫ (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
        pF.hom = f.hom ≫ aF.hom ↔
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
          pF.hom ≫ aF.inv = (pE.hom ≫ aE.inv) ≫ f.hom
  rw [← Iso.eq_inv_comp, Iso.inv_comp_eq]
  simp only [← Category.assoc, Iso.comp_inv_eq]

variable (σ) in
/-- The generic fibre functor from rational difference connections (with rational horizontal
morphisms) to finite-dimensional difference modules over `(k(X), σ_K)`. -/
-- Exposed so that its object and morphism projections reduce in downstream equivalences.
@[expose]
def genericFibreFunctor :
    WithRationalHom σ ⥤
      (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory where
  obj E := E.conn.toFrobeniusModule
  map {E F} f :=
    ObjectProperty.homMk
      (FrobeniusModuleCat.homMk f.hom.hom
        ((comm_iff_linearization_comm E.conn F.conn f.hom).mp f.comm))
  map_id E := by
    apply ObjectProperty.hom_ext
    apply FrobeniusModuleCat.hom_ext
    dsimp [ObjectProperty.homMk]
    rw [FrobeniusModuleCat.homMk_hom_f, WithRationalHom.id_hom]
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply FrobeniusModuleCat.hom_ext
    dsimp [ObjectProperty.homMk]
    rw [FrobeniusModuleCat.homMk_hom_f, FrobeniusModuleCat.comp_hom_f,
      FrobeniusModuleCat.homMk_hom_f, FrobeniusModuleCat.homMk_hom_f]
    rfl

/-- The underlying `k(X)`-linear map of `(genericFibreFunctor σ).map f` is `f.hom.hom`. -/
@[simp]
theorem genericFibreFunctor_map_hom_hom_f {E F : WithRationalHom σ} (f : E ⟶ F) :
    ((genericFibreFunctor σ).map f).hom.hom.f = f.hom.hom := by
  dsimp [genericFibreFunctor, ObjectProperty.homMk]
  rw [FrobeniusModuleCat.homMk_hom_f]

/-- The generic fibre functor is faithful. -/
instance : (genericFibreFunctor σ).Faithful where
  map_injective {E F a₁ a₂} h := WithRationalHom.Hom.ext <| ObjectProperty.hom_ext _ <| by
    have h' := congrArg (fun α : (genericFibreFunctor σ).obj E ⟶
      (genericFibreFunctor σ).obj F ↦ α.hom.hom.f) h
    rw [genericFibreFunctor_map_hom_hom_f, genericFibreFunctor_map_hom_hom_f] at h'
    exact h'

/-- The generic fibre functor is full: every horizontal map of finite-dimensional difference
modules over `k(X)` comes from a rational horizontal morphism. -/
instance : (genericFibreFunctor σ).Full where
  map_surjective {E F} φ :=
    ⟨{ hom := ObjectProperty.homMk φ.hom.hom.f
       comm := (comm_iff_linearization_comm E.conn F.conn _).mpr φ.hom.hom.h }, by
      apply ObjectProperty.hom_ext; apply FrobeniusModuleCat.hom_ext
      rw [genericFibreFunctor_map_hom_hom_f]; rfl⟩

private def basisFibreIso {M : ModuleCat.{u} X.functionField} {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M) :
    ((genericFibre X).obj (FiniteLocallyFreeSheaf.free X I)).obj ≅ M :=
  genericFibreFreeIso X I ≪≫ b.repr.toModuleIso.symm

variable (σ) in
/-- Realize a difference module `M` over `(k(X), σ_K)` equipped with a finite `k(X)`-basis `b`
as a rational difference connection on the trivial bundle `𝒪_X^I`. -/
def ofBasis (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom) {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M.carrier) : RationalDifferenceConnection σ where
  bundle := FiniteLocallyFreeSheaf.free X I
  connectionIso :=
    (finiteProjectiveModules X.functionField).isoMk <|
      basisFibreIso b ≪≫ M.linearization.symm ≪≫
        (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).mapIso (basisFibreIso b).symm ≪≫
          genericFibrePullbackIso σ.hom (FiniteLocallyFreeSheaf.free X I)

variable (σ) in
/-- The generic fibre of `ofBasis σ M b` is canonically isomorphic to `M` as a difference
module over `(k(X), σ_K)`. -/
def toFrobeniusModuleOfBasisIso (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom)
    {I : Type u} [Finite I] (b : Module.Basis I X.functionField M.carrier) :
    (ofBasis σ M b).toFrobeniusModule.obj ≅ M :=
  FrobeniusModuleCat.isoMk (basisFibreIso b) <| by
    change (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map (basisFibreIso b).hom ≫
        M.linearization.hom =
      (ofBasis σ M b).genericLinearization.hom ≫ (basisFibreIso b).hom
    simp [genericLinearization, ofBasis]

variable (σ) in
/-- Realize a finite-dimensional difference module over `(k(X), σ_K)` on a trivial vector bundle
using a chosen finite basis. -/
def ofFrobeniusModule
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    WithRationalHom σ :=
  haveI : Module.Finite X.functionField M.obj.carrier :=
    (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property).1
  ⟨ofBasis σ M.obj ((Module.finBasis X.functionField M.obj.carrier).reindex Equiv.ulift.symm)⟩

private def ofFrobeniusModuleCounitIso (σ : X ≅ X)
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    (genericFibreFunctor σ).obj (ofFrobeniusModule σ M) ≅ M :=
  haveI : Module.Finite X.functionField M.obj.carrier :=
    (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property).1
  (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).isoMk
    (toFrobeniusModuleOfBasisIso σ M.obj
      ((Module.finBasis X.functionField M.obj.carrier).reindex Equiv.ulift.symm))

variable (σ) in
/-- **Generic fibre equivalence for rational difference connections.** On an integral scheme `X`
with automorphism `σ`, the generic fibre functor is an equivalence between rational difference
connections (with rational horizontal morphisms) and finite-dimensional difference modules over
`(k(X), σ_K)`, with quasi-inverse realized by trivial bundles and rational bases. -/
def genericFibreEquivalence :
    WithRationalHom σ ≌
      (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory :=
  let ε := ofFrobeniusModuleCounitIso σ
  let inv : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory ⥤
      WithRationalHom σ :=
    { obj := ofFrobeniusModule σ
      map {M N} f := (genericFibreFunctor σ).preimage ((ε M).hom ≫ f ≫ (ε N).inv)
      map_id _ := (genericFibreFunctor σ).map_injective (by simp)
      map_comp _ _ := (genericFibreFunctor σ).map_injective (by simp) }
  let counitIso : inv ⋙ genericFibreFunctor σ ≅ 𝟭 _ :=
    NatIso.ofComponents ε fun _ ↦ by simp [inv]
  let unitIso : 𝟭 _ ≅ genericFibreFunctor σ ⋙ inv :=
    NatIso.ofComponents
      (fun E ↦
        (genericFibreFunctor σ).preimageIso (counitIso.symm.app ((genericFibreFunctor σ).obj E)))
      fun f ↦ (genericFibreFunctor σ).map_injective <| by
        simpa using counitIso.inv.naturality ((genericFibreFunctor σ).map f)
  CategoryTheory.Equivalence.mk (genericFibreFunctor σ) inv unitIso counitIso

/-- The forward functor of `genericFibreEquivalence` is `genericFibreFunctor`. -/
@[simp]
theorem genericFibreEquivalence_functor :
    (genericFibreEquivalence σ).functor = genericFibreFunctor σ :=
  (rfl)

/-- The quasi-inverse of `genericFibreEquivalence` realizes a difference module `M` on a trivial
bundle of rank `dim M`. -/
@[simp]
theorem genericFibreEquivalence_inverse_obj_bundle
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    ((genericFibreEquivalence σ).inverse.obj M).conn.bundle =
      FiniteLocallyFreeSheaf.free X
        (ULift.{u} (Fin (Module.finrank X.functionField M.obj.carrier))) :=
  (rfl)

end Equivalence

end RationalDifferenceConnection

end

end TauCeti.AlgebraicGeometry
