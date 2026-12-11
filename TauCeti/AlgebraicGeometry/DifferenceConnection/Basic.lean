/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber

/-!
# Rational difference connections and the generic fiber equivalence

Let `X` be an integral scheme with an automorphism `σ : X ≅ X`, and let `σ_K : k(X) ⟶ k(X)` be
the induced endomorphism of the function field `k(X)`. A *rational difference connection* on
`(X, σ)` consists of a finite locally free sheaf `E` on `X` together with an isomorphism
`A : E_η ≅ (σ^* E)_η` on the generic fiber (`RationalDifferenceConnection`).

Its *regular horizontal morphisms* are morphisms `f : E ⟶ F` of finite locally free sheaves whose
generic-fiber map satisfies `(σ^* f)_η ∘ A_E = A_F ∘ f_η`. Allowing all `k(X)`-linear maps on the
generic fiber that satisfy this horizontal equation defines the category
`RationalDifferenceConnection.WithRationalHom` with rational horizontal morphisms, into which the
regular category embeds faithfully.

Passing to the generic fiber with semilinear operator `Φ = A⁻¹ ∘ σ_X` — realized as a linearization
`k(X) ⊗_{k(X), σ_K} E_η ≅ (σ^* E)_η ≅ E_η` — yields an equivalence
`RationalDifferenceConnection.genericFiberEquivalence` from `WithRationalHom` to the category of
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

/-- A *rational difference connection* on an integral scheme `X` equipped with an automorphism
`σ : X ≅ X`: a finite locally free sheaf `bundle` together with an isomorphism `connectionIso` on
the generic fiber between `bundle` and `σ^* bundle`. -/
@[ext]
structure RationalDifferenceConnection (σ : X ≅ X) where
  /-- The underlying finite locally free sheaf. -/
  bundle : FiniteLocallyFreeSheaf X
  /-- The rational connection isomorphism `A : E_η ≅ (σ^* E)_η` on the generic fiber. -/
  connectionIso :
    (genericFiber X).obj bundle ≅
      (genericFiber X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj bundle)

namespace RationalDifferenceConnection

variable {σ : X ≅ X}

/-- The linearization `k(X) ⊗_{k(X), σ_K} E_η ≅ E_η` attached to a rational difference connection
via `Φ = A⁻¹ ∘ σ_X`. -/
def genericLinearization (E : RationalDifferenceConnection σ) :
    (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).obj
        ((genericFiber X).obj E.bundle).obj ≅
      ((genericFiber X).obj E.bundle).obj :=
  genericFiberPullbackIso σ.hom E.bundle ≪≫
    (finiteProjectiveModules X.functionField).ι.mapIso E.connectionIso.symm

/-- The generic linearization evaluates on `1 ⊗ v` via `A⁻¹ ∘ σ_X`. -/
@[simp]
theorem genericLinearization_hom_tmul (E : RationalDifferenceConnection σ)
    (v : ((genericFiber X).obj E.bundle).obj) :
    E.genericLinearization.hom ((1 : X.functionField) ⊗ₜ v) =
      E.connectionIso.inv.hom ((genericFiberPullbackIso σ.hom E.bundle).hom
        ((1 : X.functionField) ⊗ₜ v)) :=
  (rfl)

/-- The finite-dimensional difference module over `(k(X), σ_K)` associated with a rational
difference connection, with semilinear operator `Φ = A⁻¹ ∘ σ_X`. -/
-- Reducible so its carrier and linearization reduce to `genericFiber` and `genericLinearization`:
-- morphisms such as `FrobeniusModuleCat.homMk f.hom.hom` in `genericFiberFunctor` are typed by the
-- generic fiber, and `rw` motives need this identification at reducible transparency.
abbrev toFrobeniusModule (E : RationalDifferenceConnection σ) :
    (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory :=
  ⟨{ carrier := ((genericFiber X).obj E.bundle).obj
     linearization := E.genericLinearization },
    FrobeniusModuleCat.isFiniteProjective_iff.mpr
      ⟨(finiteProjectiveModules_iff.mp ((genericFiber X).obj E.bundle).property).1,
        (finiteProjectiveModules_iff.mp ((genericFiber X).obj E.bundle).property).2⟩⟩

/-- The semilinear operator of `E.toFrobeniusModule` is `Φ = A⁻¹ ∘ σ_X`. -/
@[simp]
theorem toFrobeniusModule_frobenius_apply (E : RationalDifferenceConnection σ)
    (v : ((genericFiber X).obj E.bundle).obj) :
    E.toFrobeniusModule.obj.frobenius v =
      E.connectionIso.inv.hom ((genericFiberPullbackIso σ.hom E.bundle).hom
        ((1 : X.functionField) ⊗ₜ v)) :=
  (FrobeniusModuleCat.frobenius_apply E.toFrobeniusModule.obj v).trans
    (E.genericLinearization_hom_tmul v)

/-- A regular horizontal morphism of rational difference connections: a morphism of finite locally
free sheaves whose generic-fiber map intertwines the connection isomorphisms. -/
@[ext]
structure Hom (E F : RationalDifferenceConnection σ) where
  /-- The underlying morphism of finite locally free sheaves. -/
  hom : E.bundle ⟶ F.bundle
  /-- The horizontal compatibility condition `(σ^* f)_η ∘ A_E = A_F ∘ f_η`. -/
  comm :
    E.connectionIso.hom ≫ (genericFiber X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map hom) =
      (genericFiber X).map hom ≫ F.connectionIso.hom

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
        (genericFiber X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map e.hom) =
      (genericFiber X).map e.hom ≫ F.connectionIso.hom) :
    E ≅ F where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_epi ((genericFiber X).map e.hom), ← Category.assoc, ← h, Category.assoc,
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
@[expose]
def forgetBundle : RationalDifferenceConnection σ ⥤ FiniteLocallyFreeSheaf X where
  obj E := E.bundle
  map f := f.hom

/-- The forgetful functor sends a rational difference connection to its underlying bundle. -/
@[simp]
theorem forgetBundle_obj (E : RationalDifferenceConnection σ) : (forgetBundle σ).obj E = E.bundle :=
  (rfl)

/-- The forgetful functor sends a regular horizontal morphism to its underlying bundle map. -/
@[simp]
theorem forgetBundle_map {E F : RationalDifferenceConnection σ} (f : E ⟶ F) :
    (forgetBundle σ).map f = f.hom :=
  (rfl)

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
via scalar extension along `σ_K` and the generic-fiber pullback comparison. -/
def pullbackGenericMap {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    ((genericFiber X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E)).obj ⟶
      ((genericFiber X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj F)).obj :=
  (genericFiberPullbackIso σ.hom E).inv ≫
    (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
      (genericFiberPullbackIso σ.hom F).hom

/-- Pulling back the identity map on generic fibers gives the identity. -/
@[simp]
theorem pullbackGenericMap_id (E : FiniteLocallyFreeSheaf X) :
    pullbackGenericMap (σ := σ) (𝟙 ((genericFiber X).obj E)) = 𝟙 _ := by
  simp [pullbackGenericMap]

/-- Pulling back generic-fiber maps respects composition. -/
@[simp, reassoc]
theorem pullbackGenericMap_comp {E F G : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F)
    (g : (genericFiber X).obj F ⟶ (genericFiber X).obj G) :
    pullbackGenericMap (σ := σ) (f ≫ g) =
      pullbackGenericMap (σ := σ) f ≫ pullbackGenericMap (σ := σ) g := by
  simp [pullbackGenericMap]

/-- For a regular bundle morphism `φ : E ⟶ F`, the generic-fiber pullback of `φ_η` agrees with
the generic fiber of `σ^* φ`. -/
@[simp]
theorem pullbackGenericMap_map {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    pullbackGenericMap (σ := σ) ((genericFiber X).map φ) =
      ((genericFiber X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map φ)).hom := by
  rw [pullbackGenericMap, Iso.inv_comp_eq, genericFiberPullbackIso_naturality]

/-- A rational horizontal morphism between rational difference connections: a `k(X)`-linear map
between their generic fibers satisfying `(σ^* f) ∘ A_E = A_F ∘ f`. -/
@[ext]
structure WithRationalHom.Hom (E F : WithRationalHom σ) where
  /-- The underlying `k(X)`-linear map between generic fibers. -/
  hom : (genericFiber X).obj E.conn.bundle ⟶ (genericFiber X).obj F.conn.bundle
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

/-- The generic-fiber map of the identity rational horizontal morphism is the identity. -/
@[simp]
theorem WithRationalHom.id_hom (E : WithRationalHom σ) :
    (𝟙 E : E ⟶ E).hom = 𝟙 ((genericFiber X).obj E.conn.bundle) :=
  (rfl)

/-- The generic-fiber map of a composite of rational horizontal morphisms is the composite of the
underlying maps. -/
@[simp, reassoc]
theorem WithRationalHom.comp_hom {E F G : WithRationalHom σ} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  (rfl)

variable (σ) in
/-- Every regular horizontal morphism gives a rational horizontal morphism by passing to the
generic fiber. -/
@[expose]
def toWithRationalHom : RationalDifferenceConnection σ ⥤ WithRationalHom σ where
  obj E := ⟨E⟩
  map {E F} f :=
    { hom := (genericFiber X).map f.hom
      comm := by
        rw [pullbackGenericMap_map]
        exact congrArg (fun x ↦ x.hom) f.comm }

/-- The underlying rational difference connection of `(toWithRationalHom σ).obj E` is `E`. -/
@[simp]
theorem toWithRationalHom_obj_conn (E : RationalDifferenceConnection σ) :
    ((toWithRationalHom σ).obj E).conn = E :=
  (rfl)

/-- A regular horizontal morphism becomes the rational horizontal morphism given by its
generic-fiber map. -/
@[simp]
theorem toWithRationalHom_map_hom {E F : RationalDifferenceConnection σ} (f : E ⟶ F) :
    ((toWithRationalHom σ).map f).hom = (genericFiber X).map f.hom :=
  (rfl)

/-- The inclusion of regular horizontal morphisms into rational horizontal morphisms is faithful,
since the generic-fiber functor is faithful on finite locally free sheaves. -/
instance : (toWithRationalHom σ).Faithful where
  map_injective h := Hom.ext ((genericFiber X).map_injective (congrArg WithRationalHom.Hom.hom h))

end WithRationalHom

section Equivalence

/-- A `k(X)`-linear map between generic fibers satisfies the rational horizontal equation
`(σ^* f) ∘ A_E = A_F ∘ f` if and only if it intertwines the linearizations `A⁻¹ ∘ σ_X`. -/
theorem comm_iff_linearization_comm (E F : RationalDifferenceConnection σ)
    (f : (genericFiber X).obj E.bundle ⟶ (genericFiber X).obj F.bundle) :
    E.connectionIso.hom.hom ≫ pullbackGenericMap (σ := σ) f =
        f.hom ≫ F.connectionIso.hom.hom ↔
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
          F.genericLinearization.hom =
        E.genericLinearization.hom ≫ f.hom := by
  let aE := (finiteProjectiveModules X.functionField).ι.mapIso E.connectionIso
  let aF := (finiteProjectiveModules X.functionField).ι.mapIso F.connectionIso
  let pE := genericFiberPullbackIso σ.hom E.bundle
  let pF := genericFiberPullbackIso σ.hom F.bundle
  -- Restate both sides through the isomorphisms `aE`, `aF`, `pE`, `pF` by unfolding
  -- `pullbackGenericMap` and `genericLinearization`, so that `Iso.eq_inv_comp` and
  -- `Iso.comp_inv_eq` apply; the two sides are definitionally these composites.
  change aE.hom ≫ pE.inv ≫ (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
        pF.hom = f.hom ≫ aF.hom ↔
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
          pF.hom ≫ aF.inv = (pE.hom ≫ aE.inv) ≫ f.hom
  rw [← Iso.eq_inv_comp, Iso.inv_comp_eq]
  simp only [← Category.assoc, Iso.comp_inv_eq]

variable (σ) in
/-- The generic fiber functor from rational difference connections (with rational horizontal
morphisms) to finite-dimensional difference modules over `(k(X), σ_K)`. -/
-- Exposed so that its object and morphism projections reduce in downstream equivalences.
@[expose]
def genericFiberFunctor :
    WithRationalHom σ ⥤
      (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory where
  obj E := E.conn.toFrobeniusModule
  map {E F} f :=
    ObjectProperty.homMk
      (FrobeniusModuleCat.homMk f.hom.hom
        ((comm_iff_linearization_comm E.conn F.conn f.hom).mp f.comm))
  map_id E := by
    ext
    simp
  map_comp f g := by
    ext
    simp

/-- The generic fiber functor sends `E` to the difference module `E.conn.toFrobeniusModule`. -/
@[simp]
theorem genericFiberFunctor_obj (E : WithRationalHom σ) :
    (genericFiberFunctor σ).obj E = E.conn.toFrobeniusModule :=
  (rfl)

/-- The underlying `k(X)`-linear map of `(genericFiberFunctor σ).map f` is `f.hom.hom`. -/
@[simp]
theorem genericFiberFunctor_map_hom_hom_f {E F : WithRationalHom σ} (f : E ⟶ F) :
    ((genericFiberFunctor σ).map f).hom.hom.f = f.hom.hom := by
  dsimp [genericFiberFunctor, ObjectProperty.homMk]
  rw [FrobeniusModuleCat.homMk_hom_f]

/-- The generic fiber functor is faithful. -/
instance : (genericFiberFunctor σ).Faithful where
  map_injective {E F a₁ a₂} h := WithRationalHom.Hom.ext <| ObjectProperty.hom_ext _ <| by
    have h' := congrArg (fun α : (genericFiberFunctor σ).obj E ⟶
      (genericFiberFunctor σ).obj F ↦ α.hom.hom.f) h
    rw [genericFiberFunctor_map_hom_hom_f, genericFiberFunctor_map_hom_hom_f] at h'
    exact h'

/-- The generic fiber functor is full: every horizontal map of finite-dimensional difference
modules over `k(X)` comes from a rational horizontal morphism. -/
instance : (genericFiberFunctor σ).Full where
  map_surjective {E F} φ :=
    ⟨{ hom := ObjectProperty.homMk φ.hom.hom.f
       comm := (comm_iff_linearization_comm E.conn F.conn _).mpr φ.hom.hom.h },
      ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by
        rw [genericFiberFunctor_map_hom_hom_f]
        exact ObjectProperty.homMk_hom _⟩

variable (σ) in
/-- Realize a difference module `M` over `(k(X), σ_K)` equipped with a finite `k(X)`-basis `b`
as a rational difference connection on the trivial bundle `𝒪_X^I`. -/
-- Exposed so that statements about its connection isomorphism are typed by the trivial bundle.
@[expose]
def ofBasis (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom) {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M.carrier) : RationalDifferenceConnection σ where
  bundle := FiniteLocallyFreeSheaf.free X I
  connectionIso :=
    (finiteProjectiveModules X.functionField).isoMk <|
      genericFiberFreeIsoOfBasis b ≪≫ M.linearization.symm ≪≫
        (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).mapIso
            (genericFiberFreeIsoOfBasis b).symm ≪≫
          genericFiberPullbackIso σ.hom (FiniteLocallyFreeSheaf.free X I)

/-- The underlying bundle of `ofBasis σ M b` is the trivial bundle `𝒪_X^I`. -/
@[simp]
theorem ofBasis_bundle (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom) {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M.carrier) :
    (ofBasis σ M b).bundle = FiniteLocallyFreeSheaf.free X I :=
  (rfl)

/-- The connection isomorphism of `ofBasis σ M b` transports `M.linearization⁻¹` along the
identification of the generic fiber of `𝒪_X^I` with `M` given by `b`. -/
theorem ofBasis_connectionIso_hom_hom (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom)
    {I : Type u} [Finite I] (b : Module.Basis I X.functionField M.carrier) :
    (ofBasis σ M b).connectionIso.hom.hom =
      (genericFiberFreeIsoOfBasis b).hom ≫ M.linearization.inv ≫
        (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map
          (genericFiberFreeIsoOfBasis b).inv ≫
        (genericFiberPullbackIso σ.hom (FiniteLocallyFreeSheaf.free X I)).hom :=
  (rfl)

/-- The generic linearization of `ofBasis σ M b` is `M.linearization`, transported along the
identification of the generic fiber of `𝒪_X^I` with `M` given by `b`. -/
@[simp]
theorem ofBasis_genericLinearization_hom (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom)
    {I : Type u} [Finite I] (b : Module.Basis I X.functionField M.carrier) :
    (ofBasis σ M b).genericLinearization.hom =
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map
          (genericFiberFreeIsoOfBasis b).hom ≫
        M.linearization.hom ≫ (genericFiberFreeIsoOfBasis b).inv := by
  simp [genericLinearization, ofBasis]

variable (σ) in
/-- The generic fiber of `ofBasis σ M b` is canonically isomorphic to `M` as a difference
module over `(k(X), σ_K)`. -/
def toFrobeniusModuleOfBasisIso (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom)
    {I : Type u} [Finite I] (b : Module.Basis I X.functionField M.carrier) :
    (ofBasis σ M b).toFrobeniusModule.obj ≅ M :=
  FrobeniusModuleCat.isoMk (genericFiberFreeIsoOfBasis b) <|
    ((Iso.eq_comp_inv (genericFiberFreeIsoOfBasis b)).mp <|
      (ofBasis_genericLinearization_hom M b).trans (Category.assoc _ _ _).symm).symm

variable (σ) in
/-- Realize a finite-dimensional difference module over `(k(X), σ_K)` on a trivial vector bundle
using a chosen finite basis. -/
def ofFrobeniusModule
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    WithRationalHom σ :=
  haveI : Module.Finite X.functionField M.obj.carrier :=
    (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property).1
  ⟨ofBasis σ M.obj ((Module.finBasis X.functionField M.obj.carrier).reindex Equiv.ulift.symm)⟩

/-- The rational difference connection realizing `M` is the trivial-bundle realization along the
chosen basis `Module.finBasis`. -/
theorem ofFrobeniusModule_conn
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory)
    [Module.Finite X.functionField M.obj.carrier] :
    (ofFrobeniusModule σ M).conn =
      ofBasis σ M.obj ((Module.finBasis X.functionField M.obj.carrier).reindex Equiv.ulift.symm) :=
  (rfl)

variable (σ) in
/-- The generic fiber of the trivial-bundle realization of a finite-dimensional difference module
`M` is isomorphic to `M`; this is the counit of `genericFiberEquivalence`. -/
def ofFrobeniusModuleCounitIso
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    (genericFiberFunctor σ).obj (ofFrobeniusModule σ M) ≅ M :=
  haveI : Module.Finite X.functionField M.obj.carrier :=
    (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property).1
  (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).isoMk
    (toFrobeniusModuleOfBasisIso σ M.obj
      ((Module.finBasis X.functionField M.obj.carrier).reindex Equiv.ulift.symm))

variable (σ) in
/-- **Generic fiber equivalence for rational difference connections.** On an integral scheme `X`
with automorphism `σ`, the generic fiber functor is an equivalence between rational difference
connections (with rational horizontal morphisms) and finite-dimensional difference modules over
`(k(X), σ_K)`, with quasi-inverse realized by trivial bundles and rational bases. -/
-- Exposed so that statements about its unit and counit are typed by `ofFrobeniusModule`.
@[expose]
def genericFiberEquivalence :
    WithRationalHom σ ≌
      (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory :=
  let ε := ofFrobeniusModuleCounitIso σ
  let inv : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory ⥤
      WithRationalHom σ :=
    { obj := ofFrobeniusModule σ
      map {M N} f := (genericFiberFunctor σ).preimage ((ε M).hom ≫ f ≫ (ε N).inv)
      map_id _ := (genericFiberFunctor σ).map_injective (by simp)
      map_comp _ _ := (genericFiberFunctor σ).map_injective (by simp) }
  let counitIso : inv ⋙ genericFiberFunctor σ ≅ 𝟭 _ :=
    NatIso.ofComponents ε fun _ ↦ by simp [inv]
  let unitIso : 𝟭 _ ≅ genericFiberFunctor σ ⋙ inv :=
    NatIso.ofComponents
      (fun E ↦
        (genericFiberFunctor σ).preimageIso (counitIso.symm.app ((genericFiberFunctor σ).obj E)))
      fun f ↦ (genericFiberFunctor σ).map_injective <| by
        simpa using counitIso.inv.naturality ((genericFiberFunctor σ).map f)
  CategoryTheory.Equivalence.mk (genericFiberFunctor σ) inv unitIso counitIso

/-- The forward functor of `genericFiberEquivalence` is `genericFiberFunctor`. -/
@[simp]
theorem genericFiberEquivalence_functor :
    (genericFiberEquivalence σ).functor = genericFiberFunctor σ :=
  (rfl)

/-- The quasi-inverse of `genericFiberEquivalence` is the trivial-bundle realization
`ofFrobeniusModule`. -/
@[simp]
theorem genericFiberEquivalence_inverse_obj
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    (genericFiberEquivalence σ).inverse.obj M = ofFrobeniusModule σ M :=
  (rfl)

/-- The counit of `genericFiberEquivalence` at `M` is `ofFrobeniusModuleCounitIso σ M`. -/
theorem genericFiberEquivalence_counitIso_app
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    (genericFiberEquivalence σ).counitIso.app M = ofFrobeniusModuleCounitIso σ M :=
  (rfl)

/-- The quasi-inverse of `genericFiberEquivalence` realizes a difference module `M` on a trivial
bundle of rank `dim M`. -/
theorem genericFiberEquivalence_inverse_obj_bundle
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    ((genericFiberEquivalence σ).inverse.obj M).conn.bundle =
      FiniteLocallyFreeSheaf.free X
        (ULift.{u} (Fin (Module.finrank X.functionField M.obj.carrier))) :=
  (rfl)

end Equivalence

end RationalDifferenceConnection

end

end TauCeti.AlgebraicGeometry
