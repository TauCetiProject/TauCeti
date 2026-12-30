/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic
public import TauCeti.CategoryTheory.Inserter.Basic
import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv

/-!
# Rational difference connections and the generic fiber equivalence

Let `X` be an integral scheme with an automorphism `σ : X ≅ X`, and let `σ_K : k(X) ⟶ k(X)` be
the induced endomorphism of the function field `k(X)`. A *rational difference connection* on
`(X, σ)` consists of a finite locally free sheaf `E` on `X` together with an isomorphism
`A : E_η ≅ (σ^* E)_η` on the generic fiber (`RationalDifferenceConnection`), realized as the full
subcategory of `Inserter (genericFiber X) (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)`
on invertible structure arrows.

Allowing all `k(X)`-linear maps on the generic fiber that satisfy the horizontal equation
`(σ^* f) ∘ A_E = A_F ∘ f` defines the category `RationalDifferenceConnection.WithRationalHom`
(induced along `toFrobeniusModule`), into which the regular category embeds faithfully.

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
abbrev RationalDifferenceConnection (σ : X ≅ X) :=
  Inserter.IsoInserter (genericFiber X) (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)

namespace RationalDifferenceConnection

variable {σ : X ≅ X}

/-- The underlying finite locally free sheaf of a rational difference connection. -/
abbrev bundle (E : RationalDifferenceConnection σ) : FiniteLocallyFreeSheaf X :=
  E.obj.obj

/-- The rational connection isomorphism `A : E_η ≅ (σ^* E)_η` on the generic fiber. -/
def connectionIso (E : RationalDifferenceConnection σ) :
    (genericFiber X).obj E.bundle ≅
      (genericFiber X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle) :=
  haveI : IsIso E.obj.hom := E.property
  asIso E.obj.hom

/-- The forward arrow of `E.connectionIso` is the underlying inserter structure morphism. -/
@[simp]
theorem connectionIso_hom (E : RationalDifferenceConnection σ) :
    E.connectionIso.hom = E.obj.hom :=
  (rfl)

/-- Construct a rational difference connection from a finite locally free sheaf and a
generic-fiber isomorphism `A : E_η ≅ (σ^* E)_η`. -/
-- Exposed so that `mk_bundle`, `mk_connectionIso`, and `ofBasis` reduce the underlying bundle
-- and connection isomorphism cleanly.
@[expose]
def mk (bundle : FiniteLocallyFreeSheaf X)
    (connectionIso :
      (genericFiber X).obj bundle ≅
        (genericFiber X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj bundle)) :
    RationalDifferenceConnection σ :=
  ⟨{ obj := bundle, hom := connectionIso.hom }, inferInstance⟩

/-- The underlying bundle of `mk bundle connectionIso` is `bundle`. -/
@[simp]
theorem mk_bundle (bundle : FiniteLocallyFreeSheaf X)
    (connectionIso :
      (genericFiber X).obj bundle ≅
        (genericFiber X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj bundle)) :
    (mk bundle connectionIso).bundle = bundle :=
  (rfl)

/-- The connection isomorphism of `mk bundle connectionIso` is `connectionIso`. -/
@[simp]
theorem mk_connectionIso (bundle : FiniteLocallyFreeSheaf X)
    (connectionIso :
      (genericFiber X).obj bundle ≅
        (genericFiber X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj bundle)) :
    (mk bundle connectionIso).connectionIso = connectionIso :=
  Iso.ext rfl

@[simp] theorem mk_bundle_connectionIso (E : RationalDifferenceConnection σ) :
    mk E.bundle E.connectionIso = E := by
  apply ObjectProperty.FullSubcategory.ext
  simp [mk]

/-- Construct an isomorphism of rational difference connections from an isomorphism of underlying
bundles satisfying the horizontal compatibility condition. -/
def isoMk {E F : RationalDifferenceConnection σ} (e : E.bundle ≅ F.bundle)
    (h : (genericFiber X).map e.hom ≫ F.connectionIso.hom =
      E.connectionIso.hom ≫
        (genericFiber X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map e.hom)) :
    E ≅ F :=
  ObjectProperty.isoMk _ (Inserter.mkIso e h)

/-- The underlying forward bundle map of `isoMk e h` is `e.hom`. -/
@[simp]
theorem isoMk_hom_hom_hom {E F : RationalDifferenceConnection σ} (e : E.bundle ≅ F.bundle) (h) :
    (isoMk e h).hom.hom.hom = e.hom :=
  (rfl)

/-- The underlying inverse bundle map of `isoMk e h` is `e.inv`. -/
@[simp]
theorem isoMk_inv_hom_hom {E F : RationalDifferenceConnection σ} (e : E.bundle ≅ F.bundle) (h) :
    (isoMk e h).inv.hom.hom = e.inv :=
  (rfl)

variable (σ) in
/-- Forgetting the connection isomorphism maps a rational difference connection to its underlying
finite locally free sheaf. -/
abbrev forgetBundle : RationalDifferenceConnection σ ⥤ FiniteLocallyFreeSheaf X :=
  Inserter.IsoInserter.forget (genericFiber X)
    (FiniteLocallyFreeSheaf.pullback σ.hom ⋙ genericFiber X)

/-- The forgetful functor sends a rational difference connection to its underlying bundle. -/
@[simp↓]
theorem forgetBundle_obj (E : RationalDifferenceConnection σ) : (forgetBundle σ).obj E = E.bundle :=
  (rfl)

/-- The forgetful functor sends a regular horizontal morphism to its underlying bundle map. -/
@[simp]
theorem forgetBundle_map {E F : RationalDifferenceConnection σ} (f : E ⟶ F) :
    (forgetBundle σ).map f = f.hom.hom :=
  (rfl)

/-- Construct a regular horizontal morphism from a bundle map satisfying the horizontal
equation on generic fibers. -/
def homMk {E F : RationalDifferenceConnection σ} (f : E.bundle ⟶ F.bundle)
    (h : (genericFiber X).map f ≫ F.connectionIso.hom =
      E.connectionIso.hom ≫
        (genericFiber X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map f)) :
    E ⟶ F :=
  ObjectProperty.homMk ⟨f, h⟩

/-- The underlying bundle map of a regular horizontal morphism built from `f` is `f`. -/
@[simp]
theorem homMk_hom_hom {E F : RationalDifferenceConnection σ}
    (f : E.bundle ⟶ F.bundle) (h) :
    (homMk f h).hom.hom = f :=
  (rfl)

/-- The underlying bundle map of a regular horizontal morphism satisfies the horizontal equation
on generic fibers. -/
@[reassoc]
theorem comm {E F : RationalDifferenceConnection σ} (f : E ⟶ F) :
    (genericFiber X).map ((forgetBundle σ).map f) ≫ F.connectionIso.hom =
      E.connectionIso.hom ≫
        (genericFiber X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map
          ((forgetBundle σ).map f)) :=
  f.hom.comm

/-- The linearization `k(X) ⊗_{k(X), σ_K} E_η ≅ E_η` attached to a rational difference connection
via `Φ = A⁻¹ ∘ σ_X`. -/
def genericLinearization (E : RationalDifferenceConnection σ) :
    (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).obj
        ((genericFiber X).obj E.bundle).obj ≅
      ((genericFiber X).obj E.bundle).obj :=
  genericFiberPullbackIso σ.hom E.bundle ≪≫
    (finiteProjectiveModules X.functionField).ι.mapIso E.connectionIso.symm

/-- The comparison `k(X) ⊗_{k(X), σ_K} E_η ≅ (σ^* E)_η` followed by the inverse connection. -/
theorem genericLinearization_hom (E : RationalDifferenceConnection σ) :
    E.genericLinearization.hom = (genericFiberPullbackIso σ.hom E.bundle).hom ≫
      E.connectionIso.inv.hom := by
  rw [genericLinearization, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map]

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
-- morphisms in `WithRationalHom` and `genericFiberFunctor` are typed through `toFrobeniusModule`,
-- and `rw` motives need this identification at reducible transparency.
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

/-- The semilinear operator `Φ` of `E.toFrobeniusModule` is `A⁻¹ ∘ pullbackGenericSemilinear`. -/
theorem toFrobeniusModule_frobenius_apply_eq_connectionIso_inv_pullbackGenericSemilinear
    (E : RationalDifferenceConnection σ)
    (v : ((genericFiber X).obj E.bundle).obj) :
    E.toFrobeniusModule.obj.frobenius v =
      E.connectionIso.inv.hom (pullbackGenericSemilinear σ.hom E.bundle v) := by
  -- The tensor is over the function field map of σ.hom in both presentations.
  rw [toFrobeniusModule_frobenius_apply, pullbackGenericSemilinear_apply]; rfl

/-- The shift is an automorphism, so the semilinear action is bijective. -/
theorem frobenius_bijective (A : RationalDifferenceConnection σ) :
    Function.Bijective A.toFrobeniusModule.obj.frobenius := by
  suffices ∀ M : FrobeniusModuleCat σ.hom.functionFieldMap.hom,
      Function.Bijective M.frobenius from this _
  rw [← Scheme.Hom.functionFieldEquiv_toRingHom σ.hom]
  exact FrobeniusModuleCat.frobenius_bijective

/-- A `k(X)`-linear map between generic fibers satisfies the rational horizontal equation
`(σ^* f) ∘ A_E = A_F ∘ f` if and only if it intertwines the linearizations `A⁻¹ ∘ σ_X`. -/
theorem comm_iff_linearization_comm (E F : RationalDifferenceConnection σ)
    (f : (genericFiber X).obj E.bundle ⟶ (genericFiber X).obj F.bundle) :
    E.connectionIso.hom.hom ≫ pullbackGenericMap σ.hom f =
        f.hom ≫ F.connectionIso.hom.hom ↔
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
          F.genericLinearization.hom =
        E.genericLinearization.hom ≫ f.hom := by
  let aE := (finiteProjectiveModules X.functionField).ι.mapIso E.connectionIso
  let aF := (finiteProjectiveModules X.functionField).ι.mapIso F.connectionIso
  let pE := genericFiberPullbackIso σ.hom E.bundle
  let pF := genericFiberPullbackIso σ.hom F.bundle
  rw [pullbackGenericMap_eq]
  unfold genericLinearization
  -- Restate both sides through the isomorphisms `aE`, `aF`, `pE`, `pF` so that `Iso.eq_inv_comp`
  -- and `Iso.comp_inv_eq` apply; the two sides are definitionally these composites.
  change aE.hom ≫ pE.inv ≫ (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
        pF.hom = f.hom ≫ aF.hom ↔
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map f.hom ≫
          pF.hom ≫ aF.inv = (pE.hom ≫ aE.inv) ≫ f.hom
  rw [← Iso.eq_inv_comp, Iso.inv_comp_eq]
  simp only [← Category.assoc, Iso.comp_inv_eq]

section WithRationalHom

variable (σ) in
/-- The category of rational difference connections with rational horizontal morphisms, induced
along `toFrobeniusModule` so its morphisms are horizontal `k(X)`-linear maps between generic
fibers. -/
abbrev WithRationalHom :=
  InducedCategory
    (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory
    (toFrobeniusModule (σ := σ))

variable (σ) in
/-- The generic fiber functor from rational difference connections (with rational horizontal
morphisms) to finite-dimensional difference modules over `(k(X), σ_K)`. -/
-- Exposed so that `(genericFiberFunctor σ).obj E` reduces to `E.toFrobeniusModule` in dependent
-- morphism and equivalence statements.
@[expose]
def genericFiberFunctor :
    WithRationalHom σ ⥤
      (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory :=
  inducedFunctor (toFrobeniusModule (σ := σ))

/-- The generic fiber functor sends `E` to the difference module `E.toFrobeniusModule`. -/
@[simp]
theorem genericFiberFunctor_obj (E : WithRationalHom σ) :
    (genericFiberFunctor σ).obj E = E.toFrobeniusModule :=
  (rfl)

/-- The generic fiber functor sends a rational horizontal morphism to its underlying
difference-module morphism. -/
@[simp]
theorem genericFiberFunctor_map {E F : WithRationalHom σ} (f : E ⟶ F) :
    (genericFiberFunctor σ).map f = f.hom :=
  (rfl)

/-- The generic fiber functor is faithful. -/
instance : (genericFiberFunctor σ).Faithful :=
  inferInstanceAs (inducedFunctor (toFrobeniusModule (σ := σ))).Faithful

/-- The generic fiber functor is full. -/
instance : (genericFiberFunctor σ).Full :=
  inferInstanceAs (inducedFunctor (toFrobeniusModule (σ := σ))).Full

/-- Extract the underlying `k(X)`-linear map between generic fibers from a rational horizontal
morphism. -/
def WithRationalHom.fiberMap {E F : WithRationalHom σ} (f : E ⟶ F) :
    (genericFiber X).obj E.bundle ⟶ (genericFiber X).obj F.bundle :=
  ObjectProperty.homMk f.hom.hom.hom.f

/-- The underlying `ModuleCat` morphism of `WithRationalHom.fiberMap f` is `f.hom.hom.hom.f`. -/
@[simp]
theorem WithRationalHom.fiberMap_hom {E F : WithRationalHom σ} (f : E ⟶ F) :
    (WithRationalHom.fiberMap f).hom = f.hom.hom.hom.f :=
  (rfl)

/-- The generic-fiber map of the identity rational morphism is the identity. -/
@[simp]
theorem WithRationalHom.fiberMap_id (E : WithRationalHom σ) :
    WithRationalHom.fiberMap (𝟙 E) = 𝟙 ((genericFiber X).obj E.bundle) := by
  apply ObjectProperty.hom_ext
  simp

/-- The generic-fiber map of a composite of rational morphisms is the composite of their maps. -/
@[simp]
theorem WithRationalHom.fiberMap_comp {E F G : WithRationalHom σ} (f : E ⟶ F) (g : F ⟶ G) :
    WithRationalHom.fiberMap (f ≫ g) =
      WithRationalHom.fiberMap f ≫ WithRationalHom.fiberMap g := by
  apply ObjectProperty.hom_ext
  simp

/-- Rational horizontal morphisms are determined by their generic-fiber maps. -/
@[ext]
theorem WithRationalHom.hom_ext {E F : WithRationalHom σ} {f g : E ⟶ F}
    (h : WithRationalHom.fiberMap f = WithRationalHom.fiberMap g) : f = g :=
  InducedCategory.hom_ext <| ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <|
    congrArg (fun m ↦ m.hom) h

/-- Construct a rational horizontal morphism from a `k(X)`-linear map between generic fibers
satisfying the rational horizontal equation `(σ^* f) ∘ A_E = A_F ∘ f`. -/
def WithRationalHom.homMk {E F : WithRationalHom σ}
    (f : (genericFiber X).obj E.bundle ⟶ (genericFiber X).obj F.bundle)
    (hf : E.connectionIso.hom.hom ≫ pullbackGenericMap σ.hom f =
      f.hom ≫ F.connectionIso.hom.hom) :
    E ⟶ F :=
  InducedCategory.homMk <| ObjectProperty.homMk <|
    FrobeniusModuleCat.homMk f.hom ((comm_iff_linearization_comm E F f).mp hf)

/-- The generic-fiber map of `WithRationalHom.homMk f hf` is `f`. -/
@[simp]
theorem WithRationalHom.fiberMap_homMk {E F : WithRationalHom σ}
    (f : (genericFiber X).obj E.bundle ⟶ (genericFiber X).obj F.bundle) (hf) :
    WithRationalHom.fiberMap (WithRationalHom.homMk f hf) = f :=
  ObjectProperty.hom_ext _ (FrobeniusModuleCat.homMk_hom_f _ _)

/-- The underlying `k(X)`-linear map of `(WithRationalHom.homMk f hf).hom.hom.hom` is `f.hom`. -/
@[simp]
theorem WithRationalHom.homMk_hom_hom_hom_f {E F : WithRationalHom σ}
    (f : (genericFiber X).obj E.bundle ⟶ (genericFiber X).obj F.bundle) (hf) :
    (WithRationalHom.homMk f hf).hom.hom.hom.f = f.hom :=
  FrobeniusModuleCat.homMk_hom_f _ _

/-- A rational horizontal morphism satisfies `(σ^* f) ∘ A_E = A_F ∘ f` on generic fibers. -/
@[reassoc]
theorem WithRationalHom.comm {E F : WithRationalHom σ} (f : E ⟶ F) :
    E.connectionIso.hom.hom ≫ pullbackGenericMap σ.hom (WithRationalHom.fiberMap f) =
      (WithRationalHom.fiberMap f).hom ≫ F.connectionIso.hom.hom :=
  (comm_iff_linearization_comm E F (WithRationalHom.fiberMap f)).mpr f.hom.hom.hom.h

/-- A horizontal isomorphism of generic fibers defines an isomorphism in the category of
rational horizontal morphisms. -/
def WithRationalHom.isoMk {E F : WithRationalHom σ}
    (e : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj F.bundle)
    (h : E.connectionIso.hom.hom ≫ pullbackGenericMap σ.hom e.hom =
      e.hom.hom ≫ F.connectionIso.hom.hom) : E ≅ F :=
  InducedCategory.isoMk <| (FrobeniusModuleCat.isFiniteProjective _).isoMk <|
    FrobeniusModuleCat.isoMk ((finiteProjectiveModules X.functionField).ι.mapIso e)
      ((comm_iff_linearization_comm E F e.hom).mp h)

/-- The forward generic-fiber map of a rational isomorphism built from `e` is `e.hom`. -/
@[simp]
theorem WithRationalHom.fiberMap_isoMk_hom {E F : WithRationalHom σ}
    (e : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj F.bundle) (h) :
    WithRationalHom.fiberMap (WithRationalHom.isoMk e h).hom = e.hom := by
  apply ObjectProperty.hom_ext
  simp [WithRationalHom.isoMk]

/-- The inverse generic-fiber map of a rational isomorphism built from `e` is `e.inv`. -/
@[simp]
theorem WithRationalHom.fiberMap_isoMk_inv {E F : WithRationalHom σ}
    (e : (genericFiber X).obj E.bundle ≅ (genericFiber X).obj F.bundle) (h) :
    WithRationalHom.fiberMap (WithRationalHom.isoMk e h).inv = e.inv := by
  apply ObjectProperty.hom_ext
  simp [WithRationalHom.isoMk]

variable (σ) in
/-- Every regular horizontal morphism gives a rational horizontal morphism by passing to the
generic fiber. -/
-- Exposed so that `(toWithRationalHom σ).obj E` reduces to `E` in dependent morphism types.
@[expose]
def toWithRationalHom : RationalDifferenceConnection σ ⥤ WithRationalHom σ where
  obj E := E
  map f :=
    WithRationalHom.homMk ((genericFiber X).map f.hom.hom) <| by
      rw [pullbackGenericMap_map]
      exact congrArg (fun x ↦ x.hom) (Inserter.comm f.hom).symm
  map_id _ :=
    InducedCategory.hom_ext <| ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by simp
  map_comp _ _ :=
    InducedCategory.hom_ext <| ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by simp

/-- On objects, `toWithRationalHom` preserves the underlying rational difference connection. -/
@[simp]
theorem toWithRationalHom_obj (E : RationalDifferenceConnection σ) :
    (toWithRationalHom σ).obj E = E :=
  (rfl)

/-- A regular horizontal morphism becomes the rational horizontal morphism given by its
generic-fiber map. -/
@[simp]
theorem toWithRationalHom_map_fiberMap {E F : RationalDifferenceConnection σ} (f : E ⟶ F) :
    WithRationalHom.fiberMap ((toWithRationalHom σ).map f) = (genericFiber X).map f.hom.hom := by
  dsimp only [toWithRationalHom]
  exact WithRationalHom.fiberMap_homMk (E := E) (F := F) _ _

/-- The inclusion of regular horizontal morphisms into rational horizontal morphisms is faithful,
since the generic-fiber functor is faithful on finite locally free sheaves. -/
instance : (toWithRationalHom σ).Faithful where
  map_injective {E F a₁ a₂} h := ObjectProperty.hom_ext _ <| Inserter.hom_ext <|
    (genericFiber X).map_injective <| by
      rw [← toWithRationalHom_map_fiberMap, ← toWithRationalHom_map_fiberMap, h]

/-- A bundle map realizing a rational horizontal map respects the connection. -/
theorem comm_of_genericFiber_map_eq {E F : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F)
    {ψ : E.bundle ⟶ F.bundle} (hψ : (genericFiber X).map ψ = WithRationalHom.fiberMap f) :
    (genericFiber X).map ψ ≫ F.connectionIso.hom =
      E.connectionIso.hom ≫
        (genericFiber X).map ((FiniteLocallyFreeSheaf.pullback σ.hom).map ψ) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  rw [← pullbackGenericMap_map σ.hom ψ, hψ]
  exact (WithRationalHom.comm f).symm

/-- The generic-fiber isomorphism induced by a rational isomorphism. -/
def WithRationalHom.fiberIso {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (genericFiber X).obj E.bundle ≅ (genericFiber X).obj F.bundle :=
  (genericFiberFunctor σ ⋙
    FrobeniusModuleCat.forgetFiniteProjective σ.hom.functionFieldMap.hom).mapIso e

/-- The hom component is the corresponding map on generic fibers. -/
@[simp] theorem WithRationalHom.fiberIso_hom {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (WithRationalHom.fiberIso e).hom = WithRationalHom.fiberMap e.hom := (rfl)

/-- The inv component is the corresponding map on generic fibers. -/
@[simp] theorem WithRationalHom.fiberIso_inv {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (WithRationalHom.fiberIso e).inv = WithRationalHom.fiberMap e.inv := (rfl)

@[simp] theorem WithRationalHom.fiberIso_refl (E : RationalDifferenceConnection σ) :
    WithRationalHom.fiberIso (Iso.refl ((toWithRationalHom σ).obj E)) = Iso.refl _ := by
  unfold WithRationalHom.fiberIso
  apply Functor.mapIso_refl

@[simp] theorem WithRationalHom.fiberIso_symm {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    WithRationalHom.fiberIso e.symm = (WithRationalHom.fiberIso e).symm := by
  unfold WithRationalHom.fiberIso
  apply Functor.mapIso_symm

@[simp] theorem WithRationalHom.fiberIso_trans {E F G : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F)
    (d : (toWithRationalHom σ).obj F ≅ (toWithRationalHom σ).obj G) :
    WithRationalHom.fiberIso (e ≪≫ d) =
      WithRationalHom.fiberIso e ≪≫ WithRationalHom.fiberIso d := by
  unfold WithRationalHom.fiberIso
  apply Functor.mapIso_trans

/-- Test a rationalized morphism on its generic fiber. -/
theorem toWithRationalHom_map_eq_iff {E F : RationalDifferenceConnection σ}
    (φ : E ⟶ F) (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F) :
    (toWithRationalHom σ).map φ = f ↔
      (genericFiber X).map φ.hom.hom = WithRationalHom.fiberMap f := by
  constructor
  · rintro rfl
    exact (toWithRationalHom_map_fiberMap φ).symm
  · intro h
    apply WithRationalHom.hom_ext
    rwa [toWithRationalHom_map_fiberMap]

/-- A rational horizontal morphism extends uniquely precisely when its generic-fiber map
extends uniquely to a bundle morphism. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_existsUnique_genericFiber_map_eq
    {E F : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F) :
    (∃! φ : E ⟶ F, (toWithRationalHom σ).map φ = f) ↔
      ∃! ψ : E.bundle ⟶ F.bundle, (genericFiber X).map ψ = WithRationalHom.fiberMap f := by
  rw [(toWithRationalHom σ).map_injective.existsUnique_iff_exists]
  refine Iff.trans ?_ ((genericFiber X).map_injective
    (X := E.bundle) (Y := F.bundle)).existsUnique_iff_exists.symm
  constructor
  · rintro ⟨φ, hφ⟩
    have h := (toWithRationalHom_map_eq_iff φ f).mp hφ
    exact ⟨φ.hom.hom, h⟩
  rintro ⟨ψ, hψ⟩
  let φ : E ⟶ F := homMk ψ (comm_of_genericFiber_map_eq (E := E) (F := F) f hψ)
  have hmap : (toWithRationalHom σ).map φ = f := by
    rw [toWithRationalHom_map_eq_iff, show φ.hom.hom = ψ from homMk_hom_hom _ _]
    exact hψ
  exact ⟨φ, hmap⟩

/-- A rational horizontal isomorphism extends uniquely precisely when its generic-fiber
isomorphism extends uniquely to a bundle isomorphism. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_existsUnique_genericFiber_mapIso_eq
    {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (∃! φ : E ≅ F, (toWithRationalHom σ).mapIso φ = e) ↔
      ∃! ψ : E.bundle ≅ F.bundle, (genericFiber X).mapIso ψ = WithRationalHom.fiberIso e := by
  rw [(toWithRationalHom σ).mapIso_injective.existsUnique_iff_exists,
    (genericFiber X).mapIso_injective.existsUnique_iff_exists]
  constructor
  · rintro ⟨φ, hφ⟩
    have he := congrArg Iso.hom hφ
    rw [Functor.mapIso_hom, toWithRationalHom_map_eq_iff] at he
    have h : (genericFiber X).mapIso ((forgetBundle σ).mapIso φ) = WithRationalHom.fiberIso e := by
      apply Iso.ext
      rw [Functor.mapIso_hom, Functor.mapIso_hom, forgetBundle_map, WithRationalHom.fiberIso_hom]
      exact he
    exact ⟨_, h⟩
  rintro ⟨ψ, hψ⟩
  have h1 := (congrArg Iso.hom hψ).trans (WithRationalHom.fiberIso_hom e)
  let φ : E ≅ F := isoMk ψ (comm_of_genericFiber_map_eq (E := E) (F := F) e.hom h1)
  have hφ : (toWithRationalHom σ).mapIso φ = e := Iso.ext <| WithRationalHom.hom_ext <| by
    rw [Functor.mapIso_hom]
    rw [toWithRationalHom_map_fiberMap, isoMk_hom_hom_hom]; exact h1
  exact ⟨φ, hφ⟩

end WithRationalHom

section Model

variable (B : FiniteLocallyFreeSheaf X) (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom)
    (e : ((genericFiber X).obj B).obj ≅ M.carrier)

/-- Realize a difference module on a bundle with a prescribed generic fiber identification. -/
-- Expose the bundle projection in dependent statements about the model.
@[expose]
def ofGenericFiberIso : RationalDifferenceConnection σ :=
  mk B <| (finiteProjectiveModules X.functionField).isoMk <|
    e ≪≫ M.linearization.symm ≪≫
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).mapIso e.symm ≪≫
        genericFiberPullbackIso σ.hom B

@[simp] theorem ofGenericFiberIso_bundle : (ofGenericFiberIso B M e).bundle = B := rfl

/-- The connection arrow on a bundle model transports the inverse linearization through
the chosen identification of the generic fiber. -/
theorem ofGenericFiberIso_connectionIso_hom_hom :
    (ofGenericFiberIso B M e).connectionIso.hom.hom =
      e.hom ≫ M.linearization.inv ≫
        (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map e.inv ≫
          (genericFiberPullbackIso σ.hom B).hom := by
  simp only [ofGenericFiberIso, mk_connectionIso, ObjectProperty.isoMk_hom,
    ObjectProperty.homMk_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  -- The model has underlying bundle B, so the two pullbacks coincide definitionally.
  rfl

/-- Transport the linearization of the difference module to the prescribed bundle. -/
@[simp] theorem ofGenericFiberIso_genericLinearization_hom :
    (ofGenericFiberIso B M e).genericLinearization.hom =
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map e.hom ≫ M.linearization.hom ≫
        e.inv := by
  let c : ((genericFiber X).obj B).obj ≅
      ((genericFiber X).obj ((FiniteLocallyFreeSheaf.pullback σ.hom).obj B)).obj :=
    (finiteProjectiveModules X.functionField).ι.mapIso (ofGenericFiberIso B M e).connectionIso
  let p := genericFiberPullbackIso σ.hom B
  let d := (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).mapIso e
  have hc : c.hom = e.hom ≫ M.linearization.inv ≫ d.inv ≫ p.hom :=
    ofGenericFiberIso_connectionIso_hom_hom B M e
  -- The linearization first uses the pullback comparison p and then the inverse
  -- of the connection c after forgetting finite projectivity.
  change p.hom ≫ c.inv = d.hom ≫ M.linearization.hom ≫ e.inv
  rw [Iso.comp_inv_eq, hc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The isomorphism of difference modules from the generic fiber of `ofGenericFiberIso B M e`
to `M` with underlying linear isomorphism `e`. -/
def toFrobeniusModuleOfGenericFiberIso :
    (ofGenericFiberIso B M e).toFrobeniusModule.obj ≅ M :=
  FrobeniusModuleCat.isoMk e <| ((Iso.eq_comp_inv e).mp <|
    (ofGenericFiberIso_genericLinearization_hom B M e).trans (Category.assoc _ _ _).symm).symm

@[simp] theorem toFrobeniusModuleOfGenericFiberIso_hom_hom_f :
    (toFrobeniusModuleOfGenericFiberIso B M e).hom.hom.f = e.hom := by
  unfold toFrobeniusModuleOfGenericFiberIso
  exact FrobeniusModuleCat.isoMk_hom_hom_f _ _

@[simp] theorem toFrobeniusModuleOfGenericFiberIso_inv_hom_f :
    (toFrobeniusModuleOfGenericFiberIso B M e).inv.hom.f = e.inv := by
  unfold toFrobeniusModuleOfGenericFiberIso
  exact FrobeniusModuleCat.isoMk_inv_hom_f _ _

end Model

section Equivalence

variable (σ) in
/-- Realize a difference module `M` over `(k(X), σ_K)` equipped with a finite `k(X)`-basis `b`
as a rational difference connection on the trivial bundle `𝒪_X^I`. -/
-- Exposed so that statements about its connection isomorphism are typed by the trivial bundle.
@[expose]
def ofBasis (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom) {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M.carrier) : RationalDifferenceConnection σ :=
  ofGenericFiberIso (FiniteLocallyFreeSheaf.free X I) M (genericFiberFreeIsoOfBasis b)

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
        (genericFiberPullbackIso σ.hom (FiniteLocallyFreeSheaf.free X I)).hom := by
  exact ofGenericFiberIso_connectionIso_hom_hom _ M (genericFiberFreeIsoOfBasis b)

/-- The generic linearization of `ofBasis σ M b` is `M.linearization`, transported along the
identification of the generic fiber of `𝒪_X^I` with `M` given by `b`. -/
@[simp]
theorem ofBasis_genericLinearization_hom (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom)
    {I : Type u} [Finite I] (b : Module.Basis I X.functionField M.carrier) :
    (ofBasis σ M b).genericLinearization.hom =
      (ModuleCat.extendScalars σ.hom.functionFieldMap.hom).map
          (genericFiberFreeIsoOfBasis b).hom ≫
        M.linearization.hom ≫ (genericFiberFreeIsoOfBasis b).inv :=
  ofGenericFiberIso_genericLinearization_hom _ M (genericFiberFreeIsoOfBasis b)

variable (σ) in
/-- The generic fiber of `ofBasis σ M b` is canonically isomorphic to `M` as a difference
module over `(k(X), σ_K)`. -/
def toFrobeniusModuleOfBasisIso (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom)
    {I : Type u} [Finite I] (b : Module.Basis I X.functionField M.carrier) :
    (ofBasis σ M b).toFrobeniusModule.obj ≅ M :=
  toFrobeniusModuleOfGenericFiberIso _ M (genericFiberFreeIsoOfBasis b)

/-- The forward `k(X)`-linear map of `toFrobeniusModuleOfBasisIso` is the basis identification
`(genericFiberFreeIsoOfBasis b).hom`. -/
@[simp]
theorem toFrobeniusModuleOfBasisIso_hom_hom_f
    (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom) {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M.carrier) :
    (toFrobeniusModuleOfBasisIso σ M b).hom.hom.f = (genericFiberFreeIsoOfBasis b).hom := by
  exact toFrobeniusModuleOfGenericFiberIso_hom_hom_f _ _ _

/-- The inverse `k(X)`-linear map of `toFrobeniusModuleOfBasisIso` is the basis identification
`(genericFiberFreeIsoOfBasis b).inv`. -/
@[simp]
theorem toFrobeniusModuleOfBasisIso_inv_hom_f
    (M : FrobeniusModuleCat σ.hom.functionFieldMap.hom) {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField M.carrier) :
    (toFrobeniusModuleOfBasisIso σ M b).inv.hom.f = (genericFiberFreeIsoOfBasis b).inv := by
  exact toFrobeniusModuleOfGenericFiberIso_inv_hom_f _ _ _

variable (σ) in
/-- Realize a finite-dimensional difference module over `(k(X), σ_K)` on a trivial vector bundle
using a chosen finite basis. -/
-- Exposed so that `ofFrobeniusModuleCounitIso` and `genericFiberEquivalence` statements reduce
-- `(ofFrobeniusModule σ M).bundle` to the trivial bundle.
@[expose]
def ofFrobeniusModule
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    WithRationalHom σ :=
  haveI : Module.Finite X.functionField M.obj.carrier :=
    (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property).1
  ofBasis σ M.obj ((Module.finBasis X.functionField M.obj.carrier).reindex Equiv.ulift.symm)

/-- The rational difference connection realizing `M` is the trivial-bundle realization along the
chosen basis `Module.finBasis`. -/
theorem ofFrobeniusModule_eq
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    haveI : Module.Finite X.functionField M.obj.carrier :=
      (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property).1
    ofFrobeniusModule σ M =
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

/-- The forward `k(X)`-linear map of `ofFrobeniusModuleCounitIso` is the chosen-basis
identification `(genericFiberFreeIsoOfBasis _).hom`. -/
@[simp]
theorem ofFrobeniusModuleCounitIso_hom_hom_hom_f
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    haveI : Module.Finite X.functionField M.obj.carrier :=
      (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property).1
    (ofFrobeniusModuleCounitIso σ M).hom.hom.hom.f =
      (genericFiberFreeIsoOfBasis
        ((Module.finBasis X.functionField M.obj.carrier).reindex Equiv.ulift.symm)).hom := by
  dsimp only [ofFrobeniusModuleCounitIso, genericFiberFunctor, ofFrobeniusModule,
    inducedFunctor_obj]
  rw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  exact toFrobeniusModuleOfBasisIso_hom_hom_f _ _

/-- The inverse `k(X)`-linear map of `ofFrobeniusModuleCounitIso` is the chosen-basis
identification `(genericFiberFreeIsoOfBasis _).inv`. -/
@[simp]
theorem ofFrobeniusModuleCounitIso_inv_hom_hom_f
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    haveI : Module.Finite X.functionField M.obj.carrier :=
      (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property).1
    (ofFrobeniusModuleCounitIso σ M).inv.hom.hom.f =
      (genericFiberFreeIsoOfBasis
        ((Module.finBasis X.functionField M.obj.carrier).reindex Equiv.ulift.symm)).inv := by
  dsimp only [ofFrobeniusModuleCounitIso, genericFiberFunctor, ofFrobeniusModule,
    inducedFunctor_obj]
  rw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]
  exact toFrobeniusModuleOfBasisIso_inv_hom_f _ _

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
      map_id _ := (genericFiberFunctor σ).map_injective <| by
        rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id,
          Category.id_comp, Iso.hom_inv_id]
      map_comp _ _ := (genericFiberFunctor σ).map_injective <| by
        rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]
        simp }
  let counitIso : inv ⋙ genericFiberFunctor σ ≅ 𝟭 _ :=
    NatIso.ofComponents ε fun _ ↦ by
      simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map, inv,
        Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let unitIso : 𝟭 _ ≅ genericFiberFunctor σ ⋙ inv :=
    NatIso.ofComponents
      (fun E ↦
        (genericFiberFunctor σ).preimageIso (counitIso.symm.app ((genericFiberFunctor σ).obj E)))
      fun f ↦ (genericFiberFunctor σ).map_injective <| by
        simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
          Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
        exact counitIso.inv.naturality ((genericFiberFunctor σ).map f)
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
@[simp]
theorem genericFiberEquivalence_counitIso_app
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    (genericFiberEquivalence σ).counitIso.app M = ofFrobeniusModuleCounitIso σ M :=
  (rfl)

/-- On morphisms, the underlying difference-module map of
`(genericFiberEquivalence σ).inverse.map f` conjugates `f` by the counit basis isomorphisms. -/
@[simp]
theorem genericFiberEquivalence_inverse_map_hom
    {M N : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory}
    (f : M ⟶ N) :
    ((genericFiberEquivalence σ).inverse.map f).hom =
      (ofFrobeniusModuleCounitIso σ M).hom ≫ f ≫ (ofFrobeniusModuleCounitIso σ N).inv := by
  dsimp only [genericFiberEquivalence]
  exact (genericFiberFunctor σ).map_preimage _

/-- The quasi-inverse of `genericFiberEquivalence` realizes a difference module `M` on a trivial
bundle of rank `dim M`. -/
theorem genericFiberEquivalence_inverse_obj_bundle
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom.functionFieldMap.hom).FullSubcategory) :
    ((genericFiberEquivalence σ).inverse.obj M).bundle =
      FiniteLocallyFreeSheaf.free X
        (ULift.{u} (Fin (Module.finrank X.functionField M.obj.carrier))) := by
  rw [genericFiberEquivalence_inverse_obj, ofFrobeniusModule_eq, ofBasis_bundle]

end Equivalence

end RationalDifferenceConnection

end

end TauCeti.AlgebraicGeometry
