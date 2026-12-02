/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.Geometry.Manifold.Category.MfldCat.OfModel
public import TauCeti.Geometry.Diffeology.Functional
public import TauCeti.Geometry.Diffeology.Manifold
import Mathlib.CategoryTheory.Elementwise

/-!
# The Cartesian closed category of diffeological spaces

`TauCeti.DiffCat` bundles diffeological spaces, with bundled smooth maps
`TauCeti.Diffeology.DSmoothMap` as morphisms. The product diffeology on `X × Y` and the one-point
space are its chosen finite products, and the functional diffeology on `DSmoothMap X Y` is its
internal hom, so `DiffCat` is Cartesian closed.

The categorical structure replaces bundled operations on smooth maps: the projections and
pairing of products are `CartesianMonoidalCategory.fst`, `CartesianMonoidalCategory.snd` and
`CartesianMonoidalCategory.lift`; currying and uncurrying are `MonoidalClosed.curry` and
`MonoidalClosed.uncurry`; evaluation is `ihom.ev`; postcomposition is `(ihom X).map`,
precomposition is `MonoidalClosed.pre`, and composition of mapping spaces is
`MonoidalClosed.comp`. Currying as an isomorphism of mapping spaces is
`MonoidalClosed.ihomCurryIso`, whose underlying diffeomorphism is obtained with
`CategoryTheory.Iso.toDSmoothEquiv`.

Finite-dimensional boundaryless smooth manifolds modelled on `E`, with their manifold
diffeologies, form a full subcategory: the functor `TauCeti.DiffCat.ofMfld E` from Mathlib's
`ModelWithCorners.MfldCat 𝓘(ℝ, E) ∞` is fully faithful, which is the categorical form of
`TauCeti.dSmooth_iff_contMDiff`.

## Main definitions and results

* `TauCeti.DiffCat`: the bundled category, with object constructor `of`.
* `TauCeti.DiffCat.Hom.hom` and `TauCeti.DiffCat.ofHom`: conversions between categorical
  morphisms and bundled smooth maps, with `hom_id`, `hom_comp`, `hom_ofHom`, `ofHom_hom`,
  `ofHom_id`, `ofHom_comp` and `hom_ext`.
* `TauCeti.Diffeology.DSmoothEquiv.toDiffCatIso` and `CategoryTheory.Iso.toDSmoothEquiv`:
  conversion between diffeomorphisms and categorical isomorphisms.
* `TauCeti.DiffCat.isLimitProdFan`: the product diffeology is a categorical product.
* `TauCeti.DiffCat.instCartesianMonoidalCategory`: the chosen finite products.
* `TauCeti.DiffCat.instMonoidalClosed`: Cartesian closedness, with internal hom
  `TauCeti.DiffCat.ihomFunctor`.
* `TauCeti.DiffCat.ofMfld` and `TauCeti.DiffCat.fullyFaithfulOfMfld`: the fully faithful
  embedding of finite-dimensional boundaryless manifolds.

## References

* P. Iglesias-Zemmour, *Diffeology*, Mathematical Surveys and Monographs **185**, American
  Mathematical Society (2013), §1.55–1.60 for products, functional diffeologies and Cartesian
  closedness.
* Mathlib's `Mathlib.Topology.Category.TopCat.Basic`, for the concrete-category construction.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open TauCeti.Diffeology Diffeology

universe u

namespace TauCeti

/-- Diffeological spaces. -/
structure DiffCat where
  /-- Bundle a diffeological space. Use `DiffCat.of` instead. -/
  mk ::
  /-- The underlying type. -/
  carrier : Type u
  /-- The diffeology. -/
  [str : DiffeologicalSpace carrier]

attribute [instance] DiffCat.str

instance : CoeSort DiffCat.{u} (Type u) :=
  ⟨DiffCat.carrier⟩

attribute [coe] DiffCat.carrier

namespace DiffCat

/-- Bundle a diffeological space. -/
abbrev of (X : Type u) [DiffeologicalSpace X] : DiffCat.{u} :=
  ⟨X⟩

/-- A bundled smooth map between diffeological spaces. -/
@[ext]
structure Hom (X Y : DiffCat.{u}) where
  /-- The underlying bundled smooth map. Use `Hom.hom` to access it. -/
  hom' : DSmoothMap X Y

instance : Category DiffCat.{u} where
  Hom X Y := Hom X Y
  id _ := ⟨DSmoothMap.id⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory DiffCat.{u} (fun X Y ↦ DSmoothMap X Y) where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply := DSmoothMap.id_apply
  comp_apply f g := DSmoothMap.comp_apply g.hom' f.hom'

variable {X Y Z : DiffCat.{u}}

/-- The bundled smooth map underlying a categorical morphism. -/
abbrev Hom.hom (f : X ⟶ Y) : DSmoothMap X Y :=
  ConcreteCategory.hom f

/-- Regard a bundled smooth map as a categorical morphism. -/
abbrev ofHom (f : DSmoothMap X Y) : X ⟶ Y :=
  ConcreteCategory.ofHom f

/-- The underlying map of the identity is the identity smooth map. -/
@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = DSmoothMap.id :=
  rfl

/-- The underlying map of a composite is the composite of the underlying maps. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Constructing a categorical morphism preserves its underlying smooth map. -/
@[simp]
theorem hom_ofHom (f : DSmoothMap X Y) : (ofHom f).hom = f :=
  rfl

/-- A categorical morphism is recovered from its underlying smooth map. -/
@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f :=
  rfl

/-- Converting the identity smooth map gives the identity morphism. -/
@[simp]
theorem ofHom_id : ofHom (DSmoothMap.id : DSmoothMap X X) = 𝟙 X :=
  rfl

/-- Converting a composite smooth map gives the composite morphism. -/
@[simp]
theorem ofHom_comp (f : DSmoothMap X Y) (g : DSmoothMap Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

/-- Morphisms are equal if their underlying smooth maps agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  ConcreteCategory.ext h

end DiffCat

end TauCeti

namespace TauCeti.Diffeology.DSmoothEquiv

variable {X Y : Type u} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- A diffeomorphism gives an isomorphism of the associated objects of `DiffCat`. -/
def toDiffCatIso (e : DSmoothEquiv X Y) : DiffCat.of X ≅ DiffCat.of Y where
  hom := DiffCat.ofHom e.toDSmoothMap
  inv := DiffCat.ofHom e.symm.toDSmoothMap
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

/-- The forward map of the isomorphism of a diffeomorphism is the diffeomorphism. -/
@[simp]
theorem toDiffCatIso_hom_hom (e : DSmoothEquiv X Y) : e.toDiffCatIso.hom.hom = e.toDSmoothMap :=
  DiffCat.hom_ofHom _

/-- The inverse map of the isomorphism of a diffeomorphism is the inverse diffeomorphism. -/
@[simp]
theorem toDiffCatIso_inv_hom (e : DSmoothEquiv X Y) :
    e.toDiffCatIso.inv.hom = e.symm.toDSmoothMap :=
  DiffCat.hom_ofHom _

end TauCeti.Diffeology.DSmoothEquiv

namespace CategoryTheory.Iso

variable {X Y : TauCeti.DiffCat.{u}}

/-- An isomorphism in `DiffCat` gives a diffeomorphism of the underlying spaces. -/
def toDSmoothEquiv (e : X ≅ Y) : DSmoothEquiv X Y :=
  DSmoothEquiv.ofDSmoothMap e.hom.hom e.inv.hom
    (by rw [← TauCeti.DiffCat.hom_comp, e.hom_inv_id, TauCeti.DiffCat.hom_id])
    (by rw [← TauCeti.DiffCat.hom_comp, e.inv_hom_id, TauCeti.DiffCat.hom_id])

/-- The diffeomorphism of an isomorphism applies its forward map. -/
@[simp]
theorem toDSmoothEquiv_apply (e : X ≅ Y) (x : X) : e.toDSmoothEquiv x = e.hom.hom x := by
  simp [toDSmoothEquiv]

/-- The inverse of the diffeomorphism of an isomorphism applies its inverse map. -/
@[simp]
theorem toDSmoothEquiv_symm_apply (e : X ≅ Y) (y : Y) :
    e.toDSmoothEquiv.symm y = e.inv.hom y := by
  simp [toDSmoothEquiv]

/-- Converting a diffeomorphism to an isomorphism and back recovers it. -/
@[simp]
theorem _root_.TauCeti.Diffeology.DSmoothEquiv.toDiffCatIso_toDSmoothEquiv {X Y : Type u}
    [DiffeologicalSpace X] [DiffeologicalSpace Y] (e : DSmoothEquiv X Y) :
    e.toDiffCatIso.toDSmoothEquiv = e :=
  DSmoothEquiv.ext fun x ↦ (toDSmoothEquiv_apply e.toDiffCatIso x).trans (by simp)

/-- Converting an isomorphism to a diffeomorphism and back recovers it. -/
@[simp]
theorem toDSmoothEquiv_toDiffCatIso (e : X ≅ Y) : e.toDSmoothEquiv.toDiffCatIso = e :=
  Iso.ext (TauCeti.DiffCat.hom_ext (DSmoothMap.ext fun _ ↦ by simp))

end CategoryTheory.Iso

namespace TauCeti.DiffCat

/-! ### Finite products -/

/-- The product diffeology on `X × Y`, as a binary fan. -/
@[expose]
def prodFan (X Y : DiffCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := of (X × Y)) (ofHom ⟨Prod.fst, dSmooth_fst⟩) (ofHom ⟨Prod.snd, dSmooth_snd⟩)

/-- The product diffeology is a categorical product: a map into `X × Y` is smooth exactly when
both components are (`TauCeti.Diffeology.dSmooth_prodMk_iff`). -/
@[expose]
def isLimitProdFan (X Y : DiffCat.{u}) : IsLimit (prodFan X Y) :=
  BinaryFan.isLimitMk (fun s ↦ ofHom ⟨fun z ↦ (s.fst.hom z, s.snd.hom z),
      s.fst.hom.dSmooth.prodMk s.snd.hom.dSmooth⟩)
    (fun _ ↦ by ext; simp) (fun _ ↦ by ext; simp) fun s m h₁ h₂ ↦ by
      ext z
      · simpa using ConcreteCategory.congr_hom h₁ z
      · simpa using ConcreteCategory.congr_hom h₂ z

/-- The one-point space is terminal. -/
def isTerminalPUnit : IsTerminal (of PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun _ ↦ ofHom (DSmoothMap.const PUnit.unit)) fun _ _ ↦ by ext

/-- The chosen finite products of `DiffCat`: the product diffeology and the one-point space. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory DiffCat.{u} :=
  .ofChosenFiniteProducts ⟨_, isTerminalPUnit⟩ fun X Y ↦ ⟨_, isLimitProdFan X Y⟩

variable {W X Y Z : DiffCat.{u}}

/-- The first projection is `Prod.fst`. -/
@[simp]
theorem fst_hom_apply (p : X × Y) : (fst X Y).hom p = p.1 :=
  rfl

/-- The second projection is `Prod.snd`. -/
@[simp]
theorem snd_hom_apply (p : X × Y) : (snd X Y).hom p = p.2 :=
  rfl

/-- The pairing of two morphisms is the pairing of the underlying maps. -/
@[simp]
theorem lift_hom_apply (f : W ⟶ X) (g : W ⟶ Y) (w : W) :
    (lift f g).hom w = (f.hom w, g.hom w) :=
  Prod.ext (α := X) (β := Y)
    ((fst_hom_apply _).symm.trans <| (ConcreteCategory.comp_apply _ _ _).symm.trans <|
      ConcreteCategory.congr_hom (lift_fst f g) w)
    ((snd_hom_apply _).symm.trans <| (ConcreteCategory.comp_apply _ _ _).symm.trans <|
      ConcreteCategory.congr_hom (lift_snd f g) w)

/-- Whiskering on the left by `X` applies the morphism to the second component. -/
@[simp]
theorem whiskerLeft_hom_apply (f : Y ⟶ Z) (p : X × Y) : (X ◁ f).hom p = (p.1, f.hom p.2) :=
  Prod.ext (α := X) (β := Z)
    ((fst_hom_apply _).symm.trans <| (ConcreteCategory.comp_apply _ _ _).symm.trans <|
      ConcreteCategory.congr_hom (whiskerLeft_fst X f) p)
    ((snd_hom_apply _).symm.trans <| (ConcreteCategory.comp_apply _ _ _).symm.trans <|
      ConcreteCategory.congr_hom (whiskerLeft_snd X f) p)

/-! ### Cartesian closedness -/

/-- The internal hom `X ⟹ -`: the functional diffeology on `DSmoothMap X Y`, with
postcomposition. -/
@[expose, simps]
def ihomFunctor (X : DiffCat.{u}) : DiffCat.{u} ⥤ DiffCat.{u} where
  obj Y := of (DSmoothMap X Y)
  map g := ofHom ⟨g.hom.comp, (dSmooth_const (y := g.hom)).comp_dSmoothMap dSmooth_id⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- Currying `X ⊗ Y ⟶ Z` into `Y ⟶ X ⟹ Z`: the exponential law
`TauCeti.Diffeology.DSmoothMap.dSmooth_iff`. -/
@[expose]
def curryHomEquiv (X Y Z : DiffCat.{u}) : (X ⊗ Y ⟶ Z) ≃ (Y ⟶ of (DSmoothMap X Z)) where
  toFun f := ofHom ⟨fun y ↦ ⟨fun x ↦ f.hom (x, y), f.hom.dSmooth.comp
      (dSmooth_id.prodMk (dSmooth_const (y := y)))⟩,
    DSmoothMap.dSmooth_iff.mpr (f.hom.dSmooth.comp dSmooth_swap)⟩
  invFun g := ofHom ⟨fun p ↦ g.hom p.2 p.1,
    (DSmoothMap.dSmooth_iff.mp g.hom.dSmooth).comp dSmooth_swap⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- The curried family evaluates the uncurried map. -/
@[simp]
theorem curryHomEquiv_apply_hom_apply_apply (f : X ⊗ Y ⟶ Z) (y : Y) (x : X) :
    (curryHomEquiv X Y Z f).hom y x = f.hom (x, y) :=
  rfl

/-- The uncurried map evaluates the curried family. -/
@[simp]
theorem curryHomEquiv_symm_apply_hom_apply (g : Y ⟶ of (DSmoothMap X Z)) (x : X) (y : Y) :
    ((curryHomEquiv X Y Z).symm g).hom (x, y) = g.hom y x :=
  rfl

/-- `DiffCat` is Cartesian closed, with internal hom the functional diffeology. -/
instance instMonoidalClosed : MonoidalClosed DiffCat.{u} where
  closed X := ⟨ihomFunctor X, Adjunction.mkOfHomEquiv
    { homEquiv := curryHomEquiv X
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }⟩

/-- Postcomposition `(ihom X).map g` composes with `g`. -/
@[simp]
theorem ihom_map_hom_apply (g : Y ⟶ Z) (f : DSmoothMap X Y) :
    ((ihom X).map g).hom f = g.hom.comp f :=
  rfl

/-- Currying is `TauCeti.DiffCat.curryHomEquiv`. -/
theorem curry_eq_curryHomEquiv (f : X ⊗ Y ⟶ Z) : curry f = curryHomEquiv X Y Z f :=
  rfl

/-- Uncurrying is the inverse of `TauCeti.DiffCat.curryHomEquiv`. -/
theorem uncurry_eq_curryHomEquiv_symm (g : Y ⟶ (ihom X).obj Z) :
    uncurry g = (curryHomEquiv X Y Z).symm g :=
  rfl

/-- Evaluation `ihom.ev` evaluates. -/
@[simp]
theorem ihom_ev_app_hom_apply (x : X) (f : DSmoothMap X Y) :
    Hom.hom (X := X ⊗ (ihom X).obj Y) (Y := Y) ((ihom.ev X).app Y) (x, f) = f x := by
  rw [← uncurry_id_eq_ev, uncurry_eq_curryHomEquiv_symm]
  exact curryHomEquiv_symm_apply_hom_apply (𝟙 (of (DSmoothMap X Y))) x f

/-- Precomposition `MonoidalClosed.pre f` composes with `f`. -/
@[simp]
theorem pre_app_hom_apply (f : W ⟶ X) (g : DSmoothMap X Y) :
    ((pre f).app Y).hom g = g.comp f.hom :=
  rfl

/-! ### Manifolds -/

open scoped ContDiff Manifold

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth map of manifolds is diffeologically smooth for the manifold diffeologies. -/
def mfldHom {M N : ModelWithCorners.MfldCat.{u} 𝓘(ℝ, E) ∞} (f : M ⟶ N) :
    letI := manifoldDiffeology E M; letI := manifoldDiffeology E N
    DSmoothMap M N :=
  letI := manifoldDiffeology E M; letI := manifoldDiffeology E N
  ⟨f.hom, f.hom.contMDiff.dSmooth⟩

/-- Finite-dimensional boundaryless smooth manifolds modelled on `E`, with their manifold
diffeologies. -/
def ofMfld : ModelWithCorners.MfldCat.{u} 𝓘(ℝ, E) ∞ ⥤ DiffCat.{u} where
  obj M := @of M (manifoldDiffeology E M)
  map f := ⟨mfldHom E f⟩

/-- Manifolds form a full subcategory of diffeological spaces: diffeological smoothness between
manifold diffeologies is manifold smoothness (`TauCeti.dSmooth_iff_contMDiff`). -/
def fullyFaithfulOfMfld : (ofMfld.{u} E).FullyFaithful where
  preimage {M N} f :=
    letI := manifoldDiffeology E M; letI := manifoldDiffeology E N
    have hf : DSmooth (fun x : M ↦ id (α := N) (f.hom x)) := f.hom.dSmooth
    ModelWithCorners.MfldCat.ofHom ⟨fun x : M ↦ id (α := N) (f.hom x), hf.contMDiff (E := E)⟩

instance : (ofMfld.{u} E).Full :=
  (fullyFaithfulOfMfld E).full

instance : (ofMfld.{u} E).Faithful :=
  (fullyFaithfulOfMfld E).faithful

end TauCeti.DiffCat
