/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Geometry.Manifold.Category.MfldCat.OfModel
public import TauCeti.Geometry.Diffeology.Functional
public import TauCeti.Geometry.Diffeology.ContMDiffMap
import Mathlib.CategoryTheory.Elementwise

/-!
# The Cartesian closed category of diffeological spaces

`TauCeti.DiffCat` bundles diffeological spaces, with bundled smooth maps
`TauCeti.Diffeology.DSmoothMap` as morphisms. The product diffeology on `X × Y` and the one-point
space are its chosen finite products, and the functional diffeology on `DSmoothMap X Y` is its
internal hom, so `DiffCat` is Cartesian closed.

The categorical structure replaces the bundled product and evaluation operations on smooth
maps: the projections and pairing of products are `CartesianMonoidalCategory.fst`,
`CartesianMonoidalCategory.snd` and `CartesianMonoidalCategory.lift`, evaluation is `ihom.ev`, and
composition of mapping spaces is `MonoidalClosed.comp`. The closed structure is built on the
universe-polymorphic operations of `TauCeti.Geometry.Diffeology.Functional`: currying
(`MonoidalClosed.curry`) is `TauCeti.Diffeology.DSmoothMap.curry` after swapping the factors, the
internal hom acts on morphisms by `TauCeti.Diffeology.DSmoothMap.postcomp`, and
`MonoidalClosed.pre` is `TauCeti.Diffeology.DSmoothMap.precomp`.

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
  `TauCeti.DiffCat.ihomFunctor` and adjunction given by `TauCeti.DiffCat.curryHomEquiv`.
* `TauCeti.DiffCat.lift_hom_apply`, `TauCeti.DiffCat.tensorHom_hom_apply`,
  `TauCeti.DiffCat.curry_hom_apply_apply`, `TauCeti.DiffCat.uncurry_hom_apply`,
  `TauCeti.DiffCat.ihom_ev_app_hom_apply`, `TauCeti.DiffCat.ihom_coev_app_hom_apply_apply`,
  `TauCeti.DiffCat.ihom_map_hom`, `TauCeti.DiffCat.pre_app_hom`: the categorical
  operations evaluated on points.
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
  id_comp f := Hom.ext (DSmoothMap.comp_id f.hom')
  comp_id f := Hom.ext (DSmoothMap.id_comp f.hom')
  assoc f g h := Hom.ext (DSmoothMap.comp_assoc h.hom' g.hom' f.hom').symm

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

-- The chosen product cone of `CartesianMonoidalCategory.ofChosenFiniteProducts` is
-- `prodFan X Y`, so the projections are definitionally `Prod.fst` and `Prod.snd`.

/-- The first projection is `Prod.fst`. -/
@[simp]
theorem fst_hom_apply (p : X × Y) : (fst X Y).hom p = p.1 :=
  rfl

/-- The second projection is `Prod.snd`. -/
@[simp]
theorem snd_hom_apply (p : X × Y) : (snd X Y).hom p = p.2 :=
  rfl

/-- A morphism into `X ⊗ Y` is the pairing of its composites with the projections. -/
theorem hom_apply_eq_of_fst_snd {g : W ⟶ X ⊗ Y} {a : W ⟶ X} {b : W ⟶ Y}
    (h₁ : g ≫ fst X Y = a) (h₂ : g ≫ snd X Y = b) (w : W) :
    g.hom w = (a.hom w, b.hom w) := by
  -- `Prod.ext` needs the carrier of `X ⊗ Y` presented as the product type `X × Y`.
  refine Prod.ext (α := X) (β := Y) ?_ ?_
  · rw [← h₁, ConcreteCategory.comp_apply]
    exact (fst_hom_apply (g.hom w)).symm
  · rw [← h₂, ConcreteCategory.comp_apply]
    exact (snd_hom_apply (g.hom w)).symm

/-- A morphism after the first projection acts on the first component. -/
theorem comp_fst_hom_apply (f : X ⟶ W) (p : X × Y) : (fst X Y ≫ f).hom p = f.hom p.1 :=
  (ConcreteCategory.comp_apply (fst X Y) f p).trans (congrArg _ (fst_hom_apply p))

/-- A morphism after the second projection acts on the second component. -/
theorem comp_snd_hom_apply (f : Y ⟶ W) (p : X × Y) : (snd X Y ≫ f).hom p = f.hom p.2 :=
  (ConcreteCategory.comp_apply (snd X Y) f p).trans (congrArg _ (snd_hom_apply p))

/-- The pairing of two morphisms is the pairing of the underlying maps. -/
@[simp]
theorem lift_hom_apply (f : W ⟶ X) (g : W ⟶ Y) (w : W) :
    (lift f g).hom w = (f.hom w, g.hom w) :=
  hom_apply_eq_of_fst_snd (lift_fst f g) (lift_snd f g) w

/-- Whiskering on the left by `X` applies the morphism to the second component. -/
@[simp]
theorem whiskerLeft_hom_apply (f : Y ⟶ Z) (p : X × Y) : (X ◁ f).hom p = (p.1, f.hom p.2) :=
  (hom_apply_eq_of_fst_snd (whiskerLeft_fst X f) (whiskerLeft_snd X f) p).trans
    (congrArg₂ Prod.mk (fst_hom_apply p) (comp_snd_hom_apply f p))

/-- Whiskering on the right by `Z` applies the morphism to the first component. -/
@[simp]
theorem whiskerRight_hom_apply (f : X ⟶ Y) (p : X × Z) : (f ▷ Z).hom p = (f.hom p.1, p.2) :=
  (hom_apply_eq_of_fst_snd (whiskerRight_fst f Z) (whiskerRight_snd f Z) p).trans
    (congrArg₂ Prod.mk (comp_fst_hom_apply f p) (snd_hom_apply p))

/-- The tensor product of two morphisms acts componentwise. -/
@[simp]
theorem tensorHom_hom_apply (f : W ⟶ X) (g : Y ⟶ Z) (p : W × Y) :
    (f ⊗ₘ g).hom p = (f.hom p.1, g.hom p.2) :=
  (hom_apply_eq_of_fst_snd (tensorHom_fst f g) (tensorHom_snd f g) p).trans
    (congrArg₂ Prod.mk (comp_fst_hom_apply f p) (comp_snd_hom_apply g p))

/-! ### Cartesian closedness -/

/-- The internal hom `X ⟹ -`: the functional diffeology on `DSmoothMap X Y`, with
postcomposition. -/
@[simps]
abbrev ihomFunctor (X : DiffCat.{u}) : DiffCat.{u} ⥤ DiffCat.{u} where
  obj Y := of (DSmoothMap X Y)
  map g := ofHom (DSmoothMap.postcomp g.hom)
  map_id _ := hom_ext DSmoothMap.postcomp_id
  map_comp _ _ := hom_ext (DSmoothMap.postcomp_comp _ _).symm

/-- Currying `X ⊗ Y ⟶ Z` into `Y ⟶ X ⟹ Z`. `MonoidalClosed` curries out the left factor `X`,
since `ihom X` is right adjoint to `X ⊗ -`, while `TauCeti.Diffeology.DSmoothMap.curry` curries
out the right factor of a product; so this is `DSmoothMap.curry` after swapping the factors. -/
def curryHomEquiv (X Y Z : DiffCat.{u}) : (X ⊗ Y ⟶ Z) ≃ (Y ⟶ of (DSmoothMap X Z)) where
  toFun f := ofHom (DSmoothMap.curry ⟨fun p ↦ f.hom (p.2, p.1), f.hom.dSmooth.comp dSmooth_swap⟩)
  invFun g := ofHom ⟨fun p ↦ g.hom.uncurry (p.2, p.1), g.hom.uncurry.dSmooth.comp dSmooth_swap⟩
  -- After `simp`, the goal is `f (p.1, p.2) = f p` for `p` in the carrier of `X ⊗ Y`, which is
  -- only semireducibly `X × Y`, so `Prod.mk.eta` does not fire; `rfl` closes it by eta for `Prod`.
  left_inv _ := by ext; simp; rfl
  right_inv _ := by ext; simp

/-- The curried family evaluates the uncurried map. -/
@[simp]
theorem curryHomEquiv_apply_hom_apply_apply (f : X ⊗ Y ⟶ Z) (y : Y) (x : X) :
    (curryHomEquiv X Y Z f).hom y x = f.hom (x, y) := by
  simp [curryHomEquiv]

/-- The uncurried map evaluates the curried family. -/
@[simp]
theorem curryHomEquiv_symm_apply_hom_apply (g : Y ⟶ of (DSmoothMap X Z)) (x : X) (y : Y) :
    ((curryHomEquiv X Y Z).symm g).hom (x, y) = g.hom y x := by
  simp [curryHomEquiv]

/-- The currying bijection is natural, so it presents the adjunction `tensorLeft X ⊣ X ⟹ -`. -/
def curryCoreHomEquiv (X : DiffCat.{u}) :
    Adjunction.CoreHomEquiv (tensorLeft X) (ihomFunctor X) where
      homEquiv := curryHomEquiv X
      homEquiv_naturality_left_symm := fun f g ↦ by
        ext ⟨x, y⟩
        simp only [curryHomEquiv, Equiv.coe_fn_symm_mk, hom_comp, hom_ofHom, DSmoothMap.coe_comp,
          DSmoothMap.coe_mk, Function.comp_apply, DSmoothMap.uncurry_apply]
        -- `whiskerLeft_hom_apply` is stated for `p : X × Y`; simp cannot apply it to a point of
        -- the carrier of `(tensorLeft X).obj X'`, which is only semireducibly `X × X'`.
        exact congrArg (fun p ↦ g.hom p.2 p.1) (whiskerLeft_hom_apply f (x, y)).symm
      homEquiv_naturality_right := fun f g ↦ by
        ext y x
        simp [curryHomEquiv]
        -- `Function.comp_apply` cannot fire for the same reason: the argument `(x, y)` lives in
        -- `X × X'`, the composite in the carrier of `X ⊗ X'`. Both sides agree by `Function.comp`.
        rfl

/-- `DiffCat` is Cartesian closed, with internal hom the functional diffeology. -/
instance instMonoidalClosed : MonoidalClosed DiffCat.{u} where
  closed X := ⟨ihomFunctor X, Adjunction.mkOfHomEquiv (curryCoreHomEquiv X)⟩

/-- Currying is `TauCeti.DiffCat.curryHomEquiv`. -/
theorem curry_eq_curryHomEquiv (f : X ⊗ Y ⟶ Z) : curry f = curryHomEquiv X Y Z f := by
  rw [← homEquiv_apply_eq]
  -- The adjunction of `instMonoidalClosed` is `Adjunction.mkOfHomEquiv (curryCoreHomEquiv X)`.
  change (Adjunction.mkOfHomEquiv (curryCoreHomEquiv X)).homEquiv Y Z f = _
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Uncurrying is the inverse of `TauCeti.DiffCat.curryHomEquiv`. -/
theorem uncurry_eq_curryHomEquiv_symm (g : Y ⟶ (ihom X).obj Z) :
    uncurry g = (curryHomEquiv X Y Z).symm g :=
  ((curry_eq_iff ((curryHomEquiv X Y Z).symm g) g).1
    ((curry_eq_curryHomEquiv _).trans (Equiv.apply_symm_apply _ g))).symm

/-- Currying evaluates the uncurried map. -/
@[simp]
theorem curry_hom_apply_apply (f : X ⊗ Y ⟶ Z) (y : Y) (x : X) :
    Hom.hom (Y := of (DSmoothMap X Z)) (curry f) y x = f.hom (x, y) :=
  (congrArg (fun h ↦ Hom.hom (Y := of (DSmoothMap X Z)) h y x) (curry_eq_curryHomEquiv f)).trans
    (curryHomEquiv_apply_hom_apply_apply f y x)

/-- Uncurrying evaluates the curried family. -/
@[simp]
theorem uncurry_hom_apply (g : Y ⟶ (ihom X).obj Z) (x : X) (y : Y) :
    (uncurry g).hom (x, y) = Hom.hom (Y := of (DSmoothMap X Z)) g y x :=
  (congrArg (fun h ↦ h.hom (x, y)) (uncurry_eq_curryHomEquiv_symm g)).trans
    (curryHomEquiv_symm_apply_hom_apply g x y)

/-- The internal hom acts on morphisms by `TauCeti.Diffeology.DSmoothMap.postcomp`. -/
@[simp]
theorem ihom_map_hom (g : Y ⟶ Z) :
    Hom.hom (X := of (DSmoothMap X Y)) (Y := of (DSmoothMap X Z)) ((ihom X).map g) =
      DSmoothMap.postcomp g.hom :=
  -- `ihom X` is `ihomFunctor X` by the definition of `instMonoidalClosed`.
  rfl

/-- Evaluation `ihom.ev` evaluates. -/
@[simp]
theorem ihom_ev_app_hom_apply (x : X) (f : DSmoothMap X Y) :
    Hom.hom (X := X ⊗ (ihom X).obj Y) (Y := Y) ((ihom.ev X).app Y) (x, f) = f x := by
  have h : (ihom.ev X).app Y = (curryHomEquiv X (of (DSmoothMap X Y)) Y).symm (𝟙 _) :=
    (uncurry_id_eq_ev X Y).symm.trans (uncurry_eq_curryHomEquiv_symm _)
  rw [h]
  refine (curryHomEquiv_symm_apply_hom_apply (𝟙 (of (DSmoothMap X Y))) x f).trans ?_
  rw [hom_id, DSmoothMap.id_apply]

/-- The unit `ihom.coev` pairs with the argument. -/
@[simp]
theorem ihom_coev_app_hom_apply_apply (y : Y) (x : X) :
    Hom.hom (X := Y) (Y := of (DSmoothMap X ↑(X ⊗ Y))) ((ihom.coev X).app Y) y x = (x, y) := by
  rw [← curry_id_eq_coev, curry_hom_apply_apply]
  exact ConcreteCategory.id_apply _

/-- Uncurried precomposition evaluates `g` at `f w`. -/
theorem uncurry_pre_app_hom_apply (f : W ⟶ X) (w : W) (g : DSmoothMap X Y) :
    (uncurry ((pre f).app Y)).hom (w, g) = g (f.hom w) :=
  (ConcreteCategory.congr_hom (uncurry_pre f Y) (w, g)).trans <|
    (ConcreteCategory.comp_apply (f ▷ (ihom X).obj Y) ((ihom.ev X).app Y) (w, g)).trans <|
      (congrArg _ (whiskerRight_hom_apply (Z := (ihom X).obj Y) f (w, g))).trans
        (ihom_ev_app_hom_apply (f.hom w) g)

/-- Mathlib's precomposition `MonoidalClosed.pre f` is
`TauCeti.Diffeology.DSmoothMap.precomp`. -/
@[simp]
theorem pre_app_hom (f : W ⟶ X) :
    Hom.hom (X := of (DSmoothMap X Y)) (Y := of (DSmoothMap W Y)) ((pre f).app Y) =
      DSmoothMap.precomp f.hom :=
  DSmoothMap.ext fun g ↦ DSmoothMap.ext fun w ↦
    (uncurry_hom_apply ((pre f).app Y) w g).symm.trans <|
      (uncurry_pre_app_hom_apply f w g).trans (by simp)

/-! ### Manifolds -/

open scoped ContDiff Manifold

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-dimensional boundaryless smooth manifolds modelled on `E`, with their manifold
diffeologies. The body is exposed so that `ofMfld_map_hom_apply` can state that a point of `M`
is a point of `(ofMfld E).obj M`. -/
@[expose, simps obj]
def ofMfld : ModelWithCorners.MfldCat.{u} 𝓘(ℝ, E) ∞ ⥤ DiffCat.{u} where
  obj M := @of M (manifoldDiffeology E M)
  map {M N} f :=
    letI := manifoldDiffeology E M; letI := manifoldDiffeology E N
    ⟨f.hom.toDSmoothMap⟩
  map_id M := by
    let := manifoldDiffeology E M
    exact Hom.ext ContMDiffMap.toDSmoothMap_id
  map_comp {M N P} f g := by
    let := manifoldDiffeology E M; let := manifoldDiffeology E N; let := manifoldDiffeology E P
    exact Hom.ext (ContMDiffMap.toDSmoothMap_comp g.hom f.hom)

/-- The image of a smooth map under `ofMfld E` is the map itself. -/
@[simp]
theorem ofMfld_map_hom_apply {M N : ModelWithCorners.MfldCat.{u} 𝓘(ℝ, E) ∞} (f : M ⟶ N)
    (x : M) : ((ofMfld E).map f).hom x = f.hom x :=
  letI := manifoldDiffeology E M; letI := manifoldDiffeology E N
  ContMDiffMap.toDSmoothMap_apply f.hom x

/-- Manifolds form a full subcategory of diffeological spaces: diffeological smoothness between
manifold diffeologies is manifold smoothness (`TauCeti.dSmooth_iff_contMDiff`). -/
def fullyFaithfulOfMfld : (ofMfld.{u} E).FullyFaithful where
  preimage {M N} f :=
    letI := manifoldDiffeology E M; letI := manifoldDiffeology E N
    ModelWithCorners.MfldCat.ofHom (DSmoothMap.toContMDiffMap (M := M) (N := N) f.hom)
  map_preimage {M N} f :=
    letI := manifoldDiffeology E M; letI := manifoldDiffeology E N
    -- `show` presents `f.hom` with the manifold diffeologies, for `IsContMDiffCompatible`.
    Hom.ext (DSmoothMap.toDSmoothMap_toContMDiffMap (show DSmoothMap M N from f.hom))
  preimage_map {M N} f :=
    letI := manifoldDiffeology E M; letI := manifoldDiffeology E N
    (congrArg ModelWithCorners.MfldCat.ofHom (DSmoothMap.toContMDiffMap_toDSmoothMap f.hom)).trans
      (ModelWithCorners.MfldCat.ofHom_hom f)

instance : (ofMfld.{u} E).Full :=
  (fullyFaithfulOfMfld E).full

instance : (ofMfld.{u} E).Faithful :=
  (fullyFaithfulOfMfld E).faithful

end TauCeti.DiffCat
