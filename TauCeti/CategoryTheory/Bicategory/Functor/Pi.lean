/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Pi.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Products of pseudofunctors

Let `C` be a category and `F i`, for `i : I`, a family of pseudofunctors
`LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`. Their product `TauCeti.Stack.pi F` is the pseudofunctor whose fiber
over `X` is the product category `∀ i, (F i).obj X`, whose pullback functors are the products
`Functor.pi` of those of the `F i`, and whose comparisons are those of the `F i`, componentwise.
It comes with the projections `pi.π F i : pi F ⟶ F i` and has the 2-universal property of the
product: strong transformations into it are induced by families of strong transformations into
the `F i` (`pi.lift`, with `pi.liftCompπ`), and modifications between them are given by families
of modifications between their projections (`pi.homMk`, `pi.isoMk`) and are determined by these
(`pi.hom_ext`). A family of strong transformations `f i : F i ⟶ G i` induces their product
`TauCeti.Stack.piMap f : pi F ⟶ pi G`, whose components are equivalences when those of the `f i`
are (`isEquivalence_piMap_app`), and a family of modifications `m i : f i ⟶ g i` induces their
product `TauCeti.Stack.piMap₂ m : piMap f ⟶ piMap g`, whose projections are the `m i`
(`piMap₂_whiskerRight_π`), compatibly with identities and composition (`piMap₂_id`, `piMap₂_comp`).
Products of transformations respect identities and composition up to isomorphisms with identity
components (`piMapId`, `piMapComp`). The product commutes with restriction to the slices of `C`
(`pi.overEquivalence`).

The product of the empty family is the terminal pseudofunctor `TauCeti.Stack.terminal`, whose
fibers are the category with one object and one morphism: every pseudofunctor has a strong
transformation to it (`terminal.lift`), and any two strong transformations to it are related by a
unique modification (`terminal.homMk`, `terminal.hom_ext`). The component of `terminal.lift K`
over `X` is an equivalence when the fiber `K.obj X` is equivalent to the point
(`terminal.isEquivalence_lift_app`).

The construction uses no topology; that products of stacks are stacks is proved in
`TauCeti.CategoryTheory.Sites.Descent.Pi`.

The fibers of `pi F` for `I : Type w` and `F i` with values in `Cat.{v', u'}` lie in
`Cat.{max w v', max w u'}`; the construction is therefore stated for pseudofunctors with values in
`Cat.{max w v', max w u'}`, so that `pi F` takes values in the same bicategory as the `F i`.

## Main declarations

* `TauCeti.Stack.pi`: the product of a family of pseudofunctors.
* `TauCeti.Stack.pi.instIsGroupoidObj`: the fibers of a product of pseudofunctors with groupoid
  fibers are groupoids.
* `TauCeti.Stack.pi.π`: the projections.
* `TauCeti.Stack.pi.lift`: the strong transformation into the product induced by a family of
  strong transformations `a i : K ⟶ F i`, with `liftCompπ`.
* `TauCeti.Stack.pi.homMk`, `TauCeti.Stack.pi.isoMk`, `TauCeti.Stack.pi.hom_ext`: modifications
  into the product.
* `TauCeti.Stack.piMap`: the product of a family of strong transformations, with
  `isEquivalence_piMap_app`.
* `TauCeti.Stack.piMap₂`: the product of a family of modifications, with
  `piMap₂_whiskerRight_π`, `piMap₂_id` and `piMap₂_comp`.
* `TauCeti.Stack.piMapId`, `TauCeti.Stack.piMapComp`: the product of identities and of composites.
* `TauCeti.Stack.pi.overEquivalence`: the restriction of a product to a slice is the product of the
  restrictions.
* `TauCeti.Stack.terminal`: the terminal pseudofunctor, with `terminal.lift`, `terminal.homMk`,
  `terminal.hom_ext` and `terminal.isEquivalence_lift_app`.
* `TauCeti.Stack.terminal.point`: the strong transformation from the terminal pseudofunctor given by
  a family of objects of the fibers that is compatible with pullback, with
  `TauCeti.Stack.terminal.pointIso` for isomorphisms between such transformations.
* `TauCeti.Stack.terminal.pointComp`: the point of the pullback of a pseudofunctor along a functor
  `Φ` given by such a family of objects (`TauCeti.Stack.terminal.IsMapCompCompatible`), with
  `TauCeti.Stack.terminal.pointCompIso` for pullback along a natural transformation `Ψ ⟶ Φ`.
-/

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

universe w u' v' v u

@[expose] public section

namespace TauCeti.Stack

variable {C : Type u} [Category.{v} C] {I : Type w}
  (F : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'})

namespace pi

/-- The fiber of the product over `X`: the product of the fibers of the `F i` over `X`. -/
abbrev Fiber (X : Cᵒᵖ) : Type (max w u') :=
  ∀ i, (F i).obj (.mk X)

/-- The pullback functor of the product along `f : X ⟶ Y` in `Cᵒᵖ`. -/
abbrev map {X Y : Cᵒᵖ} (f : X ⟶ Y) : Fiber F X ⥤ Fiber F Y :=
  Functor.pi fun i ↦ ((F i).map f.toLoc).toFunctor

/-- The unit isomorphism of the product, from the unit comparisons of the `F i`. -/
abbrev mapIdIso (X : Cᵒᵖ) : map F (𝟙 X) ≅ 𝟭 (Fiber F X) :=
  NatIso.pi fun i ↦ Cat.Hom.toNatIso ((F i).mapId' (𝟙 X).toLoc)

/-- The composition isomorphism of the product at a factorization `f ≫ g = fg`, from the
composition comparisons of the `F i`. -/
abbrev mapCompIso {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    map F fg ≅ map F f ⋙ map F g :=
  NatIso.pi fun i ↦
    Cat.Hom.toNatIso ((F i).mapComp' f.toLoc g.toLoc fg.toLoc (congrArg Quiver.Hom.toLoc h))

end pi

open pi in
/-- The product of a family of pseudofunctors `F i : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`: its fiber over
`X` is the product of the fibers of the `F i`, and its pullback functors and comparisons are those
of the `F i`, componentwise. -/
def pi : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun X ↦ Cat.of (Fiber F X)) (map F)
    (mapIdIso F) (mapCompIso F)
    (fun _ _ _ _ _ _ hfg hgh hfgh _ ↦ funext fun i ↦
      (F i).mapComp'_hom_app_comp_map_mapComp'_hom_app _ _ _ _ _ _
        (congrArg Quiver.Hom.toLoc hfg) (congrArg Quiver.Hom.toLoc hgh)
        (congrArg Quiver.Hom.toLoc hfgh) _)
    (fun _ _ ↦ funext fun i ↦
      (F i).mapComp'_hom_app_comp_map_mapId'_hom_app _ rfl _ _)
    (fun _ _ ↦ funext fun i ↦
      (F i).mapComp'_hom_app_comp_mapId'_hom_app _ rfl _ _)

namespace pi

/-- The fibers of a product of pseudofunctors with groupoid fibers are groupoids. -/
instance instIsGroupoidObj (X : LocallyDiscrete Cᵒᵖ) [∀ i, IsGroupoid ((F i).obj X)] :
    IsGroupoid ((pi F).obj X) :=
  inferInstanceAs (IsGroupoid (∀ i, (F i).obj X))

/-! ### Components of the product

The fibers `(pi F).obj X` are product categories only after unfolding `pi`, so the following
lemmas are stated on them directly. -/

@[simp]
lemma comp_apply' {X : LocallyDiscrete Cᵒᵖ} {x y z : (pi F).obj X} (f : x ⟶ y) (g : y ⟶ z)
    (i : I) : (f ≫ g) i = f i ≫ g i :=
  (rfl)

@[simp]
lemma id_apply' {X : LocallyDiscrete Cᵒᵖ} (x : (pi F).obj X) (i : I) :
    (𝟙 x : x ⟶ x) i = 𝟙 (x i) :=
  (rfl)

@[simp]
lemma map_obj_apply {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (x : (pi F).obj X) (i : I) :
    ((pi F).map f).toFunctor.obj x i = ((F i).map f).toFunctor.obj (x i) :=
  (rfl)

@[simp]
lemma map_map_apply {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) {x y : (pi F).obj X} (φ : x ⟶ y)
    (i : I) : ((pi F).map f).toFunctor.map φ i = ((F i).map f).toFunctor.map (φ i) :=
  (rfl)

-- In the following lemmas, after `subst`, the comparison `(pi F).mapComp f g` is by construction
-- the family of the `(F i).mapComp' f g (f ≫ g) rfl`, and similarly for the unit comparisons.

@[simp]
lemma mapId'_hom_app_apply {X : LocallyDiscrete Cᵒᵖ} (f : X ⟶ X) (hf : f = 𝟙 X)
    (x : (pi F).obj X) (i : I) :
    ((pi F).mapId' f hf).hom.toNatTrans.app x i = ((F i).mapId' f hf).hom.toNatTrans.app (x i) := by
  subst hf
  rw [Pseudofunctor.mapId'_eq_mapId (pi F)]
  rfl

@[simp]
lemma mapId'_inv_app_apply {X : LocallyDiscrete Cᵒᵖ} (f : X ⟶ X) (hf : f = 𝟙 X)
    (x : (pi F).obj X) (i : I) :
    ((pi F).mapId' f hf).inv.toNatTrans.app x i = ((F i).mapId' f hf).inv.toNatTrans.app (x i) := by
  subst hf
  rw [Pseudofunctor.mapId'_eq_mapId (pi F)]
  rfl

@[simp]
lemma mapComp'_hom_app_apply {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (x : (pi F).obj X) (i : I) :
    ((pi F).mapComp' f g fg h).hom.toNatTrans.app x i =
      ((F i).mapComp' f g fg h).hom.toNatTrans.app (x i) := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp (pi F)]
  rfl

@[simp]
lemma mapComp'_inv_app_apply {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (x : (pi F).obj X) (i : I) :
    ((pi F).mapComp' f g fg h).inv.toNatTrans.app x i =
      ((F i).mapComp' f g fg h).inv.toNatTrans.app (x i) := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp (pi F)]
  rfl

/-- The unit comparison of the product has the unit comparisons of the `F i` as components. -/
@[simp]
lemma mapId_hom_app_apply {X : LocallyDiscrete Cᵒᵖ} (x : (pi F).obj X) (i : I) :
    ((pi F).mapId X).hom.toNatTrans.app x i = ((F i).mapId X).hom.toNatTrans.app (x i) := by
  have := mapId'_hom_app_apply F (𝟙 X) rfl x i
  rwa [Pseudofunctor.mapId'_eq_mapId, Pseudofunctor.mapId'_eq_mapId] at this

/-- The composition comparison of the product has the composition comparisons of the `F i` as
components. -/
@[simp]
lemma mapComp_hom_app_apply {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : (pi F).obj X) (i : I) :
    ((pi F).mapComp f g).hom.toNatTrans.app x i =
      ((F i).mapComp f g).hom.toNatTrans.app (x i) := by
  have := mapComp'_hom_app_apply F f g _ rfl x i
  rwa [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp] at this

/-- The inverse unit comparison of the product has those of the `F i` as components. -/
@[simp]
lemma mapId_inv_app_apply {X : LocallyDiscrete Cᵒᵖ} (x : (pi F).obj X) (i : I) :
    ((pi F).mapId X).inv.toNatTrans.app x i = ((F i).mapId X).inv.toNatTrans.app (x i) := by
  have := mapId'_inv_app_apply F (𝟙 X) rfl x i
  rwa [Pseudofunctor.mapId'_eq_mapId, Pseudofunctor.mapId'_eq_mapId] at this

/-- The inverse composition comparison of the product has those of the `F i` as components. -/
@[simp]
lemma mapComp_inv_app_apply {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : (pi F).obj X) (i : I) :
    ((pi F).mapComp f g).inv.toNatTrans.app x i =
      ((F i).mapComp f g).inv.toNatTrans.app (x i) := by
  have := mapComp'_inv_app_apply F f g _ rfl x i
  rwa [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp] at this

/-! ### The projections -/

/-- The projection `pi F ⟶ F i`, with components the evaluation functors at `i`. -/
def π (i : I) : pi F ⟶ F i where
  app X := (Pi.eval (fun i ↦ (F i).obj X) i).toCatHom
  naturality f := Iso.refl _
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete (pi F) (F i)
    (fun X ↦ (Pi.eval (fun i ↦ (F i).obj X) i).toCatHom) (fun _ ↦ Iso.refl _) η
  naturality_id X := by
    ext x
    -- The naturality isomorphisms are identities between `1`-morphisms that agree only
    -- definitionally, so the whiskered identities are evaluated by `change`.
    change 𝟙 _ ≫ ((F i).mapId X).hom.toNatTrans.app (x i) =
      ((pi F).mapId X).hom.toNatTrans.app x i ≫ 𝟙 _ ≫ 𝟙 _
    rw [← Pseudofunctor.mapId'_eq_mapId (pi F), mapId'_hom_app_apply,
      Pseudofunctor.mapId'_eq_mapId]
    simp only [Category.id_comp]
    -- The remaining identity lives over `(𝟙 ((F i).obj X)).toFunctor.obj (x i)`.
    erw [Category.comp_id]
  naturality_comp f g := by
    ext x
    -- As for `naturality_id`.
    change 𝟙 _ ≫ ((F i).mapComp f g).hom.toNatTrans.app (x i) =
      ((pi F).mapComp f g).hom.toNatTrans.app x i ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        ((F i).map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    rw [← Pseudofunctor.mapComp'_eq_mapComp (pi F), mapComp'_hom_app_apply,
      Pseudofunctor.mapComp'_eq_mapComp]
    simp only [Category.id_comp, CategoryTheory.Functor.map_id]
    -- The remaining identities live over objects that are only definitionally `F i`-pullbacks.
    erw [Category.comp_id, Category.comp_id]

@[simp]
lemma π_app_toFunctor (i : I) (X : LocallyDiscrete Cᵒᵖ) :
    ((π F i).app X).toFunctor = Pi.eval (fun i ↦ (F i).obj X) i :=
  (rfl)

/-- The naturality isomorphisms of the projections are identities. -/
@[simp]
lemma π_naturality_hom_app (i : I) {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (x : (pi F).obj X) :
    ((π F i).naturality f).hom.toNatTrans.app x = 𝟙 _ :=
  (rfl)

/-- The naturality isomorphisms of the projections are identities. -/
@[simp]
lemma π_naturality_inv_app (i : I) {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (x : (pi F).obj X) :
    ((π F i).naturality f).inv.toNatTrans.app x = 𝟙 _ :=
  (rfl)

/-! ### The 2-universal property

A strong transformation `K ⟶ pi F` is given by a family of strong transformations `a i : K ⟶ F i`
(`lift`, with `liftCompπ`). A modification between two strong transformations into `pi F` is given
by a family of modifications between their composites with the projections (`homMk`, and `isoMk`
for invertible ones), and is determined by these (`hom_ext`). -/

section lift

variable {F} {K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}
  (a : ∀ i, K ⟶ F i)

/-- The component over `X` of `lift a`: an object `k` goes to the family of its images under the
`a i`. -/
abbrev liftApp (X : LocallyDiscrete Cᵒᵖ) : K.obj X ⥤ Fiber F X.as :=
  Functor.pi' fun i ↦ ((a i).app X).toFunctor

/-- The naturality isomorphism of `lift a` at `f`, with components those of the `a i`. -/
@[simps!]
def liftNaturality {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    (K.map f).toFunctor ⋙ liftApp a Y ≅ liftApp a X ⋙ map F f.as :=
  NatIso.ofComponents (fun k ↦ Pi.isoMk fun i ↦ (Cat.Hom.toNatIso ((a i).naturality f)).app k)
    (fun φ ↦ funext fun i ↦ ((a i).naturality f).hom.toNatTrans.naturality φ)

/-- The strong transformation `K ⟶ pi F` induced by a family of strong transformations
`a i : K ⟶ F i`. -/
def lift : K ⟶ pi F where
  app X := (liftApp a X).toCatHom
  naturality f := Cat.Hom.isoMk (liftNaturality a f)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete K (pi F)
    (fun X ↦ (liftApp a X).toCatHom) (fun f ↦ Cat.Hom.isoMk (liftNaturality a f)) η
  -- The comparisons of the product are by construction those of the `F i`, the unitors and
  -- associators of `Cat` have identity components, and all of these agree with the components
  -- of the corresponding cells of the `a i` only definitionally.
  naturality_id X := by
    ext k
    funext i
    have h : ((F i).mapId' (𝟙 X) rfl).hom.toNatTrans.app (((a i).app X).toFunctor.obj k) =
        ((F i).mapId X).hom.toNatTrans.app (((a i).app X).toFunctor.obj k) := by
      rw [Pseudofunctor.mapId'_eq_mapId]
    exact (congrArg (((a i).naturality (𝟙 X)).hom.toNatTrans.app k ≫ ·) h).trans
      (congrArg (fun m ↦ m.toNatTrans.app k) ((a i).naturality_id X))
  naturality_comp f g := by
    ext k
    funext i
    have h : ((F i).mapComp' f g (f ≫ g) rfl).hom.toNatTrans.app
          (((a i).app _).toFunctor.obj k) =
        ((F i).mapComp f g).hom.toNatTrans.app (((a i).app _).toFunctor.obj k) := by
      rw [Pseudofunctor.mapComp'_eq_mapComp]
    exact (congrArg (((a i).naturality (f ≫ g)).hom.toNatTrans.app k ≫ ·) h).trans
      (congrArg (fun m ↦ m.toNatTrans.app k) ((a i).naturality_comp f g))

@[simp]
lemma lift_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((lift a).app X).toFunctor = liftApp a X :=
  (rfl)

/-- The components of the image of `φ` under `lift a` are the images of `φ` under the `a i`. -/
@[simp]
lemma lift_app_map_apply (X : LocallyDiscrete Cᵒᵖ) {k l : K.obj X} (φ : k ⟶ l) (i : I) :
    ((lift a).app X).toFunctor.map φ i = ((a i).app X).toFunctor.map φ :=
  (rfl)

/-- The naturality isomorphisms of `lift a` have the naturality isomorphisms of the `a i` as
components. -/
@[simp]
lemma lift_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (k : K.obj X) (i : I) :
    ((lift a).naturality f).hom.toNatTrans.app k i = ((a i).naturality f).hom.toNatTrans.app k :=
  (rfl)

/-- The naturality isomorphisms of `lift a` have the naturality isomorphisms of the `a i` as
components. -/
@[simp]
lemma lift_naturality_inv_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (k : K.obj X) (i : I) :
    ((lift a).naturality f).inv.toNatTrans.app k i = ((a i).naturality f).inv.toNatTrans.app k :=
  (rfl)

/-- The `i`-th projection of `lift a` is `a i`. -/
def liftCompπ (i : I) : lift a ≫ π F i ≅ a i :=
  Pseudofunctor.StrongTrans.isoMk (fun X ↦ Iso.refl ((a i).app X)) (fun f ↦ by
    ext k
    -- The components `Iso.refl ((a i).app X)` have source `(lift a ≫ π F i).app X`, which is
    -- `(a i).app X` only definitionally, so `change` states the goal with the components
    -- evaluated: the naturality of `a i` at `k`, and identities from the naturality of `π F i`,
    -- the associators of `Cat` and the `Iso.refl`s.
    change 𝟙 _ ≫ ((a i).naturality f).hom.toNatTrans.app k =
      (𝟙 _ ≫ ((a i).naturality f).hom.toNatTrans.app k ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        ((F i).map f).toFunctor.map (𝟙 _)
    simp)

@[simp]
lemma liftCompπ_hom_as_app (i : I) (X : LocallyDiscrete Cᵒᵖ) :
    (liftCompπ a i).hom.as.app X = 𝟙 _ :=
  rfl

@[simp]
lemma liftCompπ_inv_as_app (i : I) (X : LocallyDiscrete Cᵒᵖ) :
    (liftCompπ a i).inv.as.app X = 𝟙 _ :=
  rfl

end lift

section homMk

variable {F} {K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}
  {φ ψ : K ⟶ pi F}

/-- The components of a modification `φ ≫ π F i ⟶ ψ ≫ π F i` are natural with respect to the
naturality isomorphisms of `φ` and `ψ`, on `i`-th components. -/
private lemma naturality_apply {i : I} (m : φ ≫ π F i ⟶ ψ ≫ π F i) {X Y : LocallyDiscrete Cᵒᵖ}
    (f : X ⟶ Y) (k : K.obj X) :
    (m.as.app Y).toNatTrans.app ((K.map f).toFunctor.obj k) ≫
        (ψ.naturality f).hom.toNatTrans.app k i =
      (φ.naturality f).hom.toNatTrans.app k i ≫
        ((F i).map f).toFunctor.map ((m.as.app X).toNatTrans.app k) := by
  have h := congrArg (fun m ↦ m.toNatTrans.app k) (m.as.naturality f)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
  -- The naturality isomorphisms of `π F i` are identities.
  have h' : (m.as.app Y).toNatTrans.app ((K.map f).toFunctor.obj k) ≫
      (ψ.naturality f).hom.toNatTrans.app k i ≫ 𝟙 _ =
        ((φ.naturality f).hom.toNatTrans.app k i ≫ 𝟙 _) ≫
          ((F i).map f).toFunctor.map ((m.as.app X).toNatTrans.app k) := h
  simp only [Category.comp_id] at h'
  -- The remaining identity lives over a pullback in the product, only definitionally a pullback
  -- along `F i`.
  erw [Category.comp_id] at h'
  exact h'

/-- A modification `φ ⟶ ψ` between strong transformations into the product, from a family of
modifications `m i : φ ≫ π F i ⟶ ψ ≫ π F i`. -/
def homMk (m : ∀ i, φ ≫ π F i ⟶ ψ ≫ π F i) : φ ⟶ ψ where
  as.app X := Cat.Hom₂.ofNatTrans
    { app k i := ((m i).as.app X).toNatTrans.app k
      naturality k l u := funext fun i ↦ ((m i).as.app X).toNatTrans.naturality u }
  as.naturality f := by
    ext k
    funext i
    exact naturality_apply (m i) f k

/-- The components of `homMk m` are those of the `m i`. -/
@[simp]
lemma homMk_as_app_app (m : ∀ i, φ ≫ π F i ⟶ ψ ≫ π F i) (X : LocallyDiscrete Cᵒᵖ) (k : K.obj X)
    (i : I) : ((homMk m).as.app X).toNatTrans.app k i = ((m i).as.app X).toNatTrans.app k :=
  (rfl)

/-- The `i`-th projection of `homMk m` is `m i`. -/
@[simp]
lemma homMk_whiskerRight_π (m : ∀ i, φ ≫ π F i ⟶ ψ ≫ π F i) (i : I) :
    homMk m ▷ π F i = m i := by
  ext X k
  rw [Pseudofunctor.StrongTrans.whiskerRight_as_app]
  rfl

/-- Two modifications into the product agree when their composites with all projections do. -/
lemma hom_ext {m n : φ ⟶ ψ} (h : ∀ i, m ▷ π F i = n ▷ π F i) : m = n := by
  ext X k
  funext i
  have h := congrArg (fun m ↦ (m.as.app X).toNatTrans.app k) (h i)
  simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app] at h
  exact h

/-- An isomorphism `φ ≅ ψ` between strong transformations into the product, from a family of
isomorphisms `e i : φ ≫ π F i ≅ ψ ≫ π F i`. -/
@[simps]
def isoMk (e : ∀ i, φ ≫ π F i ≅ ψ ≫ π F i) : φ ≅ ψ where
  hom := homMk fun i ↦ (e i).hom
  inv := homMk fun i ↦ (e i).inv
  hom_inv_id := hom_ext fun i ↦ by simp
  inv_hom_id := hom_ext fun i ↦ by simp

end homMk

end pi

/-! ### The product of a family of strong transformations -/

section piMap

variable {F} {G : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}

/-- The product `pi F ⟶ pi G` of a family of strong transformations `f i : F i ⟶ G i`. -/
def piMap (f : ∀ i, F i ⟶ G i) : pi F ⟶ pi G :=
  pi.lift fun i ↦ pi.π F i ≫ f i

/-- The component of `piMap f` over `X` is the product of the components of the `f i`. -/
@[simp]
lemma piMap_app_toFunctor (f : ∀ i, F i ⟶ G i) (X : LocallyDiscrete Cᵒᵖ) :
    ((piMap f).app X).toFunctor = Functor.pi fun i ↦ ((f i).app X).toFunctor :=
  (rfl)

/-- The components of the image of `φ` under `piMap f` are the images of the components of `φ`. -/
@[simp]
lemma piMap_app_map_apply (f : ∀ i, F i ⟶ G i) (X : LocallyDiscrete Cᵒᵖ) {x y : (pi F).obj X}
    (φ : x ⟶ y) (i : I) :
    ((piMap f).app X).toFunctor.map φ i = ((f i).app X).toFunctor.map (φ i) :=
  (rfl)

/-- The `i`-th projection of `piMap f` is the `i`-th projection followed by `f i`. -/
def piMapCompπ (f : ∀ i, F i ⟶ G i) (i : I) : piMap f ≫ pi.π G i ≅ pi.π F i ≫ f i :=
  pi.liftCompπ _ i

/-- The components of `piMapCompπ f i` are identities. -/
@[simp]
lemma piMapCompπ_hom_as_app (f : ∀ i, F i ⟶ G i) (i : I) (X : LocallyDiscrete Cᵒᵖ) :
    (piMapCompπ f i).hom.as.app X = 𝟙 _ :=
  rfl

/-- The components of the inverse of `piMapCompπ f i` are identities. -/
@[simp]
lemma piMapCompπ_inv_as_app (f : ∀ i, F i ⟶ G i) (i : I) (X : LocallyDiscrete Cᵒᵖ) :
    (piMapCompπ f i).inv.as.app X = 𝟙 _ :=
  rfl

/-- The product of a family of strong transformations whose components over `X` are equivalences
has its component over `X` an equivalence. -/
instance isEquivalence_piMap_app (f : ∀ i, F i ⟶ G i) (X : LocallyDiscrete Cᵒᵖ)
    [∀ i, ((f i).app X).toFunctor.IsEquivalence] : ((piMap f).app X).toFunctor.IsEquivalence :=
  inferInstanceAs (Functor.pi fun i ↦ ((f i).app X).toFunctor).IsEquivalence

/-- The naturality isomorphisms of `piMap f` have those of the `f i` as components. -/
@[simp]
lemma piMap_naturality_hom_app_apply (f : ∀ i, F i ⟶ G i) {X Y : LocallyDiscrete Cᵒᵖ}
    (g : X ⟶ Y) (x : (pi F).obj X) (i : I) :
    ((piMap f).naturality g).hom.toNatTrans.app x i =
      ((f i).naturality g).hom.toNatTrans.app (x i) :=
  -- By construction, the `i`-th component of `piMap f` is the composite `pi.π F i ≫ f i`, whose
  -- naturality isomorphisms are those of `f i` after the identities of `pi.π F i`.
  (Pseudofunctor.StrongTrans.comp_naturality_hom_app (pi.π F i) (f i) g x).trans
    ((congrArg (· ≫ _) (((f i).app Y).toFunctor.map_id _)).trans (Category.id_comp _))

/-- The inverse naturality isomorphisms of `piMap f` have those of the `f i` as components. -/
@[simp]
lemma piMap_naturality_inv_app_apply (f : ∀ i, F i ⟶ G i) {X Y : LocallyDiscrete Cᵒᵖ}
    (g : X ⟶ Y) (x : (pi F).obj X) (i : I) :
    ((piMap f).naturality g).inv.toNatTrans.app x i =
      ((f i).naturality g).inv.toNatTrans.app (x i) :=
  -- As for `piMap_naturality_hom_app_apply`.
  (Pseudofunctor.StrongTrans.comp_naturality_inv_app (pi.π F i) (f i) g x).trans
    ((congrArg (_ ≫ ·) (((f i).app Y).toFunctor.map_id _)).trans (Category.comp_id _))

end piMap

/-! ### The terminal pseudofunctor -/

/-- The terminal pseudofunctor `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, the product of the empty family: its
fibers have exactly one object and one morphism. -/
def terminal : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'} :=
  pi (C := C) (I := PEmpty.{1}) fun i ↦ i.elim

namespace terminal

instance instUniqueObj (X : LocallyDiscrete Cᵒᵖ) :
    Unique ((terminal.{u', v'} (C := C)).obj X) where
  default := fun i ↦ i.elim
  uniq _ := funext fun i ↦ i.elim

/-- The fibers of the terminal pseudofunctor have exactly one morphism between any two objects. -/
instance instIsThinObj (X : LocallyDiscrete Cᵒᵖ) :
    Quiver.IsThin ((terminal.{u', v'} (C := C)).obj X) :=
  fun _ _ ↦ ⟨fun _ _ ↦ funext fun i ↦ i.elim⟩

/-- The fibers of the terminal pseudofunctor are groupoids. -/
instance instIsGroupoidObj (X : LocallyDiscrete Cᵒᵖ) :
    IsGroupoid ((terminal.{u', v'} (C := C)).obj X) :=
  @pi.instIsGroupoidObj _ _ _ _ X fun i ↦ i.elim

variable (K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})

/-- The strong transformation from a pseudofunctor to the terminal pseudofunctor. -/
def lift : K ⟶ terminal :=
  pi.lift fun i ↦ i.elim

/-- The component over `X` of the strong transformation `K ⟶ terminal` is an equivalence when the
fiber `K.obj X` is equivalent to the point: nonempty, with exactly one morphism between any two
objects. -/
theorem isEquivalence_lift_app (X : LocallyDiscrete Cᵒᵖ) (hne : Nonempty (K.obj X))
    (hthin : Quiver.IsThin (K.obj X)) (hconn : ∀ x y : K.obj X, Nonempty (x ⟶ y)) :
    ((lift K).app X).toFunctor.IsEquivalence where
  faithful := ⟨fun {x y} _ _ _ ↦ (hthin x y).elim _ _⟩
  full := ⟨fun {x y} _ ↦ ⟨(hconn x y).some, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun _ ↦ ⟨hne.some, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩

variable {K} (φ ψ : K ⟶ terminal)

/-- The modification between two strong transformations to the terminal pseudofunctor. -/
def homMk : φ ⟶ ψ :=
  pi.homMk fun i ↦ i.elim

/-- Any two modifications between strong transformations to the terminal pseudofunctor agree. -/
lemma hom_ext (m n : φ ⟶ ψ) : m = n :=
  pi.hom_ext fun i ↦ i.elim

section point

variable (s : ∀ X, K.obj X)
  (e : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), s Y ≅ (K.map f).toFunctor.obj (s X))
  (e_id : ∀ X, (e (𝟙 X)).hom ≫ (K.mapId X).hom.toNatTrans.app (s X) = 𝟙 (s X))
  (e_comp : ∀ {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z),
    (e (f ≫ g)).hom ≫ (K.mapComp f g).hom.toNatTrans.app (s X) =
      (e g).hom ≫ (K.map g).toFunctor.map (e f).hom)

/-- The strong transformation from the terminal pseudofunctor to `K` given by an object `s X` of
each fiber and isomorphisms of `s Y` with the pullback of `s X`, compatible with the unit and
composition comparisons of `K`. -/
def point : terminal ⟶ K :=
  .ofComponents (fun X ↦ (Functor.const _).obj (s X)) (fun f ↦ NatIso.ofComponents fun _ ↦ e f)
    (fun X _ ↦ e_id X) (fun f g _ ↦ (e_comp f g).trans (Category.id_comp _).symm)

/-- Over `X`, `terminal.point` is the constant functor at `s X`. -/
@[simp]
lemma point_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((point s e e_id e_comp).app X).toFunctor = (Functor.const _).obj (s X) :=
  rfl

/-- The naturality isomorphism of `terminal.point` at `f` is `e f`. -/
@[simp]
lemma point_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (x : (terminal (C := C)).obj X) :
    ((point s e e_id e_comp).naturality f).hom.toNatTrans.app x = (e f).hom :=
  rfl

/-- The inverse of the naturality isomorphism of `terminal.point` at `f` is the inverse of `e f`. -/
@[simp]
lemma point_naturality_inv_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (x : (terminal (C := C)).obj X) :
    ((point s e e_id e_comp).naturality f).inv.toNatTrans.app x = (e f).inv :=
  rfl

end point

section pointIso

variable {φ ψ : terminal ⟶ K}
  (e : ∀ X (x : (terminal (C := C)).obj X), (φ.app X).toFunctor.obj x ≅ (ψ.app X).toFunctor.obj x)
  (he : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (x : (terminal (C := C)).obj X),
    (e Y ((terminal.map f).toFunctor.obj x)).hom ≫ (ψ.naturality f).hom.toNatTrans.app x =
      (φ.naturality f).hom.toNatTrans.app x ≫ (K.map f).toFunctor.map (e X x).hom)

/-- An isomorphism between two strong transformations from the terminal pseudofunctor to `K`, given
by isomorphisms between their values which are compatible with the naturality isomorphisms.
Naturality in the fibers is automatic, because their only morphisms are identities. -/
def pointIso : φ ≅ ψ :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X ↦ Cat.Hom.isoMk (NatIso.ofComponents (e X) fun {x y} g ↦ by
      obtain rfl : x = y := Subsingleton.elim (α := (terminal (C := C)).obj X) x y
      rw [show g = 𝟙 _ from (instIsThinObj X x x).elim _ _, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))
    fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ (he f)

/-- The components of `terminal.pointIso` are the given isomorphisms. -/
@[simp]
lemma pointIso_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (terminal (C := C)).obj X) :
    ((pointIso e he).hom.as.app X).toNatTrans.app x = (e X x).hom :=
  rfl

/-- The components of the inverse of `terminal.pointIso` are the inverses of the given
isomorphisms. -/
@[simp]
lemma pointIso_inv_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (x : (terminal (C := C)).obj X) :
    ((pointIso e he).inv.as.app X).toNatTrans.app x = (e X x).inv :=
  rfl

end pointIso

/-! ### Points of the pullback along a functor -/

section pointComp

/-- The condition that isomorphisms `m f` from the pullbacks of objects `s X` of the fibers of `K`
along `f : Y ⟶ X` to `s Y` are compatible with the composition comparisons of `K`. Under this
condition the objects `s X` form a point of `K` and of its pullbacks along functors, see
`terminal.pointComp`. -/
-- This is a structure, and not a hypothesis that is written out in each lemma, because the kernel
-- is slow to compare the written out equations when `K` is a concrete stack, such as that of
-- torsors.
structure IsMapCompCompatible (s : ∀ X : C, K.obj (.mk (op X)))
    (m : ∀ {X Y : C} (f : Y ⟶ X), (K.map f.op.toLoc).toFunctor.obj (s X) ≅ s Y) : Prop where
  /-- The isomorphism for a composite is the composite of the isomorphisms. -/
  mapComp'_hom_app_comp {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X) (h : g ≫ f = gf) :
    (K.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (Quiver.Hom.op_toLoc_comp_op_toLoc h)).hom.toNatTrans.app (s X) ≫
      (K.map g.op.toLoc).toFunctor.map (m f).hom ≫ (m g).hom = (m gf).hom

namespace IsMapCompCompatible

variable {s : ∀ X : C, K.obj (.mk (op X))}
  {m : ∀ {X Y : C} (f : Y ⟶ X), (K.map f.op.toLoc).toFunctor.obj (s X) ≅ s Y}
  (hm : IsMapCompCompatible s m)

include hm

/-- Isomorphisms `m f` that are compatible with the composition comparisons of `K` are compatible
with the unit comparisons: at an arrow equal to an identity, `m f` is the unit comparison of `K`. -/
lemma hom_eq_mapId'_hom_app {X : C} (f : X ⟶ X) (hf : f.op.toLoc = 𝟙 _) :
    (m f).hom = (K.mapId' f.op.toLoc hf).hom.toNatTrans.app (s X) := by
  have hf' : f ≫ f = f := Quiver.Hom.op_inj (congrArg Discrete.as
    ((congrArg (f.op.toLoc ≫ ·) hf).trans (Category.comp_id f.op.toLoc)))
  have h := hm.mapComp'_hom_app_comp f f f hf'
  rw [← Category.assoc, ← cancel_mono (m f).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] at h
  refine (Pseudofunctor.map_inj_of_eq_id _ hf).1 ?_
  rw [← cancel_epi ((K.mapComp' f.op.toLoc f.op.toLoc f.op.toLoc
    (Quiver.Hom.op_toLoc_comp_op_toLoc hf')).hom.toNatTrans.app (s X)), h,
    Pseudofunctor.mapComp'_hom_app_comp_map_mapId'_hom_app]

/-- Isomorphisms `m f` that are compatible with the composition comparisons of `K` are compatible
with the isomorphism that `K` assigns to a commutative square `f ≫ g = f' ≫ g'`. -/
lemma isoMapOfCommSq_hom_app_comp_map_hom_comp_hom {W X X' Y : C} {f : W ⟶ X} {g : X ⟶ Y}
    {f' : W ⟶ X'} {g' : X' ⟶ Y} (h : f ≫ g = f' ≫ g') :
    (K.isoMapOfCommSq (CommSq.mk h).op.flip.toLoc).hom.toNatTrans.app (s Y) ≫
        (K.map f'.op.toLoc).toFunctor.map (m g').hom ≫ (m f').hom =
      (K.map f.op.toLoc).toFunctor.map (m g).hom ≫ (m f).hom := by
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ (f' ≫ g').op.toLoc
    (Quiver.Hom.op_toLoc_comp_op_toLoc h), Iso.trans_hom, Cat.Hom₂.comp_app, Category.assoc,
    hm.mapComp'_hom_app_comp g' f' (f' ≫ g') rfl, ← hm.mapComp'_hom_app_comp g f (f' ≫ g') h,
    Iso.symm_hom, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]

end IsMapCompCompatible

variable {D : Type*} [Category* D] (Φ : D ⥤ C) {s : ∀ X : C, K.obj (.mk (op X))}
  {m : ∀ {X Y : C} (f : Y ⟶ X), (K.map f.op.toLoc).toFunctor.obj (s X) ≅ s Y}
  (hm : IsMapCompCompatible s m)

/-- **The point of the pullback of `K` along a functor** `Φ : D ⥤ C` which over `T` is the object
`s (Φ T)`. The data are objects `s X` of the fibers of `K` and isomorphisms `m f` from the pullback
of `s X` along `f : Y ⟶ X` to `s Y`, in the direction opposite to that of `terminal.point`. They
have to be compatible with the composition comparisons of `K`; compatibility with the unit
comparisons follows (`IsMapCompCompatible.hom_eq_mapId'_hom_app`). -/
def pointComp : terminal ⟶ Φ.op.toPseudofunctor.comp K :=
  -- The unit and composition comparisons of the pullback are those of `K` at the arrows `Φ.map _`.
  point (fun T ↦ s (Φ.obj T.as.unop)) (fun g ↦ (m (Φ.map g.as.unop)).symm)
    (fun T ↦ by
      rw [Pseudofunctor.comp_mapId_eq_mapId']
      exact (Iso.inv_comp_eq _).mpr
        ((hm.hom_eq_mapId'_hom_app _ _).symm.trans (Category.comp_id _).symm))
    (fun f g ↦ by
      have key {A B : Type _} [Category A] [Category B] (F : A ⥤ B) {a a' : A} {b b' : B}
          (i : a ≅ a') {u : b ≅ b'} {v : F.obj a' ≅ b'} {n : b ⟶ F.obj a}
          (h : n ≫ F.map i.hom ≫ v.hom = u.hom) : u.inv ≫ n = v.inv ≫ F.map i.inv := by
        rw [Iso.inv_comp_eq, ← h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
          i.hom_inv_id_map, Category.comp_id]
      rw [Pseudofunctor.comp_mapComp_eq_mapComp']
      exact key (K.map (Φ.map g.as.unop).op.toLoc).toFunctor (m (Φ.map f.as.unop))
        (hm.mapComp'_hom_app_comp _ _ _ (Φ.map_comp _ _).symm))

/-- Over `T`, `terminal.pointComp` is the constant functor at `s (Φ T)`. -/
@[simp]
lemma pointComp_app_toFunctor (T : LocallyDiscrete Dᵒᵖ) :
    ((pointComp Φ hm).app T).toFunctor = (Functor.const _).obj (s (Φ.obj T.as.unop)) :=
  rfl

/-- The naturality isomorphism of `terminal.pointComp` at `g` is the inverse of `m (Φ g)`. -/
@[simp]
lemma pointComp_naturality_hom_app {T T' : LocallyDiscrete Dᵒᵖ} (g : T ⟶ T')
    (x : (terminal (C := D)).obj T) :
    ((pointComp Φ hm).naturality g).hom.toNatTrans.app x = (m (Φ.map g.as.unop)).inv :=
  rfl

/-- The inverse of the naturality isomorphism of `terminal.pointComp` at `g` is `m (Φ g)`. -/
@[simp]
lemma pointComp_naturality_inv_app {T T' : LocallyDiscrete Dᵒᵖ} (g : T ⟶ T')
    (x : (terminal (C := D)).obj T) :
    ((pointComp Φ hm).naturality g).inv.toNatTrans.app x = (m (Φ.map g.as.unop)).hom :=
  rfl

variable {Φ} {Ψ : D ⥤ C}

/-- The points `terminal.pointComp` for two functors `Φ` and `Ψ` correspond to each other under
pullback along a natural transformation `α : Ψ ⟶ Φ`. -/
def pointCompIso (α : Ψ ⟶ Φ) :
    pointComp Φ hm ≫ K.mapNatTrans (NatTrans.op α) ≅ pointComp Ψ hm :=
  pointIso (fun T _ ↦ m (α.app T.as.unop)) fun {T T'} g _ ↦ by
    have key {A A' B : Type _} [Category A] [Category A'] [Category B] (F : A ⥤ B) (F' : A' ⥤ B)
        {a a' : A} {c c' : A'} {b : B} (i : a ≅ a') (j : c ≅ c') {u : F.obj a' ≅ b}
        {v : F'.obj c' ≅ b} {n : F.obj a ⟶ F'.obj c}
        (h : n ≫ F'.map j.hom ≫ v.hom = F.map i.hom ≫ u.hom) :
        u.hom ≫ v.inv = (F.map i.inv ≫ n) ≫ F'.map j.hom := by
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h, i.inv_hom_id_map_assoc]
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, Pseudofunctor.mapNatTrans_naturality]
    -- The naturality isomorphisms of the points are inverses of values of `m`, and the pullback
    -- functors of the pullback of `K` are those of `K`, by definition.
    exact key (K.map (α.app T'.as.unop).op.toLoc).toFunctor
      (K.map (Ψ.map g.as.unop).op.toLoc).toFunctor (m (Φ.map g.as.unop)) (m (α.app T.as.unop))
      (hm.isoMapOfCommSq_hom_app_comp_map_hom_comp_hom (α.naturality g.as.unop).symm)

/-- The components of `terminal.pointCompIso` are the isomorphisms `m` at the components of `α`. -/
@[simp]
lemma pointCompIso_hom_as_app_toNatTrans_app (α : Ψ ⟶ Φ) (T : LocallyDiscrete Dᵒᵖ)
    (x : (terminal (C := D)).obj T) :
    ((pointCompIso hm α).hom.as.app T).toNatTrans.app x = (m (α.app T.as.unop)).hom :=
  rfl

/-- The components of the inverse of `terminal.pointCompIso` are the inverses of the isomorphisms
`m` at the components of `α`. -/
@[simp]
lemma pointCompIso_inv_as_app_toNatTrans_app (α : Ψ ⟶ Φ) (T : LocallyDiscrete Dᵒᵖ)
    (x : (terminal (C := D)).obj T) :
    ((pointCompIso hm α).inv.as.app T).toNatTrans.app x = (m (α.app T.as.unop)).inv :=
  rfl

end pointComp

end terminal

end TauCeti.Stack

end

/-! ### The product of a family of modifications

`piMap₂` is not exposed: its components are computed by `piMap₂_as_app_app` and its projections
by `piMap₂_whiskerRight_π`. -/

public section

namespace TauCeti.Stack

variable {C : Type u} [Category.{v} C] {I : Type w}
  {F G : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}

/-- The product `piMap f ⟶ piMap g` of a family of modifications `m i : f i ⟶ g i`. -/
def piMap₂ {f g : ∀ i, F i ⟶ G i} (m : ∀ i, f i ⟶ g i) : piMap f ⟶ piMap g :=
  pi.homMk fun i ↦ (piMapCompπ f i).hom ≫ pi.π F i ◁ m i ≫ (piMapCompπ g i).inv

/-- The components of `piMap₂ m` are those of the `m i`. -/
@[simp]
lemma piMap₂_as_app_app {f g : ∀ i, F i ⟶ G i} (m : ∀ i, f i ⟶ g i) (X : LocallyDiscrete Cᵒᵖ)
    (x : (pi F).obj X) (i : I) :
    ((piMap₂ m).as.app X).toNatTrans.app x i = ((m i).as.app X).toNatTrans.app (x i) := by
  simp only [piMap₂, pi.homMk_as_app_app, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    piMapCompπ_hom_as_app, piMapCompπ_inv_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  -- The identities come from `piMapCompπ` and live over objects that are only definitionally the
  -- source and target of the whiskered component, so `Category.id_comp` applies only up to
  -- unfolding.
  erw [Category.id_comp, Category.comp_id]
  rfl

/-- The `i`-th projection of `piMap₂ m` is `m i`, whiskered by the `i`-th projection and
conjugated by the comparisons `piMapCompπ`. -/
@[simp]
lemma piMap₂_whiskerRight_π {f g : ∀ i, F i ⟶ G i} (m : ∀ i, f i ⟶ g i) (i : I) :
    piMap₂ m ▷ pi.π G i = (piMapCompπ f i).hom ≫ pi.π F i ◁ m i ≫ (piMapCompπ g i).inv := by
  rw [piMap₂, pi.homMk_whiskerRight_π]

/-- The product of identity modifications is the identity. -/
@[simp]
lemma piMap₂_id (f : ∀ i, F i ⟶ G i) : piMap₂ (fun i ↦ 𝟙 (f i)) = 𝟙 (piMap f) := by
  ext X x
  funext i
  exact piMap₂_as_app_app _ X x i

/-- The product of composite modifications is the composite of the products. -/
@[simp]
lemma piMap₂_comp {f g h : ∀ i, F i ⟶ G i} (m : ∀ i, f i ⟶ g i) (n : ∀ i, g i ⟶ h i) :
    piMap₂ (fun i ↦ m i ≫ n i) = piMap₂ m ≫ piMap₂ n := by
  ext X x
  funext i
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app, pi.comp_apply',
    piMap₂_as_app_app]
  -- The two composites differ only in how their middle object is written.
  rfl

/-! ### Identities, composites and slices -/

variable (F) in
/-- The product of the identity transformations is the identity, by an isomorphism with identity
components. -/
def piMapId : piMap (fun i ↦ 𝟙 (F i)) ≅ 𝟙 (pi F) :=
  pi.isoMk fun i ↦ piMapCompπ _ i ≪≫ ρ_ _ ≪≫ (λ_ _).symm

@[simp]
lemma piMapId_hom_as_app (X : LocallyDiscrete Cᵒᵖ) : (piMapId F).hom.as.app X = 𝟙 _ := by
  ext x
  funext i
  simp only [piMapId, pi.isoMk_hom, pi.homMk_as_app_app, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, piMapCompπ_hom_as_app,
    Pseudofunctor.StrongTrans.rightUnitor_hom_as_app,
    Pseudofunctor.StrongTrans.leftUnitor_inv_as_app]
  -- The unitors of `Cat` have identity components, over objects written differently.
  exact (Category.id_comp _).trans (Category.id_comp _)

@[simp]
lemma piMapId_inv_as_app (X : LocallyDiscrete Cᵒᵖ) : (piMapId F).inv.as.app X = 𝟙 _ := by
  have h := congrArg (fun m ↦ m.as.app X) (piMapId F).hom_inv_id
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, piMapId_hom_as_app] at h
  exact (Category.id_comp _).symm.trans h

variable {H : I → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max w v', max w u'}}

/-- The product of composite transformations is the composite of the products, by an isomorphism
with identity components. -/
def piMapComp (f : ∀ i, F i ⟶ G i) (g : ∀ i, G i ⟶ H i) :
    piMap (fun i ↦ f i ≫ g i) ≅ piMap f ≫ piMap g :=
  pi.isoMk fun i ↦ piMapCompπ _ i ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (piMapCompπ f i).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (piMapCompπ g i).symm ≪≫ (α_ _ _ _).symm

@[simp]
lemma piMapComp_hom_as_app (f : ∀ i, F i ⟶ G i) (g : ∀ i, G i ⟶ H i) (X : LocallyDiscrete Cᵒᵖ) :
    (piMapComp f g).hom.as.app X = 𝟙 _ := by
  ext x
  funext i
  simp only [piMapComp, pi.isoMk_hom, pi.homMk_as_app_app, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Pseudofunctor.StrongTrans.comp_app,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app, Cat.associator_hom,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_inv, piMapCompπ_hom_as_app,
    piMapCompπ_inv_as_app, Category.comp_id, Category.id_comp]
  -- The whiskered identities live over components that are only definitionally those of the
  -- product, so the lemmas on identities apply only up to unfolding.
  erw [Category.id_comp, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
  rfl

@[simp]
lemma piMapComp_inv_as_app (f : ∀ i, F i ⟶ G i) (g : ∀ i, G i ⟶ H i) (X : LocallyDiscrete Cᵒᵖ) :
    (piMapComp f g).inv.as.app X = 𝟙 _ := by
  have h := congrArg (fun m ↦ m.as.app X) (piMapComp f g).hom_inv_id
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, piMapComp_hom_as_app] at h
  exact (Category.id_comp _).symm.trans h

variable (F) in
/-- **The product commutes with restriction to a slice**: the restriction of `pi F` to the slice
over `U` is equivalent to the product of the restrictions of the `F i`, by the transformation whose
projections are the restrictions of the projections of `pi F`. Both have the fibre
`∀ i, (F i).obj X.left` over `X : Over U`, and both directions of the equivalence have the identity
functors of these fibres as components. -/
@[expose]
def pi.overEquivalence (U : C) :
    Bicategory.Equivalence ((pi F).over U) (pi fun i ↦ (F i).over U) :=
  (pi.lift fun i ↦ (Over.forget U).op.toPseudofunctor.whiskerLeft (pi.π F i)).equivalenceMk
    (fun X ↦ (Bicategory.Equivalence.id (((pi F).over U).obj X)).inv)
    (fun X ↦ (Bicategory.Equivalence.id (((pi F).over U).obj X)).unit)
    (fun X ↦ (Bicategory.Equivalence.id (((pi F).over U).obj X)).counit)
    fun X ↦ (Bicategory.Equivalence.id (((pi F).over U).obj X)).left_triangle

@[simp]
lemma pi.overEquivalence_hom (U : C) : (pi.overEquivalence F U).hom =
    pi.lift fun i ↦ (Over.forget U).op.toPseudofunctor.whiskerLeft (pi.π F i) :=
  (rfl)

@[simp]
lemma pi.overEquivalence_inv_app_obj (U : C) (X : LocallyDiscrete (Over U)ᵒᵖ)
    (x : (pi fun i ↦ (F i).over U).obj X) :
    ((pi.overEquivalence F U).inv.app X).toFunctor.obj x = x :=
  (rfl)

@[simp]
lemma pi.overEquivalence_inv_app_map (U : C) (X : LocallyDiscrete (Over U)ᵒᵖ)
    {x y : (pi fun i ↦ (F i).over U).obj X} (f : x ⟶ y) :
    ((pi.overEquivalence F U).inv.app X).toFunctor.map f = f :=
  (rfl)

end TauCeti.Stack

end
