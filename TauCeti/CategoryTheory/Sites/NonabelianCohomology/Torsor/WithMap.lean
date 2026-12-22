/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

/-!
# Torsors with an equivariant map

Let `G` be a sheaf of groups on a site `(C, J)` and `X` a sheaf of sets with an action of `G`
(`CategoryTheory.Sheaf.MulActionSheaf G`). Over `U : C`, a *torsor with a map to `X`* is a torsor
`P` under the restriction `G.over U` of `G` to the slice site, with a `G`-equivariant morphism of
sheaves `P ⟶ X.over U` (`CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap X U`). A morphism is a
morphism of torsors that commutes with the maps to `X`; every morphism is an isomorphism.

Restricting along `V ⟶ U` (`TorsorWithMap.overMapPullback`) makes these groupoids the fibres of a
pseudofunctor `MulActionSheaf.torsorWithMapPseudofunctor X`, which lies over the pseudofunctor of
torsors `CategoryTheory.Sheaf.torsorPseudofunctor G` by the strong transformation
`MulActionSheaf.torsorWithMapForget X` that forgets the map. Its pullback functors, unit and
composition isomorphisms are those of the pseudofunctor of torsors on the underlying torsors.

These are the objects of the quotient stack `[X/G]` (Stacks, Lemma 78.24.1 (044X), there for
groupoids in algebraic spaces): the comparison with `TauCeti.Stack.quotient` is in
`TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Torsor`.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.over X U`: the restriction of `X` to the slice site.
* `CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap X U`: torsors under `G.over U` with an
  equivariant map to `X.over U`, a groupoid. For the trivial action on the terminal sheaf
  `MulActionSheaf.point G`, forgetting the map (`TorsorWithMap.toTorsor`) is an equivalence.
* `CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap.trivial X x`: the trivial torsor with the
  orbit map of a section `x` of `X`; its morphisms to `trivial X y` are the sections `g` of `G`
  with `g • x = y` (`TorsorWithMap.trivialHomEquiv`), and a torsor with a map is trivial as soon as
  its torsor has a section (`TorsorWithMap.nonempty_trivial_iso_of_section`).
* `CategoryTheory.Sheaf.MulActionSheaf.torsorWithMapPseudofunctor X`: the pseudofunctor
  `U ↦ TorsorWithMap X U`.
* `CategoryTheory.Sheaf.MulActionSheaf.torsorWithMapForget X`: the strong transformation to the
  pseudofunctor of torsors that forgets the map, with identity naturality isomorphisms.

## References

* [Stacks Project, Lemma 78.24.1](https://stacks.math.columbia.edu/tag/044X)
-/

public section

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
  (X : MulActionSheaf G)

/-- The restriction of a sheaf of sets with an action of `G` to the slice site `J.over U`: the
sheaf `X.sheaf.over U`, on whose sections over `T` the sections of `G.over U` over `T`, which are
those of `G` over `T.left`, act as on the sections of `X` over `T.left`.

The body is exposed because the sections of `X.over U` are, by definition, those of `X`, and the
action on them is that of `X`; use `over_sheaf` and `over_smul` rather than unfolding it. -/
@[expose] def over (U : C) : MulActionSheaf (G.over U) where
  sheaf := X.sheaf.over U
  mulAction T := X.mulAction (op T.unop.left)
  map_smul _ _ f g x := X.map_smul f.unop.left.op g x

/-- The underlying sheaf of the restriction of `X` to a slice is the restriction of its sheaf. -/
@[simp]
lemma over_sheaf (U : C) : (X.over U).sheaf = X.sheaf.over U :=
  (rfl)

/-- The sections of `G.over U` act on the sections of `X.over U` as on those of `X`. -/
lemma over_smul {U : C} {T : (Over U)ᵒᵖ} (g : (G.over U).obj.obj T)
    (x : (X.over U).sheaf.obj.obj T) :
    g • x = (show G.obj.obj (op T.unop.left) from g) •
      (show X.sheaf.obj.obj (op T.unop.left) from x) :=
  (rfl)

/-- A *torsor with a map to `X`* over `U`: a torsor under the restriction `G.over U` of `G` to the
slice site, with a `G`-equivariant morphism of sheaves to the restriction `X.over U` of `X`. These
are the objects over `U` of the quotient stack `[X/G]` (Stacks, Lemma 78.24.1 (044X)). -/
structure TorsorWithMap (U : C) where
  /-- The torsor. -/
  torsor : Torsor (G.over U)
  /-- The map from the torsor to `X`. -/
  hom : torsor.sheaf ⟶ (X.over U).sheaf
  /-- The map is equivariant. -/
  map_smul (T : (Over U)ᵒᵖ) (g : (G.over U).obj.obj T) (p : torsor.sheaf.obj.obj T) :
    hom.hom.app T (g • p) = g • hom.hom.app T p

namespace TorsorWithMap

variable {X} {U : C}

/-- A morphism of torsors with a map to `X`: a morphism of torsors which commutes with the maps
to `X`. -/
@[ext]
structure Hom (A B : TorsorWithMap X U) where
  /-- The underlying morphism of torsors. -/
  hom : A.torsor ⟶ B.torsor
  /-- The morphism commutes with the maps to `X`. -/
  comm : hom.hom ≫ B.hom = A.hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

instance : Category (TorsorWithMap X U) where
  Hom := Hom
  id A := ⟨𝟙 A.torsor, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Torsor.comp_hom, Category.assoc, g.comm, f.comm]⟩

variable {A B D : TorsorWithMap X U}

@[ext]
lemma hom_ext {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (A : TorsorWithMap X U) : Hom.hom (𝟙 A) = 𝟙 A.torsor :=
  (rfl)

@[simp]
lemma comp_hom (f : A ⟶ B) (g : B ⟶ D) : (f ≫ g).hom = f.hom ≫ g.hom :=
  (rfl)

/-- An isomorphism of torsors with a map to `X` from an isomorphism of torsors which commutes with
the maps to `X`.

The body is exposed so that the underlying isomorphism of torsors is `e` by definition, which the
statements about descent data built from such isomorphisms use. -/
@[expose] def isoMk (e : A.torsor ≅ B.torsor) (h : e.hom.hom ≫ B.hom = A.hom) : A ≅ B where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by rw [← h, ← Category.assoc, ← Torsor.comp_hom, e.inv_hom_id, Torsor.id_hom,
    Category.id_comp]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The underlying morphism of torsors of `isoMk e h` is `e.hom`. -/
@[simp]
lemma isoMk_hom_hom (e : A.torsor ≅ B.torsor) (h : e.hom.hom ≫ B.hom = A.hom) :
    (isoMk e h).hom.hom = e.hom :=
  (rfl)

/-- The underlying morphism of torsors of the inverse of `isoMk e h` is `e.inv`. -/
@[simp]
lemma isoMk_inv_hom (e : A.torsor ≅ B.torsor) (h : e.hom.hom ≫ B.hom = A.hom) :
    (isoMk e h).inv.hom = e.inv :=
  (rfl)

/-- Every morphism of torsors with a map to `X` is an isomorphism, since every morphism of torsors
is one. -/
instance : IsGroupoid (TorsorWithMap X U) where
  all_isIso f := (isoMk (asIso f.hom) f.comm).isIso_hom

/-- Forgetting the map to `X`, a faithful functor to torsors. -/
@[expose, simps]
def toTorsor (X : MulActionSheaf G) (U : C) : TorsorWithMap X U ⥤ Torsor (G.over U) where
  obj A := A.torsor
  map f := f.hom

instance : (toTorsor X U).Faithful where
  map_injective h := hom_ext h

section Point

variable (G) in
/-- The unique morphism from a sheaf on the slice at `U` to the restriction of the terminal sheaf
`point G` with its trivial action. -/
private def toPoint (F : Sheaf (J.over U) (Type w)) : F ⟶ ((point G).over U).sheaf :=
  ObjectProperty.homMk
    { app T := ↾fun _ ↦ (default : (point G).sheaf.obj.obj (op T.unop.left))
      naturality _ _ _ := rfl }

/-- For the trivial action of `G` on the terminal sheaf, every torsor has a unique map to it. -/
instance (G : Sheaf J GrpCat.{w}) (U : C) : (toTorsor (point G) U).EssSurj where
  mem_essImage P := ⟨⟨P, toPoint G P.sheaf, fun _ _ _ ↦ rfl⟩, ⟨Iso.refl _⟩⟩

/-- For the trivial action of `G` on the terminal sheaf, every morphism of torsors commutes with
the maps to it. -/
instance (G : Sheaf J GrpCat.{w}) (U : C) : (toTorsor (point G) U).Full where
  map_surjective {A B} f := ⟨⟨f, by
    ext T p
    exact Subsingleton.elim (α := (point G).sheaf.obj.obj (op T.unop.left)) _ _⟩, rfl⟩

/-- **Torsors with a map to the point are torsors**: for the trivial action of `G` on the terminal
sheaf, forgetting the map is an equivalence. -/
instance (G : Sheaf J GrpCat.{w}) (U : C) : (toTorsor (point G) U).IsEquivalence where

end Point

variable {V W : C}

/-- The restriction of a torsor with a map to `X` along `a : V ⟶ U`: the restriction of the
torsor (`CategoryTheory.Sheaf.Torsor.overMapPullback`), with the restriction of the map, whose
target is `X.over V` by definition.

The body is exposed because the torsor of the restriction is, by definition, the restriction of
the torsor; the pseudofunctor of torsors with a map to `X` lies over that of torsors through it. -/
@[expose]
def overMapPullback (a : V ⟶ U) : TorsorWithMap X U ⥤ TorsorWithMap X V where
  obj A :=
    { torsor := (Torsor.overMapPullback a).obj A.torsor
      hom := (J.overMapPullback (Type w) a).map A.hom
      map_smul T g p := A.map_smul (op ((Over.map a).obj T.unop)) g p }
  map {A B} f :=
    { hom := (Torsor.overMapPullback a).map f.hom
      comm := by
        rw [Torsor.overMapPullback_map_hom]
        exact ((J.overMapPullback (Type w) a).map_comp f.hom.hom B.hom).symm.trans
          (congrArg (fun k ↦ (J.overMapPullback (Type w) a).map k) f.comm) }
  map_id A := hom_ext ((Torsor.overMapPullback a).map_id A.torsor)
  map_comp f g := hom_ext ((Torsor.overMapPullback a).map_comp f.hom g.hom)

/-- The torsor of the restriction is the restriction of the torsor. -/
@[simp]
lemma overMapPullback_obj_torsor (a : V ⟶ U) (A : TorsorWithMap X U) :
    ((overMapPullback a).obj A).torsor = (Torsor.overMapPullback a).obj A.torsor :=
  (rfl)

/-- The map of the restriction is the restriction of the map: its component at `T` is the
component of the map at `(Over.map a).obj T`. -/
lemma overMapPullback_obj_hom_hom_app (a : V ⟶ U) (A : TorsorWithMap X U) (T : (Over V)ᵒᵖ)
    (p : ((overMapPullback a).obj A).torsor.sheaf.obj.obj T) :
    ((overMapPullback a).obj A).hom.hom.app T p =
      A.hom.hom.app (op ((Over.map a).obj T.unop)) p :=
  (rfl)

/-- The underlying morphism of torsors of the restriction of a morphism is the restriction of the
underlying morphism of torsors. -/
@[simp]
lemma overMapPullback_map_hom (a : V ⟶ U) {A B : TorsorWithMap X U} (f : A ⟶ B) :
    ((overMapPullback a).map f).hom = (Torsor.overMapPullback a).map f.hom :=
  (rfl)

variable (X) in
/-- The restriction along an identity is the identity, through `Torsor.overMapPullbackId`. -/
def overMapPullbackId (U : C) : overMapPullback (X := X) (𝟙 U) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A ↦ isoMk ((Torsor.overMapPullbackId G U).app A.torsor) (by
      ext ⟨T⟩ p
      obtain ⟨Z, g, rfl⟩ := Over.mk_surjective T
      simp only [Iso.app_hom, Torsor.overMapPullbackId_hom_app_hom, Functor.id_obj]
      exact Sheaf.over_hom_app_map_apply_of_left_eq_id X.sheaf A.hom
        ((Over.mapId U).inv.app (Over.mk g)) rfl p))
    (fun f ↦ hom_ext ((Torsor.overMapPullbackId G U).hom.naturality f.hom))

variable (X) in
/-- The restriction along a composite `b ≫ a = ab` is the restriction along `a` followed by the
restriction along `b`, through `Torsor.overMapPullbackCompSymm`. -/
def overMapPullbackCompSymm (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab) :
    overMapPullback (X := X) ab ≅ overMapPullback a ⋙ overMapPullback b :=
  NatIso.ofComponents (fun A ↦ isoMk ((Torsor.overMapPullbackCompSymm G a b ab h).app A.torsor)
      (by
        ext ⟨T⟩ p
        obtain ⟨Z, g, rfl⟩ := Over.mk_surjective T
        simp only [Iso.app_hom, Torsor.overMapPullbackCompSymm_hom_app_hom, Functor.comp_obj]
        refine (congrArg (A.hom.hom.app _) (ConcreteCategory.congr_hom
          (GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h A.torsor.sheaf
            (Over.mk g)) p)).trans ?_
        exact Sheaf.over_hom_app_map_apply_of_left_eq_id X.sheaf A.hom
          (Over.homMk (𝟙 Z) (by simp [← h]) :
            (Over.map a).obj ((Over.map b).obj (Over.mk g)) ⟶ (Over.map ab).obj (Over.mk g)) rfl p))
    (fun f ↦ hom_ext ((Torsor.overMapPullbackCompSymm G a b ab h).hom.naturality f.hom))

@[simp]
lemma overMapPullbackId_hom_app_hom (A : TorsorWithMap X U) :
    ((overMapPullbackId X U).hom.app A).hom = (Torsor.overMapPullbackId G U).hom.app A.torsor :=
  (rfl)

@[simp]
lemma overMapPullbackCompSymm_hom_app_hom (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab)
    (A : TorsorWithMap X U) :
    ((overMapPullbackCompSymm X a b ab h).hom.app A).hom =
      (Torsor.overMapPullbackCompSymm G a b ab h).hom.app A.torsor :=
  (rfl)

@[simp]
lemma overMapPullbackId_inv_app_hom (A : TorsorWithMap X U) :
    ((overMapPullbackId X U).inv.app A).hom = (Torsor.overMapPullbackId G U).inv.app A.torsor :=
  (rfl)

@[simp]
lemma overMapPullbackCompSymm_inv_app_hom (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab)
    (A : TorsorWithMap X U) :
    ((overMapPullbackCompSymm X a b ab h).inv.app A).hom =
      (Torsor.overMapPullbackCompSymm G a b ab h).inv.app A.torsor :=
  (rfl)

/-- Restricting and then forgetting the map is forgetting the map and then restricting, through
identities. -/
def overMapPullbackCompToTorsor (a : V ⟶ U) :
    overMapPullback a ⋙ toTorsor X V ≅ toTorsor X U ⋙ Torsor.overMapPullback a :=
  NatIso.ofComponents (fun A ↦ Iso.refl ((Torsor.overMapPullback a).obj A.torsor)) (fun f ↦
    (Category.comp_id _).trans ((overMapPullback_map_hom a f).trans (Category.id_comp _).symm))

@[simp]
lemma overMapPullbackCompToTorsor_hom_app (a : V ⟶ U) (A : TorsorWithMap X U) :
    (overMapPullbackCompToTorsor a).hom.app A = 𝟙 ((Torsor.overMapPullback a).obj A.torsor) :=
  (rfl)

@[simp]
lemma overMapPullbackCompToTorsor_inv_app (a : V ⟶ U) (A : TorsorWithMap X U) :
    (overMapPullbackCompToTorsor a).inv.app A = 𝟙 ((Torsor.overMapPullback a).obj A.torsor) :=
  (rfl)

/-- The composition isomorphisms of the restriction are associative, as those of torsors are. -/
lemma overMapPullbackCompSymm_assoc {U₀ U₁ U₂ U₃ : C} (a : U₁ ⟶ U₀) (b : U₂ ⟶ U₁) (c : U₃ ⟶ U₂)
    (ab : U₂ ⟶ U₀) (bc : U₃ ⟶ U₁) (abc : U₃ ⟶ U₀) (hab : b ≫ a = ab) (hbc : c ≫ b = bc)
    (habc : c ≫ ab = abc) (A : TorsorWithMap X U₀) :
    (overMapPullbackCompSymm X ab c abc habc).hom.app A ≫
        (overMapPullback c).map ((overMapPullbackCompSymm X a b ab hab).hom.app A) =
      (overMapPullbackCompSymm X a bc abc (by rw [← hbc, Category.assoc, hab, habc])).hom.app A ≫
        (overMapPullbackCompSymm X b c bc hbc).hom.app ((overMapPullback a).obj A) :=
  hom_ext (by
    simp only [comp_hom, overMapPullbackCompSymm_hom_app_hom, overMapPullback_map_hom]
    exact Torsor.overMapPullbackCompSymm_assoc a b c ab bc abc hab hbc habc A.torsor)

/-- The unit law of the composition isomorphisms of the restriction for a composite `a ≫ 𝟙 U`. -/
lemma overMapPullbackCompSymm_comp_id (a : V ⟶ U) (A : TorsorWithMap X U) :
    (overMapPullbackCompSymm X (𝟙 U) a a (Category.comp_id a)).hom.app A ≫
      (overMapPullback a).map ((overMapPullbackId X U).hom.app A) = 𝟙 _ :=
  hom_ext (by
    simp only [comp_hom, overMapPullbackCompSymm_hom_app_hom, overMapPullback_map_hom,
      overMapPullbackId_hom_app_hom, id_hom]
    exact Torsor.overMapPullbackCompSymm_comp_id a A.torsor)

/-- The unit law of the composition isomorphisms of the restriction for a composite `𝟙 V ≫ a`. -/
lemma overMapPullbackCompSymm_id_comp (a : V ⟶ U) (A : TorsorWithMap X U) :
    (overMapPullbackCompSymm X a (𝟙 V) a (Category.id_comp a)).hom.app A ≫
      (overMapPullbackId X V).hom.app ((overMapPullback a).obj A) = 𝟙 _ :=
  hom_ext (by
    simp only [comp_hom, overMapPullbackCompSymm_hom_app_hom, overMapPullbackId_hom_app_hom,
      id_hom]
    exact Torsor.overMapPullbackCompSymm_id_comp a A.torsor)

section Trivial

variable {U : C}

variable (X) in
/-- The trivial torsor under `G.over U` with the orbit map of a section `x` of `X` over `U`, which
sends a section `g` over `T` to `g • x|_T`. These are the torsors with a map to `X` that come from
the sections of `X`.

The body is exposed so that the torsor of `trivial X x` is the trivial torsor by definition, whose
sections are those of `G`. -/
@[expose] def trivial (x : X.sheaf.obj.obj (op U)) : TorsorWithMap X U where
  torsor := Torsor.trivial (G.over U)
  hom := ObjectProperty.homMk
    { app T := ↾fun g : G.obj.obj (op T.unop.left) ↦ g • X.sheaf.obj.map T.unop.hom.op x
      naturality T T' f := by
        ext (g : G.obj.obj (op T.unop.left))
        refine (congrArg (G.obj.map f.unop.left.op g • ·) ?_).trans
          (X.map_smul f.unop.left.op g _).symm
        rw [← Functor.map_comp_apply, ← op_comp, Over.w f.unop] }
  map_smul _ g p := mul_smul g p _

/-- The torsor of `trivial X x` is the trivial torsor. -/
@[simp]
lemma trivial_torsor (x : X.sheaf.obj.obj (op U)) :
    (trivial X x).torsor = Torsor.trivial (G.over U) :=
  (rfl)

/-- The map of `trivial X x` sends a section `g` over `T` to `g • x|_T`. -/
@[simp]
lemma trivial_hom_hom_app (x : X.sheaf.obj.obj (op U)) (T : (Over U)ᵒᵖ)
    (g : G.obj.obj (op T.unop.left)) :
    (trivial X x).hom.hom.app T g = g • X.sheaf.obj.map T.unop.hom.op x :=
  (rfl)

/-- The morphism `trivial X x ⟶ trivial X y` given by a section `g` of `G` over `U` with
`g • x = y`: the right multiplication by the restrictions of `g⁻¹`
(`trivialHom_hom_hom_hom_app`). -/
def trivialHom {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U)) (h : g • x = y) :
    trivial X x ⟶ trivial X y where
  hom :=
    { hom := ObjectProperty.homMk
        { app T := ↾fun p : G.obj.obj (op T.unop.left) ↦ p * G.obj.map T.unop.hom.op g⁻¹
          naturality T T' f := by
            ext (p : G.obj.obj (op T.unop.left))
            refine (congrArg (G.obj.map f.unop.left.op p * ·) ?_).trans
              (map_mul (G.obj.map f.unop.left.op).hom p _).symm
            rw [← GrpCat.comp_apply, ← Functor.map_comp, ← op_comp, Over.w f.unop] }
      map_smul _ a p := mul_assoc a p _ }
  comm := by
    ext ⟨T⟩ (p : G.obj.obj (op T.left))
    -- The sections of the trivial torsor are those of `G`, and its map is the orbit map.
    change (p * G.obj.map T.hom.op g⁻¹) • X.sheaf.obj.map T.hom.op y =
      p • X.sheaf.obj.map T.hom.op x
    rw [mul_smul, ← X.map_smul, ← h, inv_smul_smul]

/-- The morphism `trivialHom g h` is the right multiplication by the restrictions of `g⁻¹`. -/
@[simp]
lemma trivialHom_hom_hom_hom_app {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U))
    (h : g • x = y) (T : (Over U)ᵒᵖ) (p : G.obj.obj (op T.unop.left)) :
    (trivialHom g h).hom.hom.hom.app T p = p * G.obj.map T.unop.hom.op g⁻¹ :=
  (rfl)

/-- The morphism of `trivialHom` for the unit is the identity. -/
@[simp]
lemma trivialHom_one (x : X.sheaf.obj.obj (op U)) : trivialHom (1 : G.obj.obj (op U))
    (one_smul _ x) = 𝟙 (trivial X x) := by
  ext ⟨T⟩ (p : G.obj.obj (op T.left))
  exact (congrArg (p * ·) (by rw [inv_one, map_one])).trans (mul_one p)

/-- The morphisms `trivialHom` compose by multiplication, in the opposite order. -/
@[reassoc (attr := simp)]
lemma trivialHom_comp {x y z : X.sheaf.obj.obj (op U)} (g g' : G.obj.obj (op U)) (h : g • x = y)
    (h' : g' • y = z) :
    trivialHom g h ≫ trivialHom g' h' = trivialHom (g' * g) (by rw [mul_smul, h, h']) := by
  ext ⟨T⟩ (p : G.obj.obj (op T.left))
  refine (mul_assoc p _ _).trans (congrArg (p * ·) ?_)
  rw [← map_mul, mul_inv_rev]

/-- The image of the unit section over the terminal object `Over.mk (𝟙 U)` under a morphism
`trivial X x ⟶ trivial X y`, a section of `G` over `U`. -/
private abbrev trivialHomValue {x y : X.sheaf.obj.obj (op U)} (f : trivial X x ⟶ trivial X y) :
    G.obj.obj (op U) :=
  f.hom.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U))

/-- A morphism `trivial X x ⟶ trivial X y` sends the map of `y` to that of `x`: the image `k` of
the unit section over `Over.mk (𝟙 U)` satisfies `k • y = x`. -/
private lemma trivialHomValue_smul {x y : X.sheaf.obj.obj (op U)} (f : trivial X x ⟶ trivial X y) :
    trivialHomValue f • y = x := by
  have h := ConcreteCategory.congr_hom (congrArg
    (fun φ : (trivial X x).torsor.sheaf ⟶ (X.over U).sheaf ↦ φ.hom.app (op (Over.mk (𝟙 U))))
    f.comm) (show (trivial X x).torsor.sheaf.obj.obj (op (Over.mk (𝟙 U))) from
      (1 : G.obj.obj (op U)))
  -- The sections of the trivial torsor are those of `G`, and its map is the orbit map.
  change trivialHomValue f • X.sheaf.obj.map (𝟙 U).op y =
    (1 : G.obj.obj (op U)) • X.sheaf.obj.map (𝟙 U).op x at h
  simpa only [op_id, Functor.map_id, ConcreteCategory.id_apply, one_smul] using h

variable (X) in
/-- The morphisms `trivial X x ⟶ trivial X y` are the sections `g` of `G` over `U` with
`g • x = y`, by `trivialHom`. -/
def trivialHomEquiv (x y : X.sheaf.obj.obj (op U)) :
    (trivial X x ⟶ trivial X y) ≃ {g : G.obj.obj (op U) // g • x = y} where
  toFun f := ⟨(trivialHomValue f)⁻¹, inv_smul_eq_iff.2 (trivialHomValue_smul f).symm⟩
  invFun g := trivialHom g.val g.property
  left_inv f := by
    ext ⟨T⟩ (p : G.obj.obj (op T.left))
    refine Eq.trans ?_ (Torsor.trivial_hom_app_eq_smul_map f.hom
      (Over.homMk T.hom : T ⟶ Over.mk (𝟙 U)).op p).symm
    -- The sections of the trivial torsor are those of `G`; `trivialHom g` multiplies by `g⁻¹`.
    change p * G.obj.map T.hom.op (trivialHomValue f)⁻¹⁻¹ =
      p * G.obj.map T.hom.op (trivialHomValue f)
    rw [inv_inv]
  right_inv g := Subtype.ext (by
    -- `trivialHomValue` evaluates at the section `1`, which `trivialHom g` sends to `g⁻¹`.
    change (1 * G.obj.map (𝟙 U).op g.val⁻¹)⁻¹ = g.val
    rw [one_mul, op_id, G.obj.map_id, GrpCat.id_apply, inv_inv])

/-- The morphism given by a section `g` with `g • x = y` is `trivialHom`. -/
@[simp]
lemma trivialHomEquiv_symm_apply (x y : X.sheaf.obj.obj (op U))
    (g : {g : G.obj.obj (op U) // g • x = y}) :
    (trivialHomEquiv X x y).symm g = trivialHom g.val g.property :=
  (rfl)

/-- The section given by `trivialHom g h` is `g`. -/
@[simp]
lemma trivialHomEquiv_trivialHom {x y : X.sheaf.obj.obj (op U)} (g : G.obj.obj (op U))
    (h : g • x = y) : (trivialHomEquiv X x y (trivialHom g h) : G.obj.obj (op U)) = g :=
  congrArg Subtype.val ((trivialHomEquiv X x y).apply_symm_apply ⟨g, h⟩)

/-- Two morphisms `trivialHom` given by equal sections are equal. -/
lemma trivialHom_congr {x y : X.sheaf.obj.obj (op U)} {g g' : G.obj.obj (op U)} (h : g • x = y)
    (h' : g' • x = y) (e : g = g') : trivialHom g h = trivialHom g' h' := by
  subst e
  rfl

/-- The restriction of `trivial X x` along `a : V ⟶ U` is `trivial X y` for `y = x|_V`, through
the identity of the trivial torsor under `G.over V`
(`trivialOverMapPullbackIso_hom_hom_hom_hom_app`). -/
def trivialOverMapPullbackIso (a : V ⟶ U) (x : X.sheaf.obj.obj (op U))
    (y : X.sheaf.obj.obj (op V)) (h : X.sheaf.obj.map a.op x = y) :
    trivial X y ≅ (overMapPullback a).obj (trivial X x) :=
  isoMk (show Torsor.trivial (G.over V) ≅ (Torsor.overMapPullback a).obj (Torsor.trivial (G.over U))
    from { hom := ⟨𝟙 _, fun _ _ _ ↦ rfl⟩
           inv := ⟨𝟙 _, fun _ _ _ ↦ rfl⟩
           hom_inv_id := Torsor.hom_ext (Category.id_comp _)
           inv_hom_id := Torsor.hom_ext (Category.id_comp _) }) (by
    subst h
    ext ⟨T⟩ (g : G.obj.obj (op T.left))
    -- The restriction of the orbit map of `x` along `a` is the orbit map of its restriction.
    change g • X.sheaf.obj.map (T.hom ≫ a).op x =
      g • X.sheaf.obj.map T.hom.op (X.sheaf.obj.map a.op x)
    rw [op_comp, Functor.map_comp_apply])

/-- The isomorphism `trivialOverMapPullbackIso` is the identity on sections. -/
@[simp]
lemma trivialOverMapPullbackIso_hom_hom_hom_hom_app (a : V ⟶ U) (x : X.sheaf.obj.obj (op U))
    (y : X.sheaf.obj.obj (op V)) (h : X.sheaf.obj.map a.op x = y) (T : (Over V)ᵒᵖ)
    (g : G.obj.obj (op T.unop.left)) :
    (trivialOverMapPullbackIso a x y h).hom.hom.hom.hom.app T g = g :=
  (rfl)

/-- The inverse of the isomorphism `trivialOverMapPullbackIso` is the identity on sections. -/
@[simp]
lemma trivialOverMapPullbackIso_inv_hom_hom_hom_app (a : V ⟶ U) (x : X.sheaf.obj.obj (op U))
    (y : X.sheaf.obj.obj (op V)) (h : X.sheaf.obj.map a.op x = y) (T : (Over V)ᵒᵖ)
    (g : G.obj.obj (op T.unop.left)) :
    (trivialOverMapPullbackIso a x y h).inv.hom.hom.hom.app T g = g :=
  (rfl)

/-- The isomorphisms `trivialOverMapPullbackIso` are natural: they carry the restriction of
`trivialHom g` along `a : V ⟶ U` to `trivialHom` of the restriction of `g`. -/
@[reassoc]
lemma trivialHom_comp_trivialOverMapPullbackIso_hom (a : V ⟶ U) {x y : X.sheaf.obj.obj (op U)}
    {x' y' : X.sheaf.obj.obj (op V)} (hx : X.sheaf.obj.map a.op x = x')
    (hy : X.sheaf.obj.map a.op y = y') (g : G.obj.obj (op U)) (h : g • x = y)
    (h' : G.obj.map a.op g • x' = y') :
    trivialHom (G.obj.map a.op g) h' ≫ (trivialOverMapPullbackIso a y y' hy).hom =
      (trivialOverMapPullbackIso a x x' hx).hom ≫ (overMapPullback a).map (trivialHom g h) := by
  ext ⟨T⟩ (p : G.obj.obj (op T.left))
  -- The isomorphisms are identities on sections, and `trivialHom g` multiplies by `g⁻¹`.
  change p * G.obj.map T.hom.op (G.obj.map a.op g)⁻¹ = p * G.obj.map (T.hom ≫ a).op g⁻¹
  rw [← map_inv, op_comp, Functor.map_comp_apply]

/-- The unit coherence of `trivialOverMapPullbackIso`: restricting `trivial X x` along the
identity and then applying `overMapPullbackId` is `trivialHom 1`. -/
lemma trivialOverMapPullbackIso_hom_comp_overMapPullbackId_hom_app (x y : X.sheaf.obj.obj (op U))
    (h : X.sheaf.obj.map (𝟙 U).op x = y) (h' : (1 : G.obj.obj (op U)) • y = x) :
    (trivialOverMapPullbackIso (𝟙 U) x y h).hom ≫ (overMapPullbackId X U).hom.app (trivial X x) =
      trivialHom 1 h' := by
  refine hom_ext (Torsor.hom_ext ?_)
  ext ⟨T⟩ p
  obtain ⟨p, rfl⟩ : ∃ q : G.obj.obj (op T.left), (show (trivial X y).torsor.sheaf.obj.obj (op T)
    from q) = p := ⟨p, rfl⟩
  have e := Torsor.overMapPullbackId_hom_app_hom (G := G) U (Torsor.trivial (G.over U))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom e)
    (op T)) p).trans ?_
  rw [GrothendieckTopology.overMapPullbackId_hom_app_hom_app]
  -- The sections of the trivial torsor are those of `G`; `trivialHom 1` multiplies by `1⁻¹`.
  change G.obj.map ((Over.mapId U).inv.app T).left.op p = p * G.obj.map T.hom.op 1⁻¹
  simp

/-- The composition coherence of `trivialOverMapPullbackIso`: restricting `trivial X x` along a
composite `b ≫ a` and then applying `overMapPullbackCompSymm` is restricting it along `a` and
then along `b`, after `trivialHom 1`. -/
lemma trivialOverMapPullbackIso_hom_comp_overMapPullbackCompSymm_hom_app (a : V ⟶ U) (b : W ⟶ V)
    (x : X.sheaf.obj.obj (op U)) (y : X.sheaf.obj.obj (op V)) (z z' : X.sheaf.obj.obj (op W))
    (hy : X.sheaf.obj.map a.op x = y) (hz : X.sheaf.obj.map (b ≫ a).op x = z)
    (hz' : X.sheaf.obj.map b.op y = z') (h' : (1 : G.obj.obj (op W)) • z = z') :
    (trivialOverMapPullbackIso (b ≫ a) x z hz).hom ≫
        (overMapPullbackCompSymm X a b (b ≫ a) rfl).hom.app (trivial X x) =
      trivialHom 1 h' ≫ (trivialOverMapPullbackIso b y z' hz').hom ≫
        (overMapPullback b).map (trivialOverMapPullbackIso a x y hy).hom := by
  refine hom_ext (Torsor.hom_ext ?_)
  ext ⟨T⟩ p
  obtain ⟨p, rfl⟩ : ∃ q : G.obj.obj (op T.left), (show (trivial X z).torsor.sheaf.obj.obj (op T)
    from q) = p := ⟨p, rfl⟩
  have e := Torsor.overMapPullbackCompSymm_hom_app_hom (G := G) a b (b ≫ a) rfl
    (Torsor.trivial (G.over U))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom e)
    (op T)) p).trans ?_
  rw [GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a (b ≫ a) rfl]
  -- The sections of the trivial torsor are those of `G`; `trivialHom 1` multiplies by `1⁻¹`.
  change G.obj.map (𝟙 T.left).op p = p * G.obj.map T.hom.op 1⁻¹
  simp

/-- A torsor with a map to `X` that has a section `s` over the terminal object `Over.mk (𝟙 U)` is
the trivial torsor with the orbit map of the image of `s` in `X`. -/
lemma nonempty_trivial_iso_of_section (A : TorsorWithMap X U)
    (s : A.torsor.sheaf.obj.obj (op (Over.mk (𝟙 U)))) :
    Nonempty (trivial X (show X.sheaf.obj.obj (op U) from A.hom.hom.app _ s) ≅ A) := by
  let σ : A.torsor.sheaf.obj.sections := ⟨fun T ↦ A.torsor.sheaf.obj.map
    (Over.mkIdTerminal.from T.unop).op s, fun {T T'} a ↦ by
      rw [← Functor.map_comp_apply]
      exact congrArg (fun b ↦ A.torsor.sheaf.obj.map b s)
        (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _))⟩
  let f := (Torsor.trivialHomEquiv A.torsor).symm σ
  have hf : IsIso f := IsGroupoid.all_isIso f
  refine ⟨isoMk ⟨f, @inv _ _ _ _ f hf, @IsIso.hom_inv_id _ _ _ _ f hf,
    @IsIso.inv_hom_id _ _ _ _ f hf⟩ ?_⟩
  ext ⟨T⟩ (g : G.obj.obj (op T.left))
  refine (congrArg (A.hom.hom.app (op T))
    (Torsor.trivialHomEquiv_symm_apply_hom_app A.torsor σ (op T) g)).trans ?_
  -- A section `g` of `G.over U` acts on the section `σ` of the torsor of `A`.
  change A.hom.hom.app (op T) ((show (G.over U).obj.obj (op T) from g) •
      A.torsor.sheaf.obj.map (Over.mkIdTerminal.from T).op s) =
    g • X.sheaf.obj.map T.hom.op (A.hom.hom.app _ s)
  rw [A.map_smul, NatTrans.naturality_apply]
  exact congrArg (fun y : X.sheaf.obj.obj (op T.left) ↦ g • y)
    ((Sheaf.over_obj_map_apply X.sheaf _ _).trans
    (by rw [Quiver.Hom.unop_op, Over.mkIdTerminal_from_left]))

end Trivial

end TorsorWithMap

open TorsorWithMap

/-- **The pseudofunctor of torsors with a map to `X`**: its fibre over `U` is the groupoid of
torsors under `G.over U` with an equivariant map to `X.over U`, and its pullback along `V ⟶ U` is
the restriction `TorsorWithMap.overMapPullback`. It lies over the pseudofunctor of torsors
(`MulActionSheaf.torsorWithMapForget`). -/
-- The body is exposed so that the fibre over `U` is definitionally `TorsorWithMap X U.as.unop`.
@[expose] def torsorWithMapPseudofunctor :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v w, max u v (w + 1)} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun U ↦ Cat.of (TorsorWithMap X U.unop))
    (fun f ↦ TorsorWithMap.overMapPullback f.unop)
    (fun U ↦ TorsorWithMap.overMapPullbackId X U.unop)
    (fun f g fg h ↦ TorsorWithMap.overMapPullbackCompSymm X f.unop g.unop fg.unop (by simp [← h]))
    (fun f g h fg gh fgh hfg hgh hfgh A ↦ TorsorWithMap.overMapPullbackCompSymm_assoc f.unop
      g.unop h.unop fg.unop gh.unop fgh.unop (Quiver.Hom.op_inj hfg) (Quiver.Hom.op_inj hgh)
      (Quiver.Hom.op_inj hfgh) A)
    (fun f A ↦ TorsorWithMap.overMapPullbackCompSymm_comp_id f.unop A)
    (fun f A ↦ TorsorWithMap.overMapPullbackCompSymm_id_comp f.unop A)

/-- The fibre over `U` is the groupoid of torsors under `G.over U` with a map to `X.over U`. -/
@[simp]
lemma torsorWithMapPseudofunctor_obj (U : LocallyDiscrete Cᵒᵖ) :
    (torsorWithMapPseudofunctor X).obj U = Cat.of (TorsorWithMap X U.as.unop) :=
  (rfl)

instance (U : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((torsorWithMapPseudofunctor X).obj U) :=
  inferInstanceAs (IsGroupoid (TorsorWithMap X U.as.unop))

/-- Composition in the fibres of the pseudofunctor of torsors with a map to `X` is the composition
of their morphisms of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_comp_hom {U : LocallyDiscrete Cᵒᵖ}
    {A B D : (torsorWithMapPseudofunctor X).obj U} (f : A ⟶ B) (g : B ⟶ D) :
    TorsorWithMap.Hom.hom (U := U.as.unop) (f ≫ g) =
      TorsorWithMap.Hom.hom (U := U.as.unop) f ≫ TorsorWithMap.Hom.hom (U := U.as.unop) g :=
  (rfl)

/-- The pullback functors are the restrictions of torsors with a map to `X`. -/
@[simp]
lemma torsorWithMapPseudofunctor_map_toFunctor {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V) :
    ((torsorWithMapPseudofunctor X).map f).toFunctor = TorsorWithMap.overMapPullback f.as.unop :=
  (rfl)

/-- The pullback of a morphism of torsors with a map to `X` lies over the pullback of its
underlying morphism of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_map_toFunctor_map_hom {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    {A B : TorsorWithMap X U.as.unop} (φ : A ⟶ B) :
    (((torsorWithMapPseudofunctor X).map f).toFunctor.map φ).hom =
      ((torsorPseudofunctor G).map f).toFunctor.map φ.hom :=
  (rfl)

/-- The unit isomorphisms lie over those of the pseudofunctor of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapId_hom_app_hom (U : LocallyDiscrete Cᵒᵖ)
    (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapId U).hom.toNatTrans.app A).hom =
      ((torsorPseudofunctor G).mapId U).hom.toNatTrans.app A.torsor :=
  (rfl)

/-- The inverses of the unit isomorphisms lie over those of the pseudofunctor of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapId_inv_app_hom (U : LocallyDiscrete Cᵒᵖ)
    (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapId U).inv.toNatTrans.app A).hom =
      ((torsorPseudofunctor G).mapId U).inv.toNatTrans.app A.torsor :=
  (rfl)

/-- The composition isomorphisms lie over those of the pseudofunctor of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapComp'_hom_app_hom {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapComp' f g fg h).hom.toNatTrans.app A).hom =
      ((torsorPseudofunctor G).mapComp' f g fg h).hom.toNatTrans.app A.torsor := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- The inverses of the composition isomorphisms lie over those of the pseudofunctor of
torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapComp'_inv_app_hom {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (fg : U ⟶ W) (h : f ≫ g = fg) (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapComp' f g fg h).inv.toNatTrans.app A).hom =
      ((torsorPseudofunctor G).mapComp' f g fg h).inv.toNatTrans.app A.torsor := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- The ordinary composition isomorphisms lie over those of the pseudofunctor of torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapComp_hom_app_hom {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapComp f g).hom.toNatTrans.app A).hom =
      ((torsorPseudofunctor G).mapComp f g).hom.toNatTrans.app A.torsor := by
  simpa only [Pseudofunctor.mapComp'_eq_mapComp] using
    torsorWithMapPseudofunctor_mapComp'_hom_app_hom X f g (f ≫ g) rfl A

/-- The inverses of the ordinary composition isomorphisms lie over those of the pseudofunctor of
torsors. -/
@[simp]
lemma torsorWithMapPseudofunctor_mapComp_inv_app_hom {U V W : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) (A : TorsorWithMap X U.as.unop) :
    (((torsorWithMapPseudofunctor X).mapComp f g).inv.toNatTrans.app A).hom =
      ((torsorPseudofunctor G).mapComp f g).inv.toNatTrans.app A.torsor := by
  simpa only [Pseudofunctor.mapComp'_eq_mapComp] using
    torsorWithMapPseudofunctor_mapComp'_inv_app_hom X f g (f ≫ g) rfl A

/-- **Forgetting the map to `X`**: the strong transformation from the pseudofunctor of torsors
with a map to `X` to the pseudofunctor of torsors, with identity naturality isomorphisms. -/
-- The body is exposed so that the components send a torsor with a map to its torsor by definition,
-- which the descent data of torsors with a map use.
@[expose] def torsorWithMapForget :
    Pseudofunctor.StrongTrans (torsorWithMapPseudofunctor X) (torsorPseudofunctor G) where
  app U := (toTorsor X U.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (overMapPullbackCompToTorsor f.as.unop)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete
    (torsorWithMapPseudofunctor X) (torsorPseudofunctor G)
    (fun U ↦ (toTorsor X U.as.unop).toCatHom)
    (fun f ↦ Cat.Hom.isoMk (overMapPullbackCompToTorsor f.as.unop)) η
  naturality_id U := by
    ext A
    exact (torsorWithMapPseudofunctor_mapId_hom_app_hom X U A).symm
  naturality_comp f g := by
    ext A
    exact (torsorWithMapPseudofunctor_mapComp_hom_app_hom X f g A).symm

/-- The components of the forgetful strong transformation send a torsor with a map to `X` to its
torsor. -/
@[simp]
lemma torsorWithMapForget_app_toFunctor (U : LocallyDiscrete Cᵒᵖ) :
    ((torsorWithMapForget X).app U).toFunctor = toTorsor X U.as.unop :=
  (rfl)

/-- The naturality isomorphisms of the forgetful strong transformation are identities. -/
@[simp]
lemma torsorWithMapForget_naturality_hom_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (A : TorsorWithMap X U.as.unop) :
    ((torsorWithMapForget X).naturality f).hom.toNatTrans.app A =
      𝟙 ((Torsor.overMapPullback f.as.unop).obj A.torsor) :=
  (rfl)

/-- The inverse naturality isomorphisms of the forgetful strong transformation are identities. -/
@[simp]
lemma torsorWithMapForget_naturality_inv_toNatTrans_app {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V)
    (A : TorsorWithMap X U.as.unop) :
    ((torsorWithMapForget X).naturality f).inv.toNatTrans.app A =
      𝟙 ((Torsor.overMapPullback f.as.unop).obj A.torsor) :=
  (rfl)

end CategoryTheory.Sheaf.MulActionSheaf
