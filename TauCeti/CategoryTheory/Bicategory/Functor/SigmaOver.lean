/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Extending a pseudofunctor on a slice to the whole category

Let `F` be a `Cat`-valued pseudofunctor on `LocallyDiscrete (Over S)ᵒᵖ`. This file constructs
the pseudofunctor `CategoryTheory.Pseudofunctor.sigmaOver F` on `LocallyDiscrete Cᵒᵖ` whose
fibre over `T` has as objects the pairs of a morphism `a : T ⟶ S` and an object of the fibre
of `F` over `Over.mk a`; a morphism `(a, x) ⟶ (b, y)` exists only when `a = b` and is then a
morphism of `F` over `Over.mk a`. Pullback along `g : T' ⟶ T` sends `(a, x)` to `(g ≫ a, g^* x)`.

This is the passage from a fibred category over `C/S` to a fibred category over `C`, by
composing with the forgetful functor `C/S ⥤ C`. For a group scheme `G` over `S`, applied to the
pseudofunctor of `G_T`-torsors on `Sch/S` it gives a pseudofunctor on all schemes whose fibre over
`T` consists of a morphism `T ⟶ S` and a `G_T`-torsor: the fibres of the classifying stack `BG`.

## Main declarations

* `CategoryTheory.Pseudofunctor.sigmaOver.Obj`: the objects of the fibre over `T`.
* `CategoryTheory.Pseudofunctor.sigmaOver.ι`: the fully faithful inclusion of the fibre of `F`
  over `Over.mk a` into the fibre of `sigmaOver F` over `T`.
* `CategoryTheory.Pseudofunctor.sigmaOver.map`: pullback along a morphism of `C`.
* `CategoryTheory.Pseudofunctor.sigmaOver`: the pseudofunctor itself; its fibres are groupoids
  when those of `F` are.
* `CategoryTheory.Pseudofunctor.sigmaOver.ιStrongTrans`: the inclusions `ι` form a strong
  transformation from `F` to the restriction of `sigmaOver F` to `Over S`.

## References

* The Stacks Project, *Categories*, Section *Fibred categories*
  ([Tag 02XJ](https://stacks.math.columbia.edu/tag/02XJ)), for fibred categories over a slice
  `C/S` regarded as fibred categories over `C`.
-/

public noncomputable section

universe v' u' v u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] {S : C} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'})

namespace sigmaOver

/-- The pullback functor of `F` along a morphism `φ` of `Over S`. -/
abbrev pull {X Y : Over S} (φ : X ⟶ Y) : F.obj (.mk (op Y)) ⥤ F.obj (.mk (op X)) :=
  (F.map φ.op.toLoc).toFunctor

/-- The morphism `Over.mk a ⟶ Over.mk b` of `Over S` with underlying morphism `𝟙 T`, for
`a = b`. -/
abbrev vert {T : C} {a b : T ⟶ S} (h : a = b) : Over.mk a ⟶ Over.mk b :=
  Over.homMk (𝟙 T) (by simp [h])

@[simp]
lemma vert_left {T : C} {a b : T ⟶ S} (h : a = b) : (vert h).left = 𝟙 T := rfl

@[simp]
lemma vert_comp_vert {T : C} {a b c : T ⟶ S} (h₁ : a = b) (h₂ : b = c) :
    vert h₁ ≫ vert h₂ = vert (h₁.trans h₂) := by
  ext; simp

lemma vert_rfl {T : C} (a : T ⟶ S) : vert (rfl : a = a) = 𝟙 (Over.mk a) := by
  ext; simp

/-- The comparison `F(φ) ≅ F(ψ)` for two equal morphisms of `Over S`. -/
def eqIso {X Y : Over S} {φ ψ : X ⟶ Y} (h : φ = ψ) (y : F.obj (.mk (op Y))) :
    (pull F φ).obj y ≅ (pull F ψ).obj y :=
  eqToIso (by rw [h])

/-- The comparison `eqIso` for a reflexive equality is the identity. -/
@[simp]
lemma eqIso_refl {X Y : Over S} (φ : X ⟶ Y) (h : φ = φ) (y : F.obj (.mk (op Y))) :
    eqIso F h y = Iso.refl _ :=
  eqToIso_refl _

/-- An object of the fibre over `T` of `sigmaOver F`: a morphism `T ⟶ S` and an object of `F`
over it. -/
structure Obj (T : C) where
  /-- The morphism to `S`. -/
  base : T ⟶ S
  /-- The object of `F` over `base`. -/
  fiber : F.obj (.mk (op (Over.mk base)))

variable {F}

/-- A morphism of the fibre of `sigmaOver F` over `T`: the morphisms to `S` agree, and a morphism
of `F` over this common morphism. -/
structure Hom {T : C} (X Y : Obj F T) where
  /-- The morphisms to `S` agree. -/
  base_eq : X.base = Y.base
  /-- The morphism of the fibre of `F`. -/
  fiber : X.fiber ⟶ (pull F (vert base_eq)).obj Y.fiber

@[ext]
lemma Hom.ext' {T : C} {X Y : Obj F T} {φ ψ : Hom X Y} (h : φ.fiber = ψ.fiber) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

variable (F) in
/-- The comparison `F(χ) ≅ F(ψ) ⋙ F(φ)`, pulled back first along `ψ`, for a factorization
`φ ≫ ψ = χ` in `Over S`. -/
def pullComp {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z) (h : φ ≫ ψ = χ)
    (z : F.obj (.mk (op Z))) : (pull F χ).obj z ≅ (pull F φ).obj ((pull F ψ).obj z) :=
  F.compIso ψ.op φ.op χ.op (by rw [← op_comp, h]) z

variable (F) in
/-- The comparison `F(e) ≅ 𝟭` for a morphism `e` of `Over S` equal to an identity. -/
def pullId {X : Over S} (e : X ⟶ X) (h : e = 𝟙 X) (x : F.obj (.mk (op X))) :
    (pull F e).obj x ≅ x :=
  (Cat.Hom.toNatIso (F.mapId' e.op.toLoc (by rw [h]; rfl))).app x

variable (F) in
/-- The morphism `pullComp` is a component of the composition comparison of `F`. -/
lemma pullComp_hom {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z) (h : φ ≫ ψ = χ)
    (z : F.obj (.mk (op Z))) :
    (pullComp F φ ψ χ h z).hom = (F.mapComp' ψ.op.toLoc φ.op.toLoc χ.op.toLoc
      (by rw [← h]; rfl)).hom.toNatTrans.app z :=
  F.compIso_hom _ _ _ _ z

variable (F) in
/-- The inverse of `pullComp` is a component of the composition comparison of `F`. -/
lemma pullComp_inv {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z) (h : φ ≫ ψ = χ)
    (z : F.obj (.mk (op Z))) :
    (pullComp F φ ψ χ h z).inv = (F.mapComp' ψ.op.toLoc φ.op.toLoc χ.op.toLoc
      (by rw [← h]; rfl)).inv.toNatTrans.app z :=
  F.compIso_inv _ _ _ _ z

variable (F) in
/-- The morphism `pullId` is a component of the unit comparison of `F`. -/
lemma pullId_hom {X : Over S} (e : X ⟶ X) (h : e = 𝟙 X) (x : F.obj (.mk (op X))) :
    (pullId F e h x).hom = (F.mapId' e.op.toLoc (by rw [h]; rfl)).hom.toNatTrans.app x :=
  (rfl)

variable (F) in
/-- The inverse of `pullId` is a component of the unit comparison of `F`. -/
lemma pullId_inv {X : Over S} (e : X ⟶ X) (h : e = 𝟙 X) (x : F.obj (.mk (op X))) :
    (pullId F e h x).inv = (F.mapId' e.op.toLoc (by rw [h]; rfl)).inv.toNatTrans.app x :=
  (rfl)

variable (F) in
@[reassoc]
lemma pullId_hom_naturality {X : Over S} (e : X ⟶ X) (h : e = 𝟙 X) {x y : F.obj (.mk (op X))}
    (f : x ⟶ y) : (pull F e).map f ≫ (pullId F e h y).hom = (pullId F e h x).hom ≫ f :=
  (Cat.Hom.toNatIso (F.mapId' e.op.toLoc (by rw [h]; rfl))).hom.naturality f

variable (F) in
@[reassoc]
lemma pullId_inv_naturality {X : Over S} (e : X ⟶ X) (h : e = 𝟙 X) {x y : F.obj (.mk (op X))}
    (f : x ⟶ y) : (pullId F e h x).inv ≫ (pull F e).map f = f ≫ (pullId F e h y).inv :=
  ((Cat.Hom.toNatIso (F.mapId' e.op.toLoc (by rw [h]; rfl))).inv.naturality f).symm

variable (F) in
@[reassoc]
lemma pullComp_hom_naturality {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) {z z' : F.obj (.mk (op Z))} (f : z ⟶ z') :
    (pull F χ).map f ≫ (pullComp F φ ψ χ h z').hom =
      (pullComp F φ ψ χ h z).hom ≫ (pull F φ).map ((pull F ψ).map f) :=
  F.compIso_hom_naturality _ _ _ _ f

variable (F) in
@[reassoc]
lemma pullComp_inv_naturality {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) {z z' : F.obj (.mk (op Z))} (f : z ⟶ z') :
    (pull F φ).map ((pull F ψ).map f) ≫ (pullComp F φ ψ χ h z').inv =
      (pullComp F φ ψ χ h z).inv ≫ (pull F χ).map f :=
  F.compIso_inv_naturality _ _ _ _ f

variable (F) in
lemma pullComp_hom_of_left_eq_id {X Y : Over S} (e : X ⟶ X) (he : e = 𝟙 X) (φ : X ⟶ Y)
    (h : e ≫ φ = φ) (y : F.obj (.mk (op Y))) :
    (pullComp F e φ φ h y).hom = (pullId F e he _).inv := by
  subst he
  simp [pullComp, pullId, compIso_hom, mapId'_eq_mapId, mapComp'_comp_id_hom_app]
  rfl

variable (F) in
lemma pullComp_hom_of_right_eq_id {X Y : Over S} (φ : X ⟶ Y) (e : Y ⟶ Y) (he : e = 𝟙 Y)
    (h : φ ≫ e = φ) (y : F.obj (.mk (op Y))) :
    (pullComp F φ e φ h y).hom = (pull F φ).map (pullId F e he y).inv := by
  subst he
  simp [pullComp, pullId, compIso_hom, mapId'_eq_mapId, mapComp'_id_comp_hom_app]
  rfl

variable (F) in
/-- Associativity of `pullComp`. -/
@[reassoc]
lemma pullComp_hom_comp_map_pullComp_hom {X₀ X₁ X₂ X₃ : Over S} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
    (h : X₂ ⟶ X₃) (fg : X₀ ⟶ X₂) (gh : X₁ ⟶ X₃) (fgh : X₀ ⟶ X₃) (hfg : f ≫ g = fg)
    (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (x : F.obj (.mk (op X₃))) :
    (pullComp F f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh) x).hom ≫
        (pull F f).map (pullComp F g h gh hgh x).hom =
      (pullComp F fg h fgh hfgh x).hom ≫ (pullComp F f g fg hfg _).hom :=
  F.compIso_hom_comp_map_compIso_hom h.op g.op f.op gh.op fg.op fgh.op
    (by rw [← op_comp, hgh]) (by rw [← op_comp, hfg])
    (by rw [← op_comp, Category.comp_eq_of_comp_eq hfg hgh hfgh]) x

variable (F) in
/-- Associativity of `pullComp`, rebracketing towards `f ≫ g`. -/
@[reassoc]
lemma pullComp_hom_comp_map_pullComp_hom' {X₀ X₁ X₂ X₃ : Over S} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
    (h : X₂ ⟶ X₃) (gh : X₁ ⟶ X₃) (fgh : X₀ ⟶ X₃) (hgh : g ≫ h = gh) (hfgh' : f ≫ gh = fgh)
    (x : F.obj (.mk (op X₃))) :
    (pullComp F f gh fgh hfgh' x).hom ≫ (pull F f).map (pullComp F g h gh hgh x).hom =
      (pullComp F (f ≫ g) h fgh (by rw [Category.assoc, hgh, hfgh']) x).hom ≫
        (pullComp F f g (f ≫ g) rfl _).hom :=
  pullComp_hom_comp_map_pullComp_hom F f g h _ gh fgh rfl hgh _ x

variable (F) in
/-- Associativity of `pullComp`, rebracketing towards `g ≫ h`. -/
@[reassoc]
lemma pullComp_hom_comp_pullComp_hom {X₀ X₁ X₂ X₃ : Over S} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
    (h : X₂ ⟶ X₃) (fg : X₀ ⟶ X₂) (fgh : X₀ ⟶ X₃) (hfg : f ≫ g = fg) (hfgh : fg ≫ h = fgh)
    (x : F.obj (.mk (op X₃))) :
    (pullComp F fg h fgh hfgh x).hom ≫ (pullComp F f g fg hfg _).hom =
      (pullComp F f (g ≫ h) fgh (by rw [← Category.assoc, hfg, hfgh]) x).hom ≫
        (pull F f).map (pullComp F g h (g ≫ h) rfl x).hom :=
  (pullComp_hom_comp_map_pullComp_hom F f g h fg _ fgh hfg rfl hfgh x).symm

variable (F) in
@[reassoc]
lemma pullComp_hom_comp_map_pullComp_hom_comp_pullComp_inv {X₀ X₁ X₂ X₃ : Over S} (f : X₀ ⟶ X₁)
    (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) (fg : X₀ ⟶ X₂) (gh : X₁ ⟶ X₃) (fgh : X₀ ⟶ X₃)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh' : f ≫ gh = fgh) (x : F.obj (.mk (op X₃))) :
    (pullComp F f gh fgh hfgh' x).hom ≫ (pull F f).map (pullComp F g h gh hgh x).hom ≫
        (pullComp F f g fg hfg _).inv =
      (pullComp F fg h fgh (by rw [← hfg, Category.assoc, hgh, hfgh']) x).hom := by
  rw [pullComp_hom_comp_map_pullComp_hom_assoc F f g h fg gh fgh hfg hgh
    (by rw [← hfg, Category.assoc, hgh, hfgh']) x, Iso.hom_inv_id, Category.comp_id]

variable (F) in
@[reassoc]
lemma pullComp_hom_comp_pullComp_hom_comp_map_pullComp_inv {X₀ X₁ X₂ X₃ : Over S} (f : X₀ ⟶ X₁)
    (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) (fg : X₀ ⟶ X₂) (gh : X₁ ⟶ X₃) (fgh : X₀ ⟶ X₃)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (x : F.obj (.mk (op X₃))) :
    (pullComp F fg h fgh hfgh x).hom ≫ (pullComp F f g fg hfg _).hom ≫
        (pull F f).map (pullComp F g h gh hgh x).inv =
      (pullComp F f gh fgh (by rw [← hgh, ← Category.assoc, hfg, hfgh]) x).hom := by
  rw [← pullComp_hom_comp_map_pullComp_hom_assoc F f g h fg gh fgh hfg hgh hfgh x,
    Iso.hom_inv_id_map, Category.comp_id]

variable (F) in
/-- Cancelling a factorization `φ ≫ φ' = e` through which a composite of comparisons is routed:
the result is the single comparison for `e ≫ ψ`, followed by `m` pulled back along `e`. -/
@[reassoc]
lemma pullComp_hom_comp_map_comp_pullComp_inv {X₀ X₁ X₂ X₃ : Over S} (φ : X₀ ⟶ X₁)
    (φ' : X₁ ⟶ X₂) (ψ : X₂ ⟶ X₃) (φψ : X₁ ⟶ X₃) (χ : X₀ ⟶ X₃) (e : X₀ ⟶ X₂)
    (h₁ : φ ≫ φψ = χ) (h₂ : φ' ≫ ψ = φψ) (he : φ ≫ φ' = e) {z : F.obj (.mk (op X₃))}
    {w : F.obj (.mk (op X₂))} (m : (pull F ψ).obj z ⟶ w) :
    (pullComp F φ φψ χ h₁ z).hom ≫ (pull F φ).map ((pullComp F φ' ψ φψ h₂ z).hom ≫
        (pull F φ').map m) ≫ (pullComp F φ φ' e he w).inv =
      (pullComp F e ψ χ (by rw [← he, Category.assoc, h₂, h₁]) z).hom ≫ (pull F e).map m := by
  simp only [Functor.map_comp, Category.assoc, pullComp_inv_naturality,
    pullComp_hom_comp_map_pullComp_hom_comp_pullComp_inv_assoc]

variable (F) in
/-- Associativity of `pullComp`, for the inverses. -/
@[reassoc]
lemma map_pullComp_inv_comp_pullComp_inv {X₀ X₁ X₂ X₃ : Over S} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
    (h : X₂ ⟶ X₃) (fg : X₀ ⟶ X₂) (gh : X₁ ⟶ X₃) (fgh : X₀ ⟶ X₃) (hfg : f ≫ g = fg)
    (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (x : F.obj (.mk (op X₃))) :
    (pull F f).map (pullComp F g h gh hgh x).inv ≫
        (pullComp F f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh) x).inv =
      (pullComp F f g fg hfg _).inv ≫ (pullComp F fg h fgh hfgh x).inv :=
  F.map_compIso_inv_comp_compIso_inv h.op g.op f.op gh.op fg.op fgh.op
    (by rw [← op_comp, hgh]) (by rw [← op_comp, hfg])
    (by rw [← op_comp, Category.comp_eq_of_comp_eq hfg hgh hfgh]) x

@[simp]
lemma pullComp_vert_rfl_left {T : C} {a : T ⟶ S} {Y : Over S} (φ : Over.mk a ⟶ Y)
    (h : vert (rfl : a = a) ≫ φ = φ) (y : F.obj (.mk (op Y))) :
    pullComp F (vert rfl) φ φ h y = (pullId F _ (vert_rfl a) _).symm :=
  Iso.ext (pullComp_hom_of_left_eq_id F _ (vert_rfl a) φ h y)

@[simp]
lemma pullComp_vert_rfl_right {T : C} {a : T ⟶ S} {X : Over S} (φ : X ⟶ Over.mk a)
    (h : φ ≫ vert (rfl : a = a) = φ) (y : F.obj (.mk (op (Over.mk a)))) :
    pullComp F φ (vert rfl) φ h y = (pull F φ).mapIso (pullId F _ (vert_rfl a) y).symm :=
  Iso.ext (pullComp_hom_of_right_eq_id F φ _ (vert_rfl a) h y)

instance (T : C) : Category (Obj F T) where
  Hom := Hom
  id X := ⟨rfl, (pullId F _ (vert_rfl _) X.fiber).inv⟩
  comp {X Y Z} φ ψ := ⟨φ.base_eq.trans ψ.base_eq, φ.fiber ≫ (pull F (vert φ.base_eq)).map ψ.fiber ≫
    (pullComp F (vert φ.base_eq) (vert ψ.base_eq) (vert (φ.base_eq.trans ψ.base_eq))
      (by ext; simp) Z.fiber).inv⟩
  id_comp := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨h, φ⟩
    dsimp only at h φ
    subst h
    ext
    dsimp
    rw [pullId_inv_naturality_assoc, ← pullComp_hom_of_left_eq_id F (vert rfl) (vert_rfl a)
      (vert rfl) (by ext; simp), Iso.hom_inv_id, Category.comp_id]
  comp_id := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨h, φ⟩
    dsimp only at h φ
    subst h
    ext
    dsimp
    rw [← pullComp_hom_of_right_eq_id F (vert rfl) (vert rfl) (vert_rfl a) (by ext; simp),
      Iso.hom_inv_id, Category.comp_id]
  assoc := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ⟨d, w⟩ ⟨h₁, φ⟩ ⟨h₂, ψ⟩ ⟨h₃, χ⟩
    dsimp only at h₁ h₂ h₃ φ ψ χ
    subst h₁ h₂ h₃
    ext
    dsimp
    simp only [Category.assoc, Functor.map_comp, pullComp_inv_naturality_assoc,
      map_pullComp_inv_comp_pullComp_inv F (vert rfl) (vert rfl) (vert rfl) (vert rfl) (vert rfl)
        (vert rfl) (by ext; simp) (by ext; simp) (by ext; simp)]

variable {T : C}

@[simp]
lemma id_fiber (X : Obj F T) :
    Hom.fiber (𝟙 X) = (pullId F _ (vert_rfl _) X.fiber).inv := rfl

@[simp]
lemma comp_fiber {X Y Z : Obj F T} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    Hom.fiber (φ ≫ ψ) = Hom.fiber φ ≫ (pull F (vert (Hom.base_eq φ))).map (Hom.fiber ψ) ≫
      (pullComp F (vert (Hom.base_eq φ)) (vert (Hom.base_eq ψ))
        (vert ((Hom.base_eq φ).trans (Hom.base_eq ψ))) (by simp) Z.fiber).inv := rfl

@[ext]
lemma hom_ext {X Y : Obj F T} {φ ψ : X ⟶ Y} (h : Hom.fiber φ = Hom.fiber ψ) : φ = ψ :=
  Hom.ext' h

variable (F) in
/-- The inclusion of the fibre of `F` over `a : T ⟶ S` into the fibre of `sigmaOver F` over
`T`. -/
@[simps, expose]
def ι (a : T ⟶ S) : F.obj (.mk (op (Over.mk a))) ⥤ Obj F T where
  obj x := ⟨a, x⟩
  map φ := ⟨rfl, φ ≫ (pullId F _ (vert_rfl a) _).inv⟩
  map_id x := by ext; simp
  map_comp φ ψ := by
    ext
    simp [pullId_inv_naturality]

variable (F) in
/-- The inclusion `ι F a` is fully faithful. -/
def fullyFaithfulι (a : T ⟶ S) : (ι F a).FullyFaithful where
  preimage {x y} φ :=
    -- The inclusion keeps the fibre objects and both base maps are `a`, so proof
    -- irrelevance identifies the base equality of `φ` with `rfl`.
    (show x ⟶ (pull F (vert (rfl : a = a))).obj y from Hom.fiber φ) ≫
      (pullId F _ (vert_rfl a) _).hom
  map_preimage φ := by
    ext
    exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _))
  preimage_map φ :=
    (Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))

instance (a : T ⟶ S) : (ι F a).Full := (fullyFaithfulι F a).full
instance (a : T ⟶ S) : (ι F a).Faithful := (fullyFaithfulι F a).faithful

/-- Every morphism of the fibre of `sigmaOver F` whose component in `F` is an isomorphism is an
isomorphism. -/
lemma isIso_of_isIso_fiber {X Y : Obj F T} (φ : X ⟶ Y) [IsIso (Hom.fiber φ)] : IsIso φ := by
  obtain ⟨a, x⟩ := X
  obtain ⟨b, y⟩ := Y
  obtain ⟨h, φ⟩ := φ
  dsimp only at h φ
  subst h
  have : (⟨rfl, φ⟩ : Hom (⟨a, x⟩ : Obj F T) ⟨a, y⟩) =
      (ι F a).map (φ ≫ (pullId F _ (vert_rfl a) _).hom) := by ext; simp
  rw [this]
  have : IsIso φ := ‹_›
  exact (ι F a).map_isIso _

/-- An isomorphism of the fibre of `sigmaOver F` from an isomorphism in the fibre of `F`. -/
def isoMk {X Y : Obj F T} (h : X.base = Y.base) (e : X.fiber ≅ (pull F (vert h)).obj Y.fiber) :
    X ≅ Y :=
  @asIso _ _ _ _ (⟨h, e.hom⟩ : Hom X Y) (isIso_of_isIso_fiber _)

@[simp]
lemma isoMk_hom {X Y : Obj F T} (h : X.base = Y.base)
    (e : X.fiber ≅ (pull F (vert h)).obj Y.fiber) : (isoMk h e).hom = ⟨h, e.hom⟩ := (rfl)

/-- The forward fibre component of `isoMk`, with the transport fixed by `h`. -/
@[simp]
lemma isoMk_hom_fiber {X Y : Obj F T} (h : X.base = Y.base)
    (e : X.fiber ≅ (pull F (vert h)).obj Y.fiber) : Hom.fiber (isoMk h e).hom = e.hom := (rfl)

/-- The inverse uses the comparison for the two vertical maps before pulling back `e.inv`. -/
@[simp]
lemma isoMk_inv {X Y : Obj F T} (h : X.base = Y.base)
    (e : X.fiber ≅ (pull F (vert h)).obj Y.fiber) :
    (isoMk h e).inv = ⟨h.symm, (pullId F _ (vert_rfl Y.base) Y.fiber).inv ≫
      (pullComp F (vert h.symm) (vert h) (vert rfl) (by simp) Y.fiber).hom ≫
      (pull F (vert h.symm)).map e.inv⟩ := by
  obtain ⟨a, x⟩ := X
  obtain ⟨b, y⟩ := Y
  dsimp only at h
  subst h
  apply Iso.inv_ext
  apply hom_ext
  simp only [comp_fiber, id_fiber, isoMk_hom_fiber, pullComp_vert_rfl_left, Iso.symm_inv,
    Iso.symm_hom, pullId_hom_naturality, Iso.hom_inv_id_assoc, pullId_inv_naturality]

/-- The inverse fibre component of `isoMk`, with the transport fixed by `h.symm`. -/
@[simp]
lemma isoMk_inv_fiber {X Y : Obj F T} (h : X.base = Y.base)
    (e : X.fiber ≅ (pull F (vert h)).obj Y.fiber) :
    Hom.fiber (isoMk h e).inv = (pullId F _ (vert_rfl Y.base) Y.fiber).inv ≫
      (pullComp F (vert h.symm) (vert h) (vert rfl) (by simp) Y.fiber).hom ≫
      (pull F (vert h.symm)).map e.inv := by
  let fiber (φ : Y ⟶ X) : Y.fiber ⟶ (pull F (vert h.symm)).obj X.fiber := Hom.fiber φ
  exact congrArg fiber (isoMk_inv h e)

/-- If the fibres of `F` are groupoids, so are the fibres of `sigmaOver F`. -/
instance [∀ X, IsGroupoid (F.obj X)] : IsGroupoid (Obj F T) where
  all_isIso φ := isIso_of_isIso_fiber φ

/-- The morphism `Over.mk (g ≫ a) ⟶ Over.mk a` of `Over S` with underlying morphism `g`. -/
abbrev lift {T' : C} (g : T' ⟶ T) (a : T ⟶ S) : Over.mk (g ≫ a) ⟶ Over.mk a :=
  Over.homMk g

variable (F) in
/-- The pullback functor of `sigmaOver F` along `g : T' ⟶ T`. -/
@[simps, reducible, expose]
def map {T' : C} (g : T' ⟶ T) : Obj F T ⥤ Obj F T' where
  obj X := ⟨g ≫ X.base, (pull F (lift g X.base)).obj X.fiber⟩
  map {X Y} φ := ⟨congrArg (g ≫ ·) (Hom.base_eq φ), (pull F (lift g X.base)).map (Hom.fiber φ) ≫
    (pullComp F (lift g X.base) (vert (Hom.base_eq φ)) (Over.homMk g (by simp [Hom.base_eq φ]))
      (by ext; simp) Y.fiber).inv ≫
    (pullComp F (vert (congrArg (g ≫ ·) (Hom.base_eq φ))) (lift g Y.base)
      (Over.homMk g (by simp [Hom.base_eq φ])) (by ext; simp) Y.fiber).hom⟩
  map_id X := by
    ext
    simp
  map_comp {X Y Z} φ ψ := by
    obtain ⟨a, x⟩ := X
    obtain ⟨b, y⟩ := Y
    obtain ⟨c, z⟩ := Z
    obtain ⟨h₁, φ⟩ := φ
    obtain ⟨h₂, ψ⟩ := ψ
    dsimp only at h₁ h₂ φ ψ
    subst h₁ h₂
    ext
    dsimp only [comp_fiber]
    simp only [Functor.map_comp, Category.assoc,
      pullComp_vert_rfl_left, pullComp_vert_rfl_right, Iso.symm_hom, Iso.symm_inv,
      Functor.mapIso_inv]
    simp only [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.comp_id]
    -- `erw`: the source object of the morphism is `(pull F (lift g a)).obj x`, which only
    -- matches the lemma up to unfolding `pull` along `vert rfl ≫ lift g a = lift g a`.
    erw [pullId_inv_naturality F (vert rfl) (vert_rfl (g ≫ a))]
    simp only [← Functor.map_comp_assoc]
    congr 2
    rw [← pullId_hom_naturality, Functor.map_comp, Category.assoc]

/-- Precomposing with the image under `ι` of a morphism of `F` precomposes the morphism of `F`. -/
lemma ι_map_comp_fiber {T : C} {a : T ⟶ S} {x y : F.obj (.mk (op (Over.mk a)))} (m : x ⟶ y)
    {Z : Obj F T} (φ : (ι F a).obj y ⟶ Z) :
    Hom.fiber ((ι F a).map m ≫ φ) = m ≫ Hom.fiber φ := by
  have key {b : T ⟶ S} (h : a = b) {z : F.obj (.mk (op (Over.mk b)))}
      (p : y ⟶ (pull F (vert h)).obj z) :
      (m ≫ (pullId F (vert rfl) (vert_rfl a) y).inv) ≫ (pull F (vert rfl)).map p ≫
        (pullComp F (vert rfl) (vert h) (vert h) (by simp) z).inv = m ≫ p := by
    rw [pullComp_vert_rfl_left, Category.assoc, pullId_inv_naturality_assoc, Iso.symm_inv,
      Iso.inv_hom_id, Category.comp_id]
  rw [comp_fiber, ι_map_fiber]
  -- `((ι F a).obj y).base` and `((ι F a).obj y).fiber` are `a` and `y` by definition (`ι_obj_base`,
  -- `ι_obj_fiber`). They occur in the types of the morphisms, so they cannot be rewritten.
  exact key (Hom.base_eq φ) (Hom.fiber φ)

/-- Postcomposing with the image under `ι` of a morphism of `F` postcomposes the morphism of `F`
with its pullback along the vertical morphism. -/
lemma comp_ι_map_fiber {T : C} {a : T ⟶ S} {x y : F.obj (.mk (op (Over.mk a)))} (m : x ⟶ y)
    {Z : Obj F T} (φ : Z ⟶ (ι F a).obj x) :
    Hom.fiber (φ ≫ (ι F a).map m) = Hom.fiber φ ≫ (pull F (vert (Hom.base_eq φ))).map m := by
  have key {b : T ⟶ S} (h : b = a) {z : F.obj (.mk (op (Over.mk b)))}
      (p : z ⟶ (pull F (vert h)).obj x) :
      p ≫ (pull F (vert h)).map (m ≫ (pullId F (vert rfl) (vert_rfl a) y).inv) ≫
        (pullComp F (vert h) (vert rfl) (vert h) (by simp) y).inv =
          p ≫ (pull F (vert h)).map m := by
    rw [pullComp_vert_rfl_right, Functor.mapIso_inv, Iso.symm_inv, ← Functor.map_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [comp_fiber, ι_map_fiber]
  -- `((ι F a).obj x).base` and `((ι F a).obj x).fiber` are `a` and `x` by definition (`ι_obj_base`,
  -- `ι_obj_fiber`). They occur in the types of the morphisms, so they cannot be rewritten.
  exact key (Hom.base_eq φ) (Hom.fiber φ)

/-- Pulling back the image under `ι` of a morphism of `F` gives the image of its pullback. -/
-- The functor `map F g` is reducible, so `simp` unfolds the left-hand side unless it tries this
-- lemma before simplifying the subterms.
@[simp↓]
lemma map_map_ι_map {T T' : C} (g : T' ⟶ T) {a : T ⟶ S} {x y : F.obj (.mk (op (Over.mk a)))}
    (m : x ⟶ y) :
    (map F g).map ((ι F a).map m) = (ι F (g ≫ a)).map ((pull F (lift g a)).map m) := by
  have key : (pull F (lift g a)).map (m ≫ (pullId F (vert rfl) (vert_rfl a) y).inv) ≫
      (pullComp F (lift g a) (vert rfl) (lift g a) (by ext; simp) y).inv ≫
        (pullComp F (vert rfl) (lift g a) (lift g a) (by ext; simp) y).hom =
      (pull F (lift g a)).map m ≫ (pullId F (vert rfl) (vert_rfl (g ≫ a)) _).inv := by
    rw [pullComp_vert_rfl_right, pullComp_vert_rfl_left, Functor.mapIso_inv, Iso.symm_inv,
      Iso.symm_hom, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine hom_ext ?_
  rw [map_map_fiber, ι_map_fiber, ι_map_fiber]
  -- The bases and fibres of `(ι F a).obj x` and of its pullback are those in `key` by definition
  -- (`ι_obj_base`, `ι_obj_fiber`, `map_obj_base`, `map_obj_fiber`). They occur in the types of the
  -- morphisms, so they cannot be rewritten.
  exact key

variable (F) in
/-- The unit isomorphism of `sigmaOver F`. -/
def mapId (T : C) : map F (𝟙 T) ≅ 𝟭 (Obj F T) :=
  NatIso.ofComponents (fun X ↦ isoMk (Category.id_comp X.base) (Iso.refl _)) (by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨h, φ⟩
    dsimp only at h φ
    subst h
    ext
    dsimp only [comp_fiber, map_obj_base, map_obj_fiber, NatTrans.id_app, Functor.id_obj,
      Functor.id_map, map_map_fiber]
    simp)

variable (F) in
/-- The composition isomorphism of `sigmaOver F`, for a factorization `g ≫ f = fg`. -/
def mapComp {T T' T'' : C} (f : T' ⟶ T) (g : T'' ⟶ T') (fg : T'' ⟶ T) (h : g ≫ f = fg) :
    map F fg ≅ map F f ⋙ map F g :=
  NatIso.ofComponents (fun X ↦ isoMk (by simp [← h])
    (pullComp F (vert (by simp [← h]) ≫ lift g (f ≫ X.base)) (lift f X.base) (lift fg X.base)
      (by ext; simp [← h]) X.fiber ≪≫
      pullComp F (vert (by simp [← h])) (lift g (f ≫ X.base)) _ rfl _)) (by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨h', φ⟩
    dsimp only at h' φ
    subst h' h
    ext
    simp [pullComp_hom_naturality_assoc, pullComp_hom_naturality, pullId_hom_naturality_assoc,
      pullId_hom_naturality])

@[simp]
lemma mapId_hom_app_fiber (T : C) (X : Obj F T) :
    Hom.fiber ((mapId F T).hom.app X) = 𝟙 ((pull F (lift (𝟙 T) X.base)).obj X.fiber) := (rfl)

/-- The inverse unit uses the inverse unit of `F` followed by the comparison for the two
vertical maps. -/
@[simp]
lemma mapId_inv_app_fiber (T : C) (X : Obj F T) :
    Hom.fiber ((mapId F T).inv.app X) =
      (pullId F _ (vert_rfl X.base) X.fiber).inv ≫
        (pullComp F (vert (Category.id_comp X.base).symm) (vert (Category.id_comp X.base))
          (vert rfl) (by simp) X.fiber).hom := by
  dsimp only [mapId, NatIso.ofComponents]
  simp only [isoMk_inv_fiber, Iso.refl_inv, Functor.id_obj]
  rw [Functor.map_id, Category.comp_id]

@[simp]
lemma mapComp_hom_app_fiber {T T' T'' : C} (f : T' ⟶ T) (g : T'' ⟶ T') (fg : T'' ⟶ T)
    (h : g ≫ f = fg) (X : Obj F T) :
    Hom.fiber ((mapComp F f g fg h).hom.app X) =
      (pullComp F (vert (by simp [← h]) ≫ lift g (f ≫ X.base)) (lift f X.base) (lift fg X.base)
        (by ext; simp [← h]) X.fiber).hom ≫
      (pullComp F (vert (by simp [← h])) (lift g (f ≫ X.base)) _ rfl _).hom := (rfl)

/-- The inverse composition comparison pulls back the two inverse fibre comparisons. -/
@[simp]
lemma mapComp_inv_app_fiber {T T' T'' : C} (f : T' ⟶ T) (g : T'' ⟶ T') (fg : T'' ⟶ T)
    (h : g ≫ f = fg) (X : Obj F T) :
    let hX : fg ≫ X.base = g ≫ f ≫ X.base := by simp [← h]
    Hom.fiber ((mapComp F f g fg h).inv.app X) =
      (pullId F _ (vert_rfl _) _).inv ≫
      (pullComp F (vert hX.symm) (vert hX) (vert rfl) (by simp) _).hom ≫
      (pull F (vert hX.symm)).map
        ((pullComp F (vert hX) (lift g (f ≫ X.base)) _ rfl _).inv ≫
          (pullComp F (vert hX ≫ lift g (f ≫ X.base)) (lift f X.base) (lift fg X.base)
            (by ext; simp [← h]) X.fiber).inv) := by
  dsimp only [mapComp, NatIso.ofComponents]
  simp only [isoMk_inv_fiber, Iso.trans_inv]
  rfl

variable (F) in
lemma pullComp_congr {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ χ' : X ⟶ Z) (h : φ ≫ ψ = χ)
    (hχ : χ = χ') (z : F.obj (.mk (op Z))) :
    pullComp F φ ψ χ h z = eqIso F hχ z ≪≫ pullComp F φ ψ χ' (h.trans hχ) z := by
  subst hχ
  ext
  simp [eqIso]

@[reassoc (attr := simp)]
lemma pullId_inv_comp_eqIso_hom {X : Over S} (e e' : X ⟶ X) (he : e = 𝟙 X) (hee' : e = e')
    (he' : e' = 𝟙 X) (x : F.obj (.mk (op X))) :
    (pullId F e he x).inv ≫ (eqIso F hee' x).hom = (pullId F e' he' x).inv := by
  subst hee'
  simp [eqIso]

variable (F) in
/-- Associativity of the composition isomorphisms of `sigmaOver F`. -/
lemma mapComp_hom_app_comp_map_mapComp_hom_app {T₀ T₁ T₂ T₃ : C} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (h : T₃ ⟶ T₂) (fg : T₂ ⟶ T₀) (gh : T₃ ⟶ T₁) (fgh : T₃ ⟶ T₀) (hfg : g ≫ f = fg)
    (hgh : h ≫ g = gh) (hfgh : h ≫ fg = fgh) (hfgh' : gh ≫ f = fgh) (X : Obj F T₀) :
    (mapComp F fg h fgh hfgh).hom.app X ≫ (map F h).map ((mapComp F f g fg hfg).hom.app X) =
      (mapComp F f gh fgh hfgh').hom.app X ≫ (mapComp F g h gh hgh).hom.app ((map F f).obj X) := by
  subst hfg hgh hfgh
  obtain ⟨a, x⟩ := X
  ext
  simp only [Functor.comp_obj, mapComp_hom_app_fiber, comp_fiber, Functor.map_comp,
    Category.assoc, ← pullComp_hom_naturality_assoc, pullComp_hom_comp_map_pullComp_hom'_assoc,
    pullComp_hom_comp_pullComp_hom_comp_map_pullComp_inv_assoc]
  -- Both sides are now chains of comparisons bracketed to the left. Rebracketing them to the
  -- right leaves the same shape on both sides, up to the intermediate vertical maps, which
  -- `pullComp_hom_comp_map_comp_pullComp_inv` cancels.
  simp only [pullComp_hom_comp_pullComp_hom_assoc, ← Functor.map_comp, ← Functor.map_comp_assoc,
    pullComp_hom_comp_pullComp_hom, pullComp_hom_comp_map_comp_pullComp_inv]

variable (F) in
/-- Left unitality of the composition isomorphisms of `sigmaOver F`. -/
lemma mapComp_hom_app_comp_map_mapId_hom_app {T₀ T₁ : C} (f : T₁ ⟶ T₀) (hf : f ≫ 𝟙 T₀ = f)
    (X : Obj F T₀) :
    (mapComp F (𝟙 T₀) f f hf).hom.app X ≫ (map F f).map ((mapId F T₀).hom.app X) = 𝟙 _ := by
  obtain ⟨a, x⟩ := X
  ext
  simp only [Functor.id_obj, Functor.comp_obj, mapId_hom_app_fiber, comp_fiber,
    mapComp_hom_app_fiber, Functor.map_id, Category.id_comp, Functor.map_comp, Category.assoc,
    id_fiber]
  let m : Over.mk (f ≫ 𝟙 _ ≫ a) ⟶ Over.mk a := Over.homMk f (by simp)
  rw [pullComp_hom_comp_pullComp_hom_comp_map_pullComp_inv_assoc F _ _ _ _ m _ _
      (by ext; simp [m]) _,
    pullComp_hom_comp_map_pullComp_hom_comp_pullComp_inv F _ _ _ (vert (rfl : f ≫ a = f ≫ a))
      m _ (by ext; simp) (by ext; simp [m]) (by ext; simp [m])]
  simp

variable (F) in
/-- Right unitality of the composition isomorphisms of `sigmaOver F`. -/
lemma mapComp_hom_app_comp_mapId_hom_app {T₀ T₁ : C} (f : T₁ ⟶ T₀) (hf : 𝟙 T₁ ≫ f = f)
    (X : Obj F T₀) :
    (mapComp F f (𝟙 T₁) f hf).hom.app X ≫ (mapId F T₁).hom.app ((map F f).obj X) = 𝟙 _ := by
  obtain ⟨a, x⟩ := X
  ext
  simp only [Functor.id_obj, Functor.comp_obj, comp_fiber, mapComp_hom_app_fiber,
    mapId_hom_app_fiber, Functor.map_id, Category.id_comp, Category.assoc, id_fiber]
  rw [pullComp_hom_of_left_eq_id F _ ?_,
    pullComp_congr F _ _ _ (vert (rfl : f ≫ a = f ≫ a)) _ (by ext; simp)]
  swap
  · ext; simp
  simpa using pullId_inv_comp_eqIso_hom (he' := vert_rfl _) ..

end sigmaOver

-- Component lemmas use the identification of the object type with `sigmaOver.Obj F T`.
open sigmaOver in
/-- The extension of a pseudofunctor `F` on `Over S` to `C`: its fibre over `T` consists of a
morphism `a : T ⟶ S` and an object of the fibre of `F` over `Over.mk a`. -/
@[expose]
def sigmaOver : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max v u'} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun T ↦ Cat.of (Obj F T.unop))
    (fun f ↦ sigmaOver.map F f.unop) (fun T ↦ sigmaOver.mapId F T.unop)
    (fun f g fg h ↦ sigmaOver.mapComp F f.unop g.unop fg.unop (by rw [← unop_comp, h]))
    (by
      intro _ _ _ _ f g h fg gh fgh hfg hgh hfgh
      intros
      exact mapComp_hom_app_comp_map_mapComp_hom_app F f.unop g.unop h.unop
        fg.unop gh.unop fgh.unop (by rw [← unop_comp, hfg]) (by rw [← unop_comp, hgh])
        (by rw [← unop_comp, hfgh]) (by rw [← unop_comp, ← hgh, ← Category.assoc, hfg, hfgh]) _)
    (by
      intro _ _ f
      intros
      exact mapComp_hom_app_comp_map_mapId_hom_app F f.unop (Category.comp_id _) _)
    (by
      intro _ _ f
      intros
      exact mapComp_hom_app_comp_mapId_hom_app F f.unop (Category.id_comp _) _)

namespace sigmaOver

@[simp]
lemma _root_.CategoryTheory.Pseudofunctor.sigmaOver_obj (T : LocallyDiscrete Cᵒᵖ) :
    (sigmaOver F).obj T = Cat.of (Obj F T.as.unop) :=
  rfl

@[simp]
lemma _root_.CategoryTheory.Pseudofunctor.sigmaOver_map_toFunctor
    {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T') :
    ((sigmaOver F).map g).toFunctor = map F g.as.unop :=
  rfl

@[simp]
lemma _root_.CategoryTheory.Pseudofunctor.sigmaOver_mapId_hom_app (T : LocallyDiscrete Cᵒᵖ)
    (X : Obj F T.as.unop) :
    ((sigmaOver F).mapId T).hom.toNatTrans.app X = (mapId F T.as.unop).hom.app X :=
  rfl

@[simp]
lemma _root_.CategoryTheory.Pseudofunctor.sigmaOver_mapId_inv_app (T : LocallyDiscrete Cᵒᵖ)
    (X : Obj F T.as.unop) :
    ((sigmaOver F).mapId T).inv.toNatTrans.app X = (mapId F T.as.unop).inv.app X :=
  rfl

@[simp]
lemma _root_.CategoryTheory.Pseudofunctor.sigmaOver_mapComp_hom_app
    {T T' T'' : LocallyDiscrete Cᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (X : Obj F T.as.unop) :
    ((sigmaOver F).mapComp f g).hom.toNatTrans.app X =
      (mapComp F f.as.unop g.as.unop (f ≫ g).as.unop rfl).hom.app X :=
  rfl

@[simp]
lemma _root_.CategoryTheory.Pseudofunctor.sigmaOver_mapComp_inv_app
    {T T' T'' : LocallyDiscrete Cᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (X : Obj F T.as.unop) :
    ((sigmaOver F).mapComp f g).inv.toNatTrans.app X =
      (mapComp F f.as.unop g.as.unop (f ≫ g).as.unop rfl).inv.app X :=
  rfl

end sigmaOver


namespace sigmaOver

variable {F}

/-- A lift along a morphism equal to an identity is a vertical morphism. -/
lemma lift_eq_vert {T : C} (e : T ⟶ T) (he : e = 𝟙 T) (a : T ⟶ S) :
    lift e a = vert (show e ≫ a = a by rw [he, Category.id_comp]) := by
  ext; simp [he]

/-- The fibre of the flexible unit isomorphism of `sigmaOver F` is the comparison of `F` for the
equal morphisms `lift u a` and `vert`. -/
@[simp]
lemma _root_.CategoryTheory.Pseudofunctor.sigmaOver_mapId'_hom_app_fiber
    {T : LocallyDiscrete Cᵒᵖ} (u : T ⟶ T) (hu : u = 𝟙 T) (X : Obj F T.as.unop) :
    Hom.fiber (((sigmaOver F).mapId' u hu).hom.toNatTrans.app X) =
      (eqIso F (lift_eq_vert u.as.unop (by subst hu; rfl) X.base) X.fiber).hom := by
  subst hu
  rw [mapId'_eq_mapId, sigmaOver_mapId_hom_app, mapId_hom_app_fiber]
  exact (congrArg Iso.hom (eqIso_refl F _ _ _)).symm

/-- The flexible composition isomorphism of `sigmaOver F` is `sigmaOver.mapComp`. -/
@[simp]
lemma _root_.CategoryTheory.Pseudofunctor.sigmaOver_mapComp'_hom_app
    {T T' T'' : LocallyDiscrete Cᵒᵖ} (u : T ⟶ T') (v : T' ⟶ T'') (uv : T ⟶ T'')
    (huv : u ≫ v = uv) (X : Obj F T.as.unop) :
    ((sigmaOver F).mapComp' u v uv huv).hom.toNatTrans.app X =
      (mapComp F u.as.unop v.as.unop uv.as.unop (by subst huv; rfl)).hom.app X := by
  subst huv
  rw [mapComp'_eq_mapComp]
  rfl

variable (F) in
/-- A comparison `pullComp` followed by the comparison `eqIso` for equal second factors is the
comparison `pullComp` for the other second factor. -/
@[reassoc]
lemma pullComp_hom_comp_map_eqIso_hom {X Y Z : Over S} (φ : X ⟶ Y) (ψ ψ' : Y ⟶ Z) (hψ : ψ = ψ')
    (χ : X ⟶ Z) (h : φ ≫ ψ = χ) (z : F.obj (.mk (op Z))) :
    (pullComp F φ ψ χ h z).hom ≫ (pull F φ).map (eqIso F hψ z).hom =
      (pullComp F φ ψ' χ (hψ ▸ h) z).hom := by
  subst hψ
  simp

variable (F) in
/-- Two unit comparisons `pullId` for morphisms equal to the identity differ by `eqIso`. -/
lemma pullId_hom_comp_pullId_inv {X : Over S} (e e' : X ⟶ X) (he : e = 𝟙 X) (he' : e' = 𝟙 X)
    (x : F.obj (.mk (op X))) :
    (pullId F e he x).hom ≫ (pullId F e' he' x).inv = (eqIso F (he.trans he'.symm) x).hom := by
  subst he he'
  simp [eqIso]

/-- The structure morphism of the source of a morphism `φ : Over.mk b ⟶ Over.mk a` factors as
`φ.left ≫ a`. -/
lemma base_eq_left_comp {T T' : C} {a : T ⟶ S} {b : T' ⟶ S} (φ : Over.mk b ⟶ Over.mk a) :
    b = φ.left ≫ a := by
  simpa using (Over.w φ).symm

variable (F) in
/-- The naturality of the inclusions `ι`: for `φ : Over.mk b ⟶ Over.mk a`, including the
pullback of `x` along `φ` is the pullback in `sigmaOver F` along `φ.left` of the inclusion
of `x`. -/
def ιNatIso {T T' : C} {a : T ⟶ S} {b : T' ⟶ S} (φ : Over.mk b ⟶ Over.mk a) :
    pull F φ ⋙ ι F b ≅ ι F a ⋙ map F φ.left :=
  NatIso.ofComponents (fun y ↦ isoMk (base_eq_left_comp φ)
    (pullComp F (vert (base_eq_left_comp φ)) (lift φ.left a) φ (by ext; simp) y)) (by
      intro y y' m
      ext
      dsimp only [Functor.comp_obj, Functor.comp_map, ι, comp_fiber, isoMk_hom, map_obj_base,
        map_obj_fiber, map_map_fiber]
      simp [isoMk_hom_fiber, pullComp_hom_naturality, pullId_inv_naturality_assoc]
      -- The two sides now differ only in the implicit objects of the compositions, where the
      -- right side still has the projection `(Obj.mk b _).base` for `b`; `dsimp only` reduces it.
      dsimp only)

/-- The fibre component of `ιNatIso` is the comparison `pullComp` for the factorization of `φ`
through the lift of `φ.left`. -/
@[simp]
lemma ιNatIso_hom_app_fiber {T T' : C} {a : T ⟶ S} {b : T' ⟶ S} (φ : Over.mk b ⟶ Over.mk a)
    (y : F.obj (.mk (op (Over.mk a)))) :
    Hom.fiber ((ιNatIso F φ).hom.app y) =
      (pullComp F (vert (base_eq_left_comp φ)) (lift φ.left a) φ (by ext; simp) y).hom :=
  isoMk_hom_fiber _ _

variable (F) in
private lemma ιNatIso_mapId_aux {T : C} (a : T ⟶ S) (x : F.obj (.mk (op (Over.mk a)))) :
    (pullComp F (vert (Category.id_comp a).symm) (lift (𝟙 T) a) (𝟙 (Over.mk a)) (by ext; simp)
        x).hom ≫ (pull F (vert (Category.id_comp a).symm)).map
          (eqIso F (lift_eq_vert (𝟙 T) rfl a) x).hom ≫
        (pullComp F (vert (Category.id_comp a).symm) (vert (Category.id_comp a)) (vert rfl)
          (by simp) x).inv =
      (F.mapId (.mk (op (Over.mk a)))).hom.toNatTrans.app x ≫ (pullId F _ (vert_rfl a) x).inv := by
  rw [pullComp_hom_comp_map_eqIso_hom_assoc, pullComp_congr F _ _ _ (vert rfl) _ (by ext; simp),
    Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← mapId'_eq_mapId]
  exact (pullId_hom_comp_pullId_inv F (𝟙 _) _ rfl (vert_rfl a) x).symm

/-- The unit law of the strong transformation `ιStrongTrans`, componentwise. -/
lemma ιNatIso_hom_app_comp_mapId_hom_app {T : C} (a : T ⟶ S)
    (x : F.obj (.mk (op (Over.mk a)))) :
    (ιNatIso F (𝟙 (Over.mk a))).hom.app x ≫
        (((sigmaOver F).over S).mapId (.mk (op (Over.mk a)))).hom.toNatTrans.app ((ι F a).obj x) =
      (ι F a).map ((F.mapId (.mk (op (Over.mk a)))).hom.toNatTrans.app x) := by
  rw [comp_mapId_eq_mapId']
  ext
  refine (comp_fiber _ _).trans ?_
  -- By `comp_mapId_eq_mapId'`, the unit of the restriction `(sigmaOver F).over S` is the flexible
  -- unit of `sigmaOver F` at the image of `𝟙 (Over.mk a)` under `(Over.forget S).op`. It acts on
  -- the fibre `((sigmaOver F).over S).obj _`, which is `Obj F T` only by unfolding the composite
  -- pseudofunctor, so `sigmaOver_mapId'_hom_app_fiber`, stated on `Obj F T`, needs `erw`.
  erw [sigmaOver_mapId'_hom_app_fiber]
  rw [ιNatIso_hom_app_fiber, ι_map_fiber]
  exact ιNatIso_mapId_aux F a x

variable (F) in
/-- The composition law of `ιStrongTrans` in the fibres of `F`: both sides are the comparison of
`F` for the factorization of `ψ ≫ φ` through the vertical morphism `vert h₂` and the lifts of
`ψ.left` and `φ.left`. -/
private lemma ιNatIso_mapComp_aux {T₀ T₁ T₂ : C} {a : T₀ ⟶ S} {b : T₁ ⟶ S} {c : T₂ ⟶ S}
    (φ : Over.mk b ⟶ Over.mk a) (ψ : Over.mk c ⟶ Over.mk b) (x : F.obj (.mk (op (Over.mk a))))
    (h₁ : (ψ ≫ φ).left ≫ a = ψ.left ≫ φ.left ≫ a) (h₂ : c = ψ.left ≫ φ.left ≫ a)
    (h₃ : ψ.left ≫ b = ψ.left ≫ φ.left ≫ a) :
    (pullComp F (vert (base_eq_left_comp (ψ ≫ φ))) (lift (ψ ≫ φ).left a) (ψ ≫ φ) (by ext; simp)
        x).hom ≫
      (pull F (vert (base_eq_left_comp (ψ ≫ φ)))).map
        ((pullComp F (vert h₁ ≫ lift ψ.left (φ.left ≫ a)) (lift φ.left a) (lift (ψ ≫ φ).left a)
            (by ext; simp) x).hom ≫
          (pullComp F (vert h₁) (lift ψ.left (φ.left ≫ a)) _ rfl
            ((pull F (lift φ.left a)).obj x)).hom) ≫
      (pullComp F (vert (base_eq_left_comp (ψ ≫ φ))) (vert h₁) (vert h₂) (by simp)
        ((pull F (lift ψ.left (φ.left ≫ a))).obj ((pull F (lift φ.left a)).obj x))).inv =
    ((pullComp F ψ φ (ψ ≫ φ) rfl x).hom ≫
        (pullId F (vert rfl) (vert_rfl c) _).inv) ≫
      (pull F (vert rfl)).map
        ((pullComp F (vert (base_eq_left_comp ψ)) (lift ψ.left b) ψ (by ext; simp)
            ((pull F φ).obj x)).hom ≫
          (pull F (vert (base_eq_left_comp ψ))).map
            ((pull F (lift ψ.left b)).map
                (pullComp F (vert (base_eq_left_comp φ)) (lift φ.left a) φ (by ext; simp) x).hom ≫
              (pullComp F (lift ψ.left b) (vert (base_eq_left_comp φ))
                (Over.homMk ψ.left (by simp [base_eq_left_comp φ])) (by ext; simp)
                ((pull F (lift φ.left a)).obj x)).inv ≫
              (pullComp F (vert h₃) (lift ψ.left (φ.left ≫ a))
                (Over.homMk ψ.left (by simp [base_eq_left_comp φ])) (by ext; simp)
                ((pull F (lift φ.left a)).obj x)).hom) ≫
          (pullComp F (vert (base_eq_left_comp ψ)) (vert h₃) (vert h₂) (by simp)
            ((pull F (lift ψ.left (φ.left ≫ a))).obj ((pull F (lift φ.left a)).obj x))).inv) ≫
      (pullComp F (vert rfl) (vert h₂) (vert h₂) (by simp)
        ((pull F (lift ψ.left (φ.left ≫ a))).obj ((pull F (lift φ.left a)).obj x))).inv := by
  simp only [Functor.map_comp, Category.assoc, pullComp_vert_rfl_left, Iso.symm_inv,
    pullId_hom_naturality, pullId_hom_naturality_assoc, Iso.inv_hom_id_assoc]
  -- Both sides are the comparison for the factorization of `ψ ≫ φ` through `vert h₂`, the lift of
  -- `ψ.left` and the lift of `φ.left`.
  refine (pullComp_hom_comp_map_pullComp_hom_assoc F (vert (base_eq_left_comp (ψ ≫ φ)))
      (vert h₁ ≫ lift ψ.left (φ.left ≫ a)) (lift φ.left a) (vert h₂ ≫ lift ψ.left (φ.left ≫ a))
      (lift (ψ ≫ φ).left a) (ψ ≫ φ) (by ext; simp) (by ext; simp) (by ext; simp)
      x _).trans ?_
  have e₂ := pullComp_hom_comp_map_pullComp_hom F (vert (base_eq_left_comp (ψ ≫ φ)))
      (vert h₁) (lift ψ.left (φ.left ≫ a)) (vert h₂) (vert h₁ ≫ lift ψ.left (φ.left ≫ a))
      (vert h₂ ≫ lift ψ.left (φ.left ≫ a)) (by ext; simp) rfl (by ext; simp)
      ((pull F (lift φ.left a)).obj x)
  refine (congrArg (fun t ↦ (pullComp F (vert h₂ ≫ lift ψ.left (φ.left ≫ a)) (lift φ.left a)
    (ψ ≫ φ) (by ext; simp) x).hom ≫ t) ((reassoc_of% e₂) _)).trans ?_
  rw [Iso.hom_inv_id, Category.comp_id]
  refine Eq.trans ?_ (pullComp_hom_comp_pullComp_hom_assoc F (vert (base_eq_left_comp ψ))
    (lift ψ.left b) φ ψ (ψ ≫ φ) (by ext; simp) rfl x _).symm
  have key := (Category.assoc _ _ _).trans
    (pullComp_hom_comp_map_pullComp_hom_comp_pullComp_inv F (lift ψ.left b)
      (vert (base_eq_left_comp φ)) (lift φ.left a)
      (Over.homMk ψ.left (by simp [base_eq_left_comp φ]) :
        Over.mk (ψ.left ≫ b) ⟶ Over.mk (φ.left ≫ a)) φ
      (lift ψ.left b ≫ φ) (by ext; simp) (by ext; simp) rfl x)
  have e₃ := pullComp_hom_comp_map_pullComp_hom F (vert (base_eq_left_comp ψ))
    (Over.homMk ψ.left (by simp [base_eq_left_comp φ]) :
      Over.mk (ψ.left ≫ b) ⟶ Over.mk (φ.left ≫ a))
    (lift φ.left a) (vert h₂ ≫ lift ψ.left (φ.left ≫ a))
    (lift ψ.left b ≫ φ) (ψ ≫ φ) (by ext; simp) (by ext; simp) (by ext; simp) x
  have e₄ := pullComp_hom_comp_map_pullComp_hom F (vert (base_eq_left_comp ψ)) (vert h₃)
    (lift ψ.left (φ.left ≫ a)) (vert h₂)
    (Over.homMk ψ.left (by simp [base_eq_left_comp φ]) :
      Over.mk (ψ.left ≫ b) ⟶ Over.mk (φ.left ≫ a))
    (vert h₂ ≫ lift ψ.left (φ.left ≫ a)) (by ext; simp) (by ext; simp) (by ext; simp)
    ((pull F (lift φ.left a)).obj x)
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  -- `key` and `e₄` match their subterms of the goal only up to unfolding the implicit objects
  -- of the compositions (fibres of `F` over the sources of `Over.homMk ψ.left _` and of the
  -- lifts), so plain `rw` does not find them and they are rewritten with `erw`.
  erw [key]
  rw [Functor.map_comp_assoc, reassoc_of% e₃]
  erw [reassoc_of% e₄]
  rw [Iso.hom_inv_id, Category.comp_id]

/-- The composition law of the strong transformation `ιStrongTrans`, componentwise. -/
lemma ιNatIso_hom_app_comp_mapComp_hom_app {T₀ T₁ T₂ : C} {a : T₀ ⟶ S} {b : T₁ ⟶ S}
    {c : T₂ ⟶ S} (φ : Over.mk b ⟶ Over.mk a) (ψ : Over.mk c ⟶ Over.mk b)
    (x : F.obj (.mk (op (Over.mk a)))) :
    (ιNatIso F (ψ ≫ φ)).hom.app x ≫
        (((sigmaOver F).over S).mapComp φ.op.toLoc ψ.op.toLoc).hom.toNatTrans.app
          ((ι F a).obj x) =
      (ι F c).map ((F.mapComp φ.op.toLoc ψ.op.toLoc).hom.toNatTrans.app x) ≫
        (ιNatIso F ψ).hom.app ((pull F φ).obj x) ≫
          (map F ψ.left).map ((ιNatIso F φ).hom.app x) := by
  rw [comp_mapComp_eq_mapComp', ← F.mapComp'_eq_mapComp φ.op.toLoc ψ.op.toLoc]
  ext
  refine (comp_fiber _ _).trans ?_
  -- By `comp_mapComp_eq_mapComp'`, the composition isomorphism of the restriction
  -- `(sigmaOver F).over S` is the flexible one of `sigmaOver F` at the images of `φ` and `ψ` under
  -- `(Over.forget S).op`. It acts on the fibres `((sigmaOver F).over S).obj _`, which are
  -- `Obj F _` only by unfolding the composite pseudofunctor, so `sigmaOver_mapComp'_hom_app` and
  -- `mapComp_hom_app_fiber`, stated on `Obj F _`, need `erw`.
  erw [sigmaOver_mapComp'_hom_app]
  rw [comp_fiber, comp_fiber, ιNatIso_hom_app_fiber]
  erw [mapComp_hom_app_fiber]
  rw [ι_map_fiber, map_map_fiber, ιNatIso_hom_app_fiber, ιNatIso_hom_app_fiber]
  exact ιNatIso_mapComp_aux F φ ψ x (by simp) (by simp [base_eq_left_comp φ, base_eq_left_comp ψ])
    (by simp [base_eq_left_comp φ])

end sigmaOver

open sigmaOver in
/-- The inclusion of a pseudofunctor `F` on `Over S` into the restriction to `Over S` of its
extension `sigmaOver F`: over `Y : Over S` it is the fully faithful functor `ι F Y.hom`, sending
`x` to the pair `(Y.hom, x)`. -/
@[expose]
def sigmaOver.ιStrongTrans (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'}) :
    StrongTrans F ((sigmaOver F).over S) where
  app Y := (ι F Y.as.unop.hom).toCatHom
  naturality {Y Y'} φ :=
    Cat.Hom.isoMk (ιNatIso F (a := Y.as.unop.hom) (b := Y'.as.unop.hom) φ.as.unop)
  naturality_naturality η :=
    naturality_naturality_of_locallyDiscrete F ((sigmaOver F).over S) _
      (fun {Y Y'} φ ↦
        Cat.Hom.isoMk (ιNatIso F (a := Y.as.unop.hom) (b := Y'.as.unop.hom) φ.as.unop)) η
  naturality_id Y :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun x ↦
      ιNatIso_hom_app_comp_mapId_hom_app Y.as.unop.hom x
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun x ↦
      ιNatIso_hom_app_comp_mapComp_hom_app f.as.unop g.as.unop x

/-- The components of `ιStrongTrans` are the inclusions `ι`. -/
@[simp]
lemma sigmaOver.ιStrongTrans_app_toFunctor (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'})
    (Y : LocallyDiscrete (Over S)ᵒᵖ) :
    ((ιStrongTrans F).app Y).toFunctor = ι F Y.as.unop.hom :=
  rfl

/-- The naturality isomorphisms of `ιStrongTrans` are the isomorphisms `ιNatIso`. -/
@[simp]
lemma sigmaOver.ιStrongTrans_naturality_hom_toNatTrans_app
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'}) {Y Y' : LocallyDiscrete (Over S)ᵒᵖ}
    (φ : Y ⟶ Y') (x : F.obj Y) :
    ((ιStrongTrans F).naturality φ).hom.toNatTrans.app x =
      (ιNatIso F (a := Y.as.unop.hom) (b := Y'.as.unop.hom) φ.as.unop).hom.app x :=
  rfl

end CategoryTheory.Pseudofunctor
