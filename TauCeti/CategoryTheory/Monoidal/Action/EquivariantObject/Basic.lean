/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Congruence

/-!
# Equivariant objects of a categorical action

Let a monoid `H` act on a category `C`, that is, let `Discrete H` act on the left on `C`, and write
`T_h X = h ⊙ₗ X` for the action functors. An *equivariant object* is an object `X` with
isomorphisms `φ_h : T_h X ≅ X` such that `φ_(g h)` is the composite

`T_(g h) X ≅ T_g (T_h X) ≅ T_g X ≅ X`

of the associator, `T_g φ_h` and `φ_g`. The compatibility of `φ_1` with the unitor `T_1 X ≅ X` is a
consequence (`TauCeti.EquivariantObject.iso_unit`), because the `φ_h` are invertible. A morphism of
equivariant objects is a morphism of `C` commuting with the isomorphisms `φ_h`.

An equivariant object is in particular fixed by every `T_h` up to isomorphism, so it satisfies
the objectwise condition `TauCeti.congruenceInvariant` for every family of subgroups
(`TauCeti.EquivariantObject.congruenceInvariant_obj`). That condition only asks that the separate
isomorphisms `T_h X ≅ X` exist; here they are part of the data and compatible with products.

Equivariant functors, in the sense of Mathlib's `Functor.LeftLinear`, carry equivariant objects to
equivariant objects (`CategoryTheory.Functor.mapEquivariantObject`), and an equivariant functor that
is an equivalence induces an equivalence between the categories of equivariant objects. An
equivariant object whose underlying object satisfies a property `P` stable under the action is an
equivariant object of the full subcategory `P.FullSubcategory` (`TauCeti.EquivariantObject.lift`).

The conjugation action on morphisms between underlying objects has the equivariant morphisms
as its fixed points (`TauCeti.EquivariantObject.conjHom_eq_self_iff`).

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), §2.7, for equivariant objects of a group action on a category.
* E. Frenkel and D. Gaitsgory,
  [*Local geometric Langlands correspondence and affine Kac–Moody
  algebras*](https://arxiv.org/abs/math/0508382), §20.2, for the weakly equivariant objects of a
  weak action of an affine group scheme, whose version for an abstract group this is.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable (H : Type*) [Monoid H] (C : Type*) [Category* C] [MonoidalLeftAction (Discrete H) C]

/-- An *equivariant object* for the action of a monoid `H` on a category `C`: an object `X` with
isomorphisms `φ_c : c ⊙ₗ X ≅ X` for `c : Discrete H`, compatible with products through the
associator of the action. The compatibility with the unitor is `TauCeti.EquivariantObject.iso_unit`.
-/
structure EquivariantObject where
  /-- The underlying object. -/
  obj : C
  /-- The isomorphism of the twist of the object by `c` with the object. -/
  iso (c : Discrete H) : c ⊙ₗ obj ≅ obj
  /-- The isomorphism at a product is the composite of those at the factors. -/
  iso_tensor (c c' : Discrete H) :
    (iso (c ⊗ c')).hom = (αₗ c c' obj).hom ≫ c ⊴ₗ (iso c').hom ≫ (iso c).hom

namespace EquivariantObject

variable {H C}

/-- The isomorphisms of an equivariant object are natural in the acting element. -/
@[reassoc (attr := simp)]
lemma iso_naturality (X : EquivariantObject H C) {c c' : Discrete H} (f : c ⟶ c') :
    f ⊵ₗ X.obj ≫ (X.iso c').hom = (X.iso c).hom := by
  obtain rfl := obj_ext_of_isDiscrete f
  simp [Subsingleton.elim f (𝟙 c)]

/-- The isomorphism of an equivariant object at the unit is the unitor of the action. -/
@[simp]
lemma iso_unit (X : EquivariantObject H C) : X.iso (𝟙_ (Discrete H)) = λₗ X.obj := by
  -- Compare the compatibility with products at `𝟙_ ⊗ 𝟙_` with naturality along `𝟙_ ⊗ 𝟙_ ≅ 𝟙_`.
  have h := X.iso_tensor (𝟙_ _) (𝟙_ _)
  rw [← X.iso_naturality (λ_ (𝟙_ (Discrete H))).hom, leftUnitor_actionHom, Category.assoc,
    Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right, unit_actionHomRight] at h
  exact Iso.ext ((Iso.comp_inv_eq_id _).1
    ((cancel_epi (λₗ _).hom).1 (h.symm.trans (Category.comp_id _).symm)))

/-- A morphism of equivariant objects: a morphism of the underlying objects commuting with the
isomorphisms `c ⊙ₗ X ≅ X`. -/
@[ext]
structure Hom (X Y : EquivariantObject H C) where
  /-- The underlying morphism. -/
  hom : X.obj ⟶ Y.obj
  /-- The underlying morphism commutes with the equivariant structures. -/
  comm (c : Discrete H) : c ⊴ₗ hom ≫ (Y.iso c).hom = (X.iso c).hom ≫ hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

instance : Category (EquivariantObject H C) where
  Hom := Hom
  id X := { hom := 𝟙 X.obj }
  comp f g := { hom := f.hom ≫ g.hom }

@[simp]
lemma id_hom (X : EquivariantObject H C) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl

@[reassoc, simp]
lemma comp_hom {X Y Z : EquivariantObject H C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Two morphisms of equivariant objects agree when their underlying morphisms agree. -/
@[ext]
lemma hom_ext {X Y : EquivariantObject H C} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- An isomorphism of the underlying objects that commutes with the equivariant structures is an
isomorphism of equivariant objects. -/
@[expose, simps]
def isoMk {X Y : EquivariantObject H C} (e : X.obj ≅ Y.obj)
    (he : ∀ c, c ⊴ₗ e.hom ≫ (Y.iso c).hom = (X.iso c).hom ≫ e.hom := by cat_disch) : X ≅ Y where
  hom := { hom := e.hom, comm := he }
  inv := { hom := e.inv, comm c := by
            rw [← cancel_epi (c ⊴ₗ e.hom), actionHomRight_hom_inv_assoc, reassoc_of% he c,
              e.hom_inv_id, Category.comp_id] }

variable (H C) in
/-- The functor forgetting the equivariant structure of an equivariant object. -/
@[expose, simps]
def forget : EquivariantObject H C ⥤ C where
  obj X := X.obj
  map f := f.hom

instance : (forget H C).Faithful where
  map_injective h := hom_ext h

instance : (forget H C).ReflectsIsomorphisms where
  reflects f h := by
    have : IsIso f.hom := h
    exact (isoMk (asIso f.hom) f.comm).isIso_hom

section Conjugation

variable {G C : Type*} [Monoid G] [Category* C] [MonoidalLeftAction (Discrete G) C]
  {X Y Z : EquivariantObject G C}

/-- The conjugate of a morphism `f : X.obj ⟶ Y.obj` by `g : G`: the twist of `f` by `g`,
transported along the equivariant structures of `X` and `Y`. -/
def conjHom (g : G) (f : X.obj ⟶ Y.obj) : X.obj ⟶ Y.obj :=
  (X.iso (Discrete.mk g)).inv ≫ (Discrete.mk g) ⊴ₗ f ≫ (Y.iso (Discrete.mk g)).hom

/-- The conjugate of `f` by `g` is `f` twisted by `g` between the equivariant structures. -/
lemma conjHom_def (g : G) (f : X.obj ⟶ Y.obj) :
    conjHom g f =
      (X.iso (.mk g)).inv ≫ (Discrete.mk g) ⊴ₗ f ≫ (Y.iso (.mk g)).hom :=
  (rfl)

/-- A morphism is fixed by `g` precisely when it intertwines the two structure maps at `g`. -/
lemma conjHom_eq_iff (g : G) (f : X.obj ⟶ Y.obj) :
    conjHom g f = f ↔
      (Discrete.mk g) ⊴ₗ f ≫ (Y.iso (.mk g)).hom = (X.iso (.mk g)).hom ≫ f := by
  rw [conjHom_def, Iso.inv_comp_eq]

/-- Conjugation by the unit fixes every morphism. -/
@[simp]
lemma conjHom_one (f : X.obj ⟶ Y.obj) : conjHom (1 : G) f = f := by
  rw [conjHom_eq_iff]
  -- `rw` cannot match the tensor unit until we unfold it to `.mk 1` in the discrete category.
  change (𝟙_ (Discrete G)) ⊴ₗ f ≫ (Y.iso (𝟙_ _)).hom = (X.iso (𝟙_ _)).hom ≫ f
  rw [iso_unit, iso_unit, MonoidalLeftAction.actionUnitIso_hom_naturality]

/-- Conjugation does not change equivariant morphisms. -/
@[simp]
lemma conjHom_hom (g : G) (f : X ⟶ Y) : conjHom g f.hom = f.hom :=
  (conjHom_eq_iff g f.hom).2 (f.comm _)

/-- The fixed points of conjugation are exactly the equivariant morphisms. -/
lemma conjHom_eq_self_iff (f : X.obj ⟶ Y.obj) :
    (∀ g, conjHom g f = f) ↔ ∃ φ : X ⟶ Y, φ.hom = f := by
  constructor
  · intro h
    exact ⟨{ hom := f, comm := fun ⟨g⟩ ↦ (conjHom_eq_iff g f).1 (h g) }, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact fun g ↦ conjHom_hom g φ

/-- Conjugation preserves composition. -/
lemma conjHom_comp (g : G) (f : X.obj ⟶ Y.obj) (h : Y.obj ⟶ Z.obj) :
    conjHom g (f ≫ h) = conjHom g f ≫ conjHom g h := by
  simp [conjHom_def]

/-- Conjugation commutes with postcomposition by an equivariant morphism. -/
@[simp]
lemma conjHom_comp_hom (g : G) (f : X.obj ⟶ Y.obj) (h : Y ⟶ Z) :
    conjHom g (f ≫ h.hom) = conjHom g f ≫ h.hom := by
  rw [conjHom_comp, conjHom_hom]

/-- Conjugation commutes with precomposition by an equivariant morphism. -/
@[simp]
lemma conjHom_hom_comp (g : G) (h : X ⟶ Y) (f : Y.obj ⟶ Z.obj) :
    conjHom g (h.hom ≫ f) = h.hom ≫ conjHom g f := by
  rw [conjHom_comp, conjHom_hom]

/-- Conjugation by a product is successive conjugation. -/
lemma conjHom_mul (c g : G) (f : X.obj ⟶ Y.obj) :
    conjHom (c * g) f = conjHom c (conjHom g f) := by
  -- In both formulas, `.mk (c * g)` is `.mk c ⊗ .mk g` by definition.
  have iso_mk_mul (A : EquivariantObject G C) :
      (A.iso (.mk (c * g))).hom = (αₗ (Discrete.mk c) (Discrete.mk g) A.obj).hom ≫
        (Discrete.mk c) ⊴ₗ (A.iso (.mk g)).hom ≫ (A.iso (.mk c)).hom :=
    A.iso_tensor _ _
  have hf : (Discrete.mk (c * g)) ⊴ₗ f = (αₗ (Discrete.mk c) (Discrete.mk g) X.obj).hom ≫
      (Discrete.mk c) ⊴ₗ (Discrete.mk g) ⊴ₗ f ≫ (αₗ (Discrete.mk c) (Discrete.mk g) Y.obj).inv :=
    tensor_actionHomRight _ _ _
  rw [conjHom_def, Iso.inv_comp_eq, iso_mk_mul X, iso_mk_mul Y, hf]
  simp [conjHom_def]

/-- Twisting the conjugate of `f` by `g` with `c` gives the conjugate of `f` by `c * g`. -/
@[reassoc]
lemma actionHomRight_conjHom (c g : G) (f : X.obj ⟶ Y.obj) :
    (Discrete.mk c) ⊴ₗ conjHom g f ≫ (Y.iso (Discrete.mk c)).hom =
      (X.iso (Discrete.mk c)).hom ≫ conjHom (c * g) f := by
  rw [conjHom_mul, ← Iso.inv_comp_eq, ← conjHom_def]

end Conjugation

section FullSubcategory

variable (P : ObjectProperty C) [P.IsStableUnderLeftAction (Discrete H)]

/-- An equivariant object whose underlying object satisfies a property stable under the action is
an equivariant object of the full subcategory of that property. -/
@[expose, simps]
def lift (X : EquivariantObject H C) (hX : P X.obj) : EquivariantObject H P.FullSubcategory where
  obj := ⟨X.obj, hX⟩
  iso c := P.isoMk (X.iso c)
  iso_tensor c c' := by ext; exact X.iso_tensor c c'

end FullSubcategory

/-- The underlying object of an equivariant object is congruence invariant, for every family of
subgroups: it is fixed by all of the group. -/
lemma congruenceInvariant_obj {G : Type*} [Group G] [MonoidalLeftAction (Discrete G) C]
    (K : ℕ → Subgroup G) (X : EquivariantObject G C) : congruenceInvariant K X.obj :=
  (congruenceInvariant_iff K X.obj).2 ⟨1, one_pos, fun g _ ↦ ⟨X.iso ⟨g⟩⟩⟩

end EquivariantObject

end TauCeti

namespace CategoryTheory.Functor

open TauCeti MonoidalCategory MonoidalLeftAction LaxLeftLinear OplaxLeftLinear

variable {H : Type*} [Monoid H] {C D : Type*} [Category* C] [Category* D]
  [MonoidalLeftAction (Discrete H) C] [MonoidalLeftAction (Discrete H) D]

variable (H) in
/-- An equivariant functor carries equivariant objects to equivariant objects: the isomorphism
`c ⊙ₗ F X ≅ F X` is the lineator `c ⊙ₗ F X ≅ F (c ⊙ₗ X)` followed by the image under `F` of the
isomorphism `c ⊙ₗ X ≅ X`. -/
@[expose, simps]
def mapEquivariantObject (F : C ⥤ D) [F.LeftLinear (Discrete H)] :
    EquivariantObject H C ⥤ EquivariantObject H D where
  obj X :=
    { obj := F.obj X.obj
      iso c := LeftLinear.μₗIso F c X.obj ≪≫ F.mapIso (X.iso c)
      iso_tensor c c' := by
        have h := μₗ_naturality_right F c (X.iso c').hom
        simp [X.iso_tensor, μₗ_associativity_assoc, reassoc_of% h] }
  map f :=
    { hom := F.map f.hom
      comm c := by simp [← Functor.map_comp] }

instance (F : C ⥤ D) [F.LeftLinear (Discrete H)] [F.Faithful] :
    (F.mapEquivariantObject H).Faithful where
  map_injective h := EquivariantObject.hom_ext (F.map_injective congr(($h).hom))

/-- For a fully faithful equivariant functor `F`, a morphism `F X ⟶ F Y` commuting with the
equivariant structures induced from those of `X` and `Y` comes from a morphism `X ⟶ Y` of
equivariant objects. -/
private lemma exists_map_hom_eq (F : C ⥤ D) [F.LeftLinear (Discrete H)] [F.Full] [F.Faithful]
    {X Y : EquivariantObject H C} (f : F.obj X.obj ⟶ F.obj Y.obj)
    (hf : ∀ c : Discrete H, c ⊴ₗ f ≫ μₗ F c Y.obj ≫ F.map (Y.iso c).hom =
      (μₗ F c X.obj ≫ F.map (X.iso c).hom) ≫ f) :
    ∃ g : X ⟶ Y, F.map g.hom = f := by
  obtain ⟨g, rfl⟩ := F.map_surjective f
  refine ⟨{ hom := g, comm c := F.map_injective ?_ }, rfl⟩
  rw [← cancel_epi (μₗ F c X.obj), F.map_comp, F.map_comp, ← μₗ_naturality_right_assoc, hf,
    Category.assoc]

instance (F : C ⥤ D) [F.LeftLinear (Discrete H)] [F.Full] [F.Faithful] :
    (F.mapEquivariantObject H).Full where
  map_surjective f :=
    (exists_map_hom_eq F f.hom f.comm).imp fun _ ↦ EquivariantObject.hom_ext

/-- An object whose image under a fully faithful equivariant functor `F` underlies an equivariant
object `Y`, up to an isomorphism `e`, is equivariant: the isomorphisms `c ⊙ₗ X ≅ X` are those whose
images under `F` correspond to the isomorphisms of `Y`. -/
@[expose, simps obj]
noncomputable def preimageEquivariantObject (F : C ⥤ D) [F.LeftLinear (Discrete H)] [F.Full]
    [F.Faithful] (Y : EquivariantObject H D) {X : C} (e : F.obj X ≅ Y.obj) :
    EquivariantObject H C where
  obj := X
  iso c := F.preimageIso
    ((LeftLinear.μₗIso F c X).symm ≪≫ asIso (c ⊴ₗ e.hom) ≪≫ Y.iso c ≪≫ e.symm)
  iso_tensor c c' := F.map_injective <| by
    have h := (Y.iso_tensor c c')
    rw [← cancel_epi (μₗ F (c ⊗ c') X)]
    simp [h]

@[simp]
lemma map_preimageEquivariantObject_iso_hom (F : C ⥤ D) [F.LeftLinear (Discrete H)] [F.Full]
    [F.Faithful] (Y : EquivariantObject H D) {X : C} (e : F.obj X ≅ Y.obj) (c : Discrete H) :
    F.map ((F.preimageEquivariantObject Y e).iso c).hom =
      δₗ F c X ≫ c ⊴ₗ e.hom ≫ (Y.iso c).hom ≫ e.inv := by
  simp [preimageEquivariantObject]

/-- The equivariant structure of `F.preimageEquivariantObject Y e` is carried by `F` to that of `Y`:
the image of `F.preimageEquivariantObject Y e` is isomorphic to `Y` through `e`. -/
@[expose, simps! hom_hom inv_hom]
noncomputable def mapPreimageEquivariantObjectIso (F : C ⥤ D) [F.LeftLinear (Discrete H)] [F.Full]
    [F.Faithful] (Y : EquivariantObject H D) {X : C} (e : F.obj X ≅ Y.obj) :
    (F.mapEquivariantObject H).obj (F.preimageEquivariantObject Y e) ≅ Y :=
  EquivariantObject.isoMk e fun c ↦ by
    have h (φ : c ⊙ₗ X ⟶ X)
        (hφ : F.map φ = δₗ F c X ≫ c ⊴ₗ e.hom ≫ (Y.iso c).hom ≫ e.inv) :
        c ⊴ₗ e.hom ≫ (Y.iso c).hom = (μₗ F c X ≫ F.map φ) ≫ e.hom := by
      simp [hφ]
    exact h _ (F.map_preimageEquivariantObject_iso_hom Y e c)

instance (F : C ⥤ D) [F.LeftLinear (Discrete H)] [F.Full] [F.Faithful] [F.EssSurj] :
    (F.mapEquivariantObject H).EssSurj where
  mem_essImage Y := ⟨_, ⟨F.mapPreimageEquivariantObjectIso Y (F.objObjPreimageIso Y.obj)⟩⟩

/-- An equivariant functor that is an equivalence induces an equivalence between the categories of
equivariant objects. -/
instance (F : C ⥤ D) [F.LeftLinear (Discrete H)] [F.IsEquivalence] :
    (F.mapEquivariantObject H).IsEquivalence where

end CategoryTheory.Functor
