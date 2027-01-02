/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Opposite

/-!
# Scalar-linear module functors

The category `ModuleFunctor R C M N` bundles scalar-linear functors from `M` to `N`
with coherent `C`-module lineators. Morphisms are equivariant natural transformations.
The identity and composition retain these structures; `ModuleFunctor.forget` is the
faithful functor to `M ⥤ N`, and `ModuleFunctor.precompose` acts by an actual module
functor on objects and by left whiskering on equivariant transformations.
Equivariant transformations are whiskered on either side by module functors
(`ModuleFunctor.compWhiskerLeft`, `ModuleFunctor.compWhiskerRight`), and composition is
associative and unital up to the isomorphisms of module functors `ModuleFunctor.compAssoc`,
`ModuleFunctor.idComp` and `ModuleFunctor.compId`, which are natural and satisfy the pentagon and
triangle identities. `ModuleFunctor.id` and `ModuleFunctor.comp` are reducible so that `simp`
can identify their underlying functors with `𝟭 M` and `F.toFunctor ⋙ G.toFunctor` when working
with components.

A module functor whose underlying functor is an equivalence has an inverse module functor
`ModuleFunctor.inv`, with unit and counit isomorphisms of module functors
`ModuleFunctor.unitIso` and `ModuleFunctor.counitIso`.

Module endofunctors of `M` form a monoidal category `ModuleFunctor.monoidalCategory` whose
tensor product is composition, `F ⊗ G = F ∘ G`, with these associativity and unit isomorphisms;
`ModuleFunctor.homMk` and `ModuleFunctor.isoMk` build its morphisms and isomorphisms from
left-linear natural transformations.

Module endofunctors act on the left on `M` by evaluation, `F ⊙ₗ m = F m`, with identity
associator and unitor (`ModuleFunctor.evaluationAction`); the corresponding curried action
`curriedActionMop (ModuleFunctor R C M M) M` forgets the lineators and is faithful.

These categories and precomposition are used to construct dual tensor categories
and their actions on categories of module functors.

A morphism of module functors is an isomorphism exactly when its underlying natural
transformation is (`ModuleFunctor.isIso_iff_isIso_val`), since the inverse of an invertible
equivariant transformation is equivariant (`NatTrans.IsLeftLinear.inv`).

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.2, module functors and their composition, and Definition 7.2.1, module equivalences;
  §§7.11–7.12, categories of module functors and dual categories.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/
public section
noncomputable section
namespace TauCeti
open CategoryTheory
open MonoidalCategory MonoidalLeftAction
variable (R : Type*) [Semiring R] (C : Type*) [Category* C] [MonoidalCategory C]
  (M : Type*) [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  (N : Type*) [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
/-- A scalar-linear functor with chosen coherent module lineators. -/
structure ModuleFunctor where
  /-- The underlying functor. -/
  toFunctor : M ⥤ N
  /-- The functor preserves sums of morphisms. -/
  isAdditive : toFunctor.Additive
  /-- The functor preserves scalar multiplication. -/
  isLinear : toFunctor.Linear R
  /-- The chosen module lineators and their unit and associativity coherence. -/
  leftLinear : toFunctor.LeftLinear C

attribute [instance] ModuleFunctor.isAdditive ModuleFunctor.isLinear ModuleFunctor.leftLinear

variable {R C M N}

namespace ModuleFunctor

/-- Equivariant natural transformations are the morphisms between module functors. -/
instance category : Category (ModuleFunctor R C M N) where
  Hom F G := {τ : F.toFunctor ⟶ G.toFunctor // NatTrans.IsLeftLinear τ C}
  id F := ⟨𝟙 F.toFunctor, inferInstance⟩
  comp τ σ := by
    letI := τ.property
    letI := σ.property
    exact ⟨τ.val ≫ σ.val, inferInstance⟩
  id_comp τ := Subtype.ext (Category.id_comp τ.val)
  comp_id τ := Subtype.ext (Category.comp_id τ.val)
  assoc τ σ υ := Subtype.ext (Category.assoc τ.val σ.val υ.val)


/-- Equivariant transformations agree when their underlying natural transformations agree. -/
@[ext] theorem hom_ext {F G : ModuleFunctor R C M N} {τ σ : F ⟶ G}
    (h : τ.val = σ.val) : τ = σ := Subtype.ext h

/-- The identity equivariant transformation is the underlying identity transformation. -/
@[simp] theorem id_val (F : ModuleFunctor R C M N) :
    (𝟙 F : F ⟶ F).val = 𝟙 F.toFunctor := (rfl)

/-- The underlying transformation of a composite is vertical composition. -/
@[simp] theorem comp_val {F G H : ModuleFunctor R C M N} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).val = τ.val ≫ σ.val := (rfl)

/-- The identity module functor has the native identity lineators. -/
@[expose, reducible] def id : ModuleFunctor R C M M where
  toFunctor := 𝟭 M
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := inferInstance

/-- The identity module functor has the identity underlying functor. -/
@[simp] theorem id_toFunctor :
    (id (R := R) (C := C) (M := M)).toFunctor = 𝟭 M := (rfl)

/-- The identity module functor's lax lineator is the identity. -/
@[simp] theorem id_μₗ (c : C) (x : M) :
    Functor.LaxLeftLinear.μₗ (id (R := R) (C := C) (M := M)).toFunctor c x =
      𝟙 (c ⊙ₗ x) := (rfl)

/-- The identity module functor's oplax lineator is the identity. -/
@[simp] theorem id_δₗ (c : C) (x : M) :
    Functor.OplaxLeftLinear.δₗ (id (R := R) (C := C) (M := M)).toFunctor c x =
      𝟙 (c ⊙ₗ x) := (rfl)

variable {P : Type*} [Category* P] [Preadditive P] [Linear R P] [MonoidalLeftAction C P]
  {L : Type*} [Category* L] [Preadditive L] [Linear R L] [MonoidalLeftAction C L]

/-- Compose module functors using the native composite left-linear structure. -/
@[expose, reducible] def comp (F : ModuleFunctor R C M N) (G : ModuleFunctor R C N P) :
    ModuleFunctor R C M P where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := Functor.LeftLinear.comp (C := C) F.toFunctor G.toFunctor

/-- The underlying functor of module-functor composition is functor composition. -/
@[simp] theorem comp_toFunctor (F : ModuleFunctor R C M N) (G : ModuleFunctor R C N P) :
    (comp F G).toFunctor = F.toFunctor ⋙ G.toFunctor := by
  rfl

/-- The lax lineator of a composite is the composite of the actual module lineators. -/
@[simp]
theorem comp_μₗ (F : ModuleFunctor R C M N) (G : ModuleFunctor R C N P)
    (c : C) (x : M) :
    Functor.LaxLeftLinear.μₗ (comp F G).toFunctor c x =
      Functor.LaxLeftLinear.μₗ G.toFunctor c (F.toFunctor.obj x) ≫
        G.toFunctor.map (Functor.LaxLeftLinear.μₗ F.toFunctor c x) := (rfl)

/-- The oplax lineator of a composite uses the native composite oplax lineators. -/
@[simp]
theorem comp_δₗ (F : ModuleFunctor R C M N) (G : ModuleFunctor R C N P)
    (c : C) (x : M) :
    Functor.OplaxLeftLinear.δₗ (comp F G).toFunctor c x =
      G.toFunctor.map (Functor.OplaxLeftLinear.δₗ F.toFunctor c x) ≫
        Functor.OplaxLeftLinear.δₗ G.toFunctor c (F.toFunctor.obj x) := (rfl)



/-- Forget a module functor and an equivariant transformation to their underlying data. -/
@[expose] def forget : ModuleFunctor R C M N ⥤ (M ⥤ N) where
  obj F := F.toFunctor
  map τ := τ.val
  map_id _ := (rfl)
  map_comp _ _ := (rfl)

/-- Forgetting a module functor gives its underlying functor. -/
@[simp] theorem forget_obj (F : ModuleFunctor R C M N) :
    (forget (R := R) (C := C) (M := M) (N := N)).obj F = F.toFunctor := (rfl)

/-- Forgetting an equivariant transformation gives its underlying natural transformation. -/
@[simp] theorem forget_map {F G : ModuleFunctor R C M N} (τ : F ⟶ G) :
    (forget (R := R) (C := C) (M := M) (N := N)).map τ =
      τ.val := (rfl)

/-- Equivariant transformations are determined by their underlying natural transformation. -/
instance forget_faithful : (forget (R := R) (C := C) (M := M) (N := N)).Faithful where
  map_injective := fun h => hom_ext h

section LeftWhiskering
variable (F : ModuleFunctor R C L M) {G G' G'' : ModuleFunctor R C M N}

/-- Whisker an equivariant transformation `σ : G ⟶ G'` on the left by a module functor `F`. -/
def compWhiskerLeft (σ : G ⟶ G') : comp F G ⟶ comp F G' := by
  letI := σ.property
  exact ⟨Functor.whiskerLeft F.toFunctor σ.val,
    NatTrans.IsLeftLinear.whiskerLeft (C := C) (F₁ := F.toFunctor) σ.val⟩

/-- Left whiskering of module functors is left whiskering of the underlying transformations. -/
@[simp] theorem compWhiskerLeft_val (σ : G ⟶ G') :
    (compWhiskerLeft F σ).val = Functor.whiskerLeft F.toFunctor σ.val := (rfl)

/-- Left whiskering preserves identities. -/
@[simp] theorem compWhiskerLeft_id : compWhiskerLeft F (𝟙 G) = 𝟙 (comp F G) := (rfl)

/-- Left whiskering preserves composition. -/
@[simp] theorem compWhiskerLeft_comp (σ : G ⟶ G') (σ' : G' ⟶ G'') :
    compWhiskerLeft F (σ ≫ σ') = compWhiskerLeft F σ ≫ compWhiskerLeft F σ' := (rfl)

end LeftWhiskering

/-- Precompose module functors and equivariant transformations by an actual module functor. -/
@[expose, reducible] def precompose (F : ModuleFunctor R C L M) :
    ModuleFunctor R C M N ⥤ ModuleFunctor R C L N where
  obj G := comp F G
  map τ := compWhiskerLeft F τ
  map_id _ := compWhiskerLeft_id F
  map_comp τ σ := compWhiskerLeft_comp F τ σ

/-- Precomposition retains the actual composite module functor and its chosen lineators. -/
@[simp] theorem precompose_obj (F : ModuleFunctor R C L M) (G : ModuleFunctor R C M N) :
    (precompose F).obj G = comp F G := by
  rfl

section Hom

variable {F G : ModuleFunctor R C M N}

/-- The morphism of module functors given by a left-linear natural transformation. -/
@[expose] def homMk (τ : F.toFunctor ⟶ G.toFunctor) [NatTrans.IsLeftLinear τ C] : F ⟶ G :=
  ⟨τ, inferInstance⟩

/-- The underlying transformation of `homMk τ` is `τ`. -/
@[simp] theorem homMk_val (τ : F.toFunctor ⟶ G.toFunctor) [NatTrans.IsLeftLinear τ C] :
    (homMk τ).val = τ := (rfl)

/-- The underlying transformation of a morphism of module functors is left-linear. -/
instance (τ : F ⟶ G) : NatTrans.IsLeftLinear τ.val C := τ.property

/-- The isomorphism of module functors given by a natural isomorphism whose forward map is
left-linear; its inverse is then left-linear as well. -/
@[expose] def isoMk (e : F.toFunctor ≅ G.toFunctor) (he : NatTrans.IsLeftLinear e.hom C) :
    F ≅ G where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, inferInstance⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The forward map of `isoMk e` is `e.hom`. -/
@[simp] theorem isoMk_hom_val (e : F.toFunctor ≅ G.toFunctor)
    (he : NatTrans.IsLeftLinear e.hom C) : (isoMk e he).hom.val = e.hom := (rfl)

/-- The inverse map of `isoMk e` is `e.inv`. -/
@[simp] theorem isoMk_inv_val (e : F.toFunctor ≅ G.toFunctor)
    (he : NatTrans.IsLeftLinear e.hom C) : (isoMk e he).inv.val = e.inv := (rfl)

end Hom

/-- An equivariant transformation whose underlying natural transformation is invertible is an
isomorphism of module functors: the inverse natural transformation is again equivariant. -/
instance forget_reflectsIsomorphisms :
    (forget (R := R) (C := C) (M := M) (N := N)).ReflectsIsomorphisms where
  reflects {F G} τ (_ : IsIso τ.val) := by
    exact (isoMk (asIso τ.val) τ.property).isIso_hom

/-- A morphism of module functors is an isomorphism if and only if its underlying natural
transformation is. -/
theorem isIso_iff_isIso_val {F G : ModuleFunctor R C M N} (τ : F ⟶ G) :
    IsIso τ ↔ IsIso τ.val :=
  (isIso_iff_of_reflects_iso τ (forget (R := R) (C := C) (M := M) (N := N))).symm

/-- The underlying natural transformation of an isomorphism of module functors is invertible. -/
instance isIso_val {F G : ModuleFunctor R C M N} (τ : F ⟶ G) [IsIso τ] : IsIso τ.val :=
  (isIso_iff_isIso_val τ).1 ‹_›

/-- The inverse of an isomorphism of module functors has the inverse underlying natural
transformation. -/
@[simp] theorem inv_val {F G : ModuleFunctor R C M N} (τ : F ⟶ G) [IsIso τ] :
    (CategoryTheory.inv τ).val = CategoryTheory.inv τ.val :=
  IsIso.eq_inv_of_hom_inv_id (congrArg Subtype.val (IsIso.hom_inv_id τ))

/-- A morphism of module functors is an isomorphism if and only if all of its components are. -/
theorem isIso_iff_forall_isIso_app {F G : ModuleFunctor R C M N} (τ : F ⟶ G) :
    IsIso τ ↔ ∀ x, IsIso (τ.val.app x) := by
  rw [isIso_iff_isIso_val, NatTrans.isIso_iff_isIso_app]

/-! ### Whiskering and coherence of composition

Composition of module functors is functorial in both variables, through left and right whiskering
of equivariant transformations, and it is associative and unital up to isomorphisms of module
functors whose components are identities. These satisfy the naturality, pentagon and triangle
identities of a bicategory. -/

section Whiskering

variable (F : ModuleFunctor R C L M) {G G' G'' : ModuleFunctor R C M N}

/-- Precomposition by `F` acts on equivariant transformations by left whiskering. -/
@[simp] theorem precompose_map (σ : G ⟶ G') : (precompose F).map σ = compWhiskerLeft F σ := (rfl)

variable {F} {F' F'' : ModuleFunctor R C L M} (G)

/-- Whisker an equivariant transformation `τ : F ⟶ F'` on the right by a module functor `G`. -/
def compWhiskerRight (τ : F ⟶ F') : comp F G ⟶ comp F' G := by
  letI := τ.property
  exact ⟨Functor.whiskerRight τ.val G.toFunctor,
    NatTrans.IsLeftLinear.whiskerRight (C := C) (G := G.toFunctor) τ.val⟩

/-- Right whiskering of module functors is right whiskering of the underlying
transformations. -/
@[simp] theorem compWhiskerRight_val (τ : F ⟶ F') :
    (compWhiskerRight G τ).val = Functor.whiskerRight τ.val G.toFunctor := (rfl)

/-- Right whiskering preserves identities. -/
@[simp] theorem compWhiskerRight_id : compWhiskerRight G (𝟙 F) = 𝟙 (comp F G) := by
  ext x
  exact G.toFunctor.map_id _

/-- Right whiskering preserves composition. -/
@[simp] theorem compWhiskerRight_comp (τ : F ⟶ F') (τ' : F' ⟶ F'') :
    compWhiskerRight G (τ ≫ τ') = compWhiskerRight G τ ≫ compWhiskerRight G τ' := by
  ext x
  exact G.toFunctor.map_comp _ _

variable {G}

/-- The interchange law: whiskering by equivariant transformations in either order agrees. -/
@[reassoc]
theorem compWhiskerLeft_comp_compWhiskerRight (τ : F ⟶ F') (σ : G ⟶ G') :
    compWhiskerLeft F σ ≫ compWhiskerRight G' τ =
      compWhiskerRight G τ ≫ compWhiskerLeft F' σ := by
  ext x
  exact (σ.val.naturality (τ.val.app x)).symm

end Whiskering

/-- Composition of module functors is associative up to the isomorphism of module functors
whose components are identities. -/
def compAssoc (F : ModuleFunctor R C L M) (G : ModuleFunctor R C M N)
    (H : ModuleFunctor R C N P) : comp (comp F G) H ≅ comp F (comp G H) :=
  isoMk (Functor.associator F.toFunctor G.toFunctor H.toFunctor)
    (inferInstanceAs (NatTrans.IsLeftLinear
      (Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom C))

/-- The identity module functor is a left unit for composition, up to the isomorphism of module
functors whose components are identities. -/
def idComp (F : ModuleFunctor R C M N) : comp id F ≅ F :=
  isoMk F.toFunctor.leftUnitor
    (inferInstanceAs (NatTrans.IsLeftLinear F.toFunctor.leftUnitor.hom C))

/-- The identity module functor is a right unit for composition, up to the isomorphism of module
functors whose components are identities. -/
def compId (F : ModuleFunctor R C M N) : comp F id ≅ F :=
  isoMk F.toFunctor.rightUnitor
    (inferInstanceAs (NatTrans.IsLeftLinear F.toFunctor.rightUnitor.hom C))

section Coherence

variable (F : ModuleFunctor R C L M) (G : ModuleFunctor R C M N) (H : ModuleFunctor R C N P)

/-- The associativity isomorphism of module functors has identity components. -/
@[simp] theorem compAssoc_hom_val :
    (compAssoc F G H).hom.val = (Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom :=
  (rfl)

/-- The inverse associativity isomorphism of module functors has identity components. -/
@[simp] theorem compAssoc_inv_val :
    (compAssoc F G H).inv.val = (Functor.associator F.toFunctor G.toFunctor H.toFunctor).inv :=
  (rfl)

/-- The left unit isomorphism of module functors has identity components. -/
@[simp] theorem idComp_hom_val : (idComp G).hom.val = G.toFunctor.leftUnitor.hom := (rfl)

/-- The inverse left unit isomorphism of module functors has identity components. -/
@[simp] theorem idComp_inv_val : (idComp G).inv.val = G.toFunctor.leftUnitor.inv := (rfl)

/-- The right unit isomorphism of module functors has identity components. -/
@[simp] theorem compId_hom_val : (compId G).hom.val = G.toFunctor.rightUnitor.hom := (rfl)

/-- The inverse right unit isomorphism of module functors has identity components. -/
@[simp] theorem compId_inv_val : (compId G).inv.val = G.toFunctor.rightUnitor.inv := (rfl)

/-- The left unit isomorphism of module functors is natural. -/
@[reassoc (attr := simp)]
theorem idComp_hom_naturality {G' : ModuleFunctor R C M N} (σ : G ⟶ G') :
    compWhiskerLeft id σ ≫ (idComp G').hom = (idComp G).hom ≫ σ := by
  ext x
  simp

/-- The right unit isomorphism of module functors is natural. -/
@[reassoc (attr := simp)]
theorem compId_hom_naturality {G' : ModuleFunctor R C M N} (σ : G ⟶ G') :
    compWhiskerRight id σ ≫ (compId G').hom = (compId G).hom ≫ σ := by
  ext x
  simp

/-- The associativity isomorphism of module functors is natural in its first variable. -/
@[reassoc (attr := simp)]
theorem compAssoc_hom_naturality_left {F' : ModuleFunctor R C L M} (τ : F ⟶ F') :
    compWhiskerRight H (compWhiskerRight G τ) ≫ (compAssoc F' G H).hom =
      (compAssoc F G H).hom ≫ compWhiskerRight (comp G H) τ := by
  ext x
  simp

/-- The associativity isomorphism of module functors is natural in its middle variable. -/
@[reassoc (attr := simp)]
theorem compAssoc_hom_naturality_middle {G' : ModuleFunctor R C M N} (σ : G ⟶ G') :
    compWhiskerRight H (compWhiskerLeft F σ) ≫ (compAssoc F G' H).hom =
      (compAssoc F G H).hom ≫ compWhiskerLeft F (compWhiskerRight H σ) := by
  ext x
  simp

/-- The associativity isomorphism of module functors is natural in its last variable. -/
@[reassoc (attr := simp)]
theorem compAssoc_hom_naturality_right {H' : ModuleFunctor R C N P} (υ : H ⟶ H') :
    compWhiskerLeft (comp F G) υ ≫ (compAssoc F G H').hom =
      (compAssoc F G H).hom ≫ compWhiskerLeft F (compWhiskerLeft G υ) := by
  ext x
  simp

/-- The pentagon identity for the associativity isomorphisms of module functors. -/
@[reassoc]
theorem compAssoc_pentagon {Q : Type*} [Category* Q] [Preadditive Q] [Linear R Q]
    [MonoidalLeftAction C Q] (K : ModuleFunctor R C P Q) :
    compWhiskerRight K (compAssoc F G H).hom ≫ (compAssoc F (comp G H) K).hom ≫
        compWhiskerLeft F (compAssoc G H K).hom =
      (compAssoc (comp F G) H K).hom ≫ (compAssoc F G (comp H K)).hom := by
  ext x
  simp

/-- The triangle identity relating the associativity and unit isomorphisms of module
functors. -/
@[reassoc]
theorem compAssoc_triangle :
    (compAssoc F id G).hom ≫ compWhiskerLeft F (idComp G).hom =
      compWhiskerRight G (compId F).hom := by
  ext x
  simp

/-- The left unit triangle identity: removing an identity module functor in front of a
composite agrees with removing it in front of the first factor. -/
@[reassoc]
theorem idComp_triangle :
    (compAssoc id G H).hom ≫ (idComp (comp G H)).hom = compWhiskerRight H (idComp G).hom := by
  ext x
  simp

/-- The inverse form of the left unit triangle identity. -/
@[reassoc]
theorem idComp_triangle_inv :
    (idComp (comp G H)).inv = compWhiskerRight H (idComp G).inv ≫ (compAssoc id G H).hom := by
  ext x
  simp

/-- The right unit triangle identity: removing an identity module functor after a composite
agrees with removing it after the last factor. -/
@[reassoc]
theorem compId_triangle :
    (compAssoc F G id).hom ≫ compWhiskerLeft F (compId G).hom = (compId (comp F G)).hom := by
  ext x
  simp

end Coherence

/-! ### Postcomposition

Postcomposition by a module functor `K` is the counterpart of `precompose`: it is functorial in
the module functor being postcomposed, with identity and composition comparisons
`postcomposeId` and `postcomposeComp` given by `compId` and `compAssoc`. -/

section Postcomposition

variable {Q : Type*} [Category* Q] [Preadditive Q] [Linear R Q] [MonoidalLeftAction C Q]

/-- Postcompose module functors and equivariant transformations by an actual module functor:
the functor `ModuleFunctor R C M N ⥤ ModuleFunctor R C M P` sending `H` to `comp H K`, which
whiskers transformations on the right by `K`. -/
@[expose, reducible] def postcompose (K : ModuleFunctor R C N P) :
    ModuleFunctor R C M N ⥤ ModuleFunctor R C M P where
  obj H := comp H K
  map τ := compWhiskerRight K τ
  map_id _ := compWhiskerRight_id K
  map_comp τ σ := compWhiskerRight_comp K τ σ

/-- Postcomposition retains the actual composite module functor and its chosen lineators. -/
@[simp] theorem postcompose_obj (K : ModuleFunctor R C N P) (H : ModuleFunctor R C M N) :
    (postcompose K).obj H = comp H K := (rfl)

/-- Postcomposition by `K` acts on equivariant transformations by right whiskering. -/
@[simp] theorem postcompose_map (K : ModuleFunctor R C N P) {H H' : ModuleFunctor R C M N}
    (σ : H ⟶ H') : (postcompose (M := M) K).map σ = compWhiskerRight K σ := (rfl)

/-- An equivariant transformation of module functors induces a transformation between the
postcomposition functors, by left whiskering. -/
def postcomposeMap {K K' : ModuleFunctor R C N P} (κ : K ⟶ K') :
    postcompose (M := M) K ⟶ postcompose (M := M) K' where
  app H := compWhiskerLeft H κ
  naturality {_ _} σ := compWhiskerLeft_comp_compWhiskerRight σ κ |>.symm

/-- The transformation induced by `κ` whiskers `κ` on the left by the module functor. -/
@[simp] theorem postcomposeMap_app {K K' : ModuleFunctor R C N P} (κ : K ⟶ K')
    (H : ModuleFunctor R C M N) :
    (postcomposeMap (M := M) κ).app H = compWhiskerLeft H κ := (rfl)

/-- Postcomposition by the identity module functor is isomorphic to the identity functor. -/
def postcomposeId : postcompose (M := M) (id : ModuleFunctor R C N N) ≅ 𝟭 _ :=
  NatIso.ofComponents compId (fun σ => compId_hom_naturality _ σ)

/-- Iterated postcomposition compares with postcomposition by the composite module functor. -/
def postcomposeComp (K : ModuleFunctor R C N P) (L : ModuleFunctor R C P Q) :
    postcompose (M := M) K ⋙ postcompose (M := M) L ≅ postcompose (M := M) (comp K L) :=
  NatIso.ofComponents (fun H => compAssoc H K L) (fun σ => compAssoc_hom_naturality_left _ _ _ σ)

/-- The comparison with the identity functor is the right unit isomorphism. -/
@[simp] theorem postcomposeId_hom_app (H : ModuleFunctor R C M N) :
    (postcomposeId (R := R) (C := C) (M := M) (N := N)).hom.app H = (compId H).hom := (rfl)

/-- The inverse comparison with the identity functor is the inverse right unit isomorphism. -/
@[simp] theorem postcomposeId_inv_app (H : ModuleFunctor R C M N) :
    (postcomposeId (R := R) (C := C) (M := M) (N := N)).inv.app H = (compId H).inv := (rfl)

/-- The comparison of iterated postcomposition is the associativity isomorphism. -/
@[simp] theorem postcomposeComp_hom_app (K : ModuleFunctor R C N P)
    (L : ModuleFunctor R C P Q) (H : ModuleFunctor R C M N) :
    (postcomposeComp (M := M) K L).hom.app H = (compAssoc H K L).hom := (rfl)

/-- The inverse comparison of iterated postcomposition is the inverse associativity
isomorphism. -/
@[simp] theorem postcomposeComp_inv_app (K : ModuleFunctor R C N P)
    (L : ModuleFunctor R C P Q) (H : ModuleFunctor R C M N) :
    (postcomposeComp (M := M) K L).inv.app H = (compAssoc H K L).inv := (rfl)

/-- Postcomposition is functorial: the identity transformation induces the identity. -/
@[simp] theorem postcomposeMap_id (K : ModuleFunctor R C N P) :
    postcomposeMap (M := M) (𝟙 K) = 𝟙 (postcompose (M := M) K) := by
  apply NatTrans.ext
  funext H
  exact compWhiskerLeft_id H

/-- Postcomposition is functorial: a composite transformation induces the composite. -/
@[simp] theorem postcomposeMap_comp {K K' K'' : ModuleFunctor R C N P}
    (κ : K ⟶ K') (υ : K' ⟶ K'') :
    postcomposeMap (M := M) (κ ≫ υ) =
      postcomposeMap (M := M) κ ≫ postcomposeMap (M := M) υ := by
  apply NatTrans.ext
  funext H
  exact compWhiskerLeft_comp H κ υ

end Postcomposition

/-! ### The tensor product of module endofunctors

Module endofunctors of `M` form a monoidal category whose tensor product is composition, in the
order `F ⊗ G = F ∘ G`: the functor `F ⊗ G` first applies `G` and then `F`. This is the order of
Mathlib's `MonoidalLeftAction.curriedActionMop`, which takes values in the monoidal opposite of
`M ⥤ M`, and of the dual category `C*_M` of [EGNO, §7.12], in which the regular module gives the
reverse of `C`. -/

/-- The monoidal structure on module endofunctors with composition `F ⊗ G = G ⋙ F` as tensor
product and the identity module functor as unit. -/
instance monoidalCategory : MonoidalCategory (ModuleFunctor R C M M) where
  tensorObj F G := comp G F
  whiskerLeft F _ _ τ := compWhiskerRight F τ
  whiskerRight τ G := compWhiskerLeft G τ
  tensorHom τ σ := homMk (σ.val ◫ τ.val)
  tensorUnit := id
  associator F G H := (compAssoc H G F).symm
  leftUnitor F := compId F
  rightUnitor F := idComp F
  tensorHom_def _ _ := by ext; simp
  id_tensorHom_id _ _ := by ext; simp
  tensorHom_comp_tensorHom _ _ _ _ := by ext; simp
  whiskerLeft_id _ _ := by ext; simp
  id_whiskerRight _ _ := by ext; simp
  associator_naturality _ _ _ := by ext; simp
  leftUnitor_naturality _ := by ext; simp
  rightUnitor_naturality _ := by ext; simp
  pentagon _ _ _ _ := by ext; simp
  triangle _ _ := by ext; simp

variable (F G : ModuleFunctor R C M M)

/-- The underlying functor of `F ⊗ G` is `G ⋙ F`. -/
@[simp] theorem tensorObj_toFunctor : (F ⊗ G).toFunctor = G.toFunctor ⋙ F.toFunctor := (rfl)

/-- The tensor product of module endofunctors is their composite as module functors. -/
theorem tensorObj_eq_comp : F ⊗ G = comp G F := (rfl)

/-- The tensor unit of module endofunctors is the identity module functor. -/
theorem tensorUnit_eq_id : 𝟙_ (ModuleFunctor R C M M) = id := (rfl)

/-- The associator of module endofunctors is the inverse associativity isomorphism of module
functors. -/
theorem associator_eq_compAssoc_symm (H : ModuleFunctor R C M M) :
    α_ F G H = (compAssoc H G F).symm := (rfl)

/-- The left unitor of module endofunctors is the right unit isomorphism of module functors. -/
theorem leftUnitor_eq_compId : λ_ F = compId F := (rfl)

/-- The right unitor of module endofunctors is the left unit isomorphism of module functors. -/
theorem rightUnitor_eq_idComp : ρ_ F = idComp F := (rfl)

/-- Monoidal left whiskering is right whiskering for module-functor composition. -/
theorem whiskerLeft_eq_compWhiskerRight {G₁ G₂ : ModuleFunctor R C M M} (τ : G₁ ⟶ G₂) :
    F ◁ τ = compWhiskerRight F τ := (rfl)

/-- Monoidal right whiskering is left whiskering for module-functor composition. -/
theorem whiskerRight_eq_compWhiskerLeft {F₁ F₂ : ModuleFunctor R C M M} (τ : F₁ ⟶ F₂) :
    τ ▷ G = compWhiskerLeft G τ := (rfl)

/-- The underlying functor of the tensor unit is the identity functor. -/
@[simp] theorem tensorUnit_toFunctor : (𝟙_ (ModuleFunctor R C M M)).toFunctor = 𝟭 M :=
  id_toFunctor

/-- The lax lineator of the tensor unit is the identity. -/
@[simp] theorem tensorUnit_μₗ (c : C) (x : M) :
    Functor.LaxLeftLinear.μₗ (𝟙_ (ModuleFunctor R C M M)).toFunctor c x = 𝟙 (c ⊙ₗ x) :=
  id_μₗ c x

/-- The oplax lineator of the tensor unit is the identity. -/
@[simp] theorem tensorUnit_δₗ (c : C) (x : M) :
    Functor.OplaxLeftLinear.δₗ (𝟙_ (ModuleFunctor R C M M)).toFunctor c x = 𝟙 (c ⊙ₗ x) :=
  id_δₗ c x

/-- The lax lineator of `F ⊗ G` applies the lineator of `F` and then `F` to that of `G`. -/
@[simp] theorem tensorObj_μₗ (c : C) (x : M) :
    Functor.LaxLeftLinear.μₗ (F ⊗ G).toFunctor c x =
      Functor.LaxLeftLinear.μₗ F.toFunctor c (G.toFunctor.obj x) ≫
        F.toFunctor.map (Functor.LaxLeftLinear.μₗ G.toFunctor c x) :=
  comp_μₗ G F c x

/-- The oplax lineator of `F ⊗ G` applies `F` to the lineator of `G` and then that of `F`. -/
@[simp] theorem tensorObj_δₗ (c : C) (x : M) :
    Functor.OplaxLeftLinear.δₗ (F ⊗ G).toFunctor c x =
      F.toFunctor.map (Functor.OplaxLeftLinear.δₗ G.toFunctor c x) ≫
        Functor.OplaxLeftLinear.δₗ F.toFunctor c (G.toFunctor.obj x) :=
  comp_δₗ G F c x

variable {F G}

/-- Left whiskering by `F` applies `F` to the components. -/
@[simp] theorem whiskerLeft_val {G' : ModuleFunctor R C M M} (τ : G ⟶ G') :
    (F ◁ τ).val = Functor.whiskerRight τ.val F.toFunctor := (rfl)

/-- Right whiskering by `G` evaluates the components at the values of `G`. -/
@[simp] theorem whiskerRight_val {F' : ModuleFunctor R C M M} (τ : F ⟶ F') :
    (τ ▷ G).val = Functor.whiskerLeft G.toFunctor τ.val := (rfl)

/-- The tensor product of two morphisms is their horizontal composite, in reverse order. -/
@[simp] theorem tensorHom_val {F' G' : ModuleFunctor R C M M} (τ : F ⟶ F') (σ : G ⟶ G') :
    (τ ⊗ₘ σ).val = σ.val ◫ τ.val := (rfl)

variable (F G) (H : ModuleFunctor R C M M)

/-- The associator of module endofunctors has identity components. -/
@[simp] theorem associator_hom_val :
    (α_ F G H).hom.val = (Functor.associator H.toFunctor G.toFunctor F.toFunctor).inv := (rfl)

/-- The inverse associator of module endofunctors has identity components. -/
@[simp] theorem associator_inv_val :
    (α_ F G H).inv.val = (Functor.associator H.toFunctor G.toFunctor F.toFunctor).hom := (rfl)

/-- The left unitor of module endofunctors has identity components. -/
@[simp] theorem leftUnitor_hom_val : (λ_ F).hom.val = F.toFunctor.rightUnitor.hom := (rfl)

/-- The inverse left unitor of module endofunctors has identity components. -/
@[simp] theorem leftUnitor_inv_val : (λ_ F).inv.val = F.toFunctor.rightUnitor.inv := (rfl)

/-- The right unitor of module endofunctors has identity components. -/
@[simp] theorem rightUnitor_hom_val : (ρ_ F).hom.val = F.toFunctor.leftUnitor.hom := (rfl)

/-- The inverse right unitor of module endofunctors has identity components. -/
@[simp] theorem rightUnitor_inv_val : (ρ_ F).inv.val = F.toFunctor.leftUnitor.inv := (rfl)

/-! ### Module equivalences

A module equivalence is a module functor whose underlying functor is an equivalence of categories
[EGNO, Definition 7.2.1]. Its inverse is again a module functor, with the lineators of
`CategoryTheory.Equivalence.inverseLeftLinear`, and the unit and counit of the equivalence are
isomorphisms of module functors. -/

section Equivalence

/-- The identity module functor is a module equivalence. -/
instance : (id : ModuleFunctor R C M M).toFunctor.IsEquivalence :=
  inferInstanceAs (𝟭 M).IsEquivalence

/-- A composite of module equivalences is a module equivalence. -/
instance (F : ModuleFunctor R C M N) (G : ModuleFunctor R C N P) [F.toFunctor.IsEquivalence]
    [G.toFunctor.IsEquivalence] : (comp F G).toFunctor.IsEquivalence :=
  inferInstanceAs (F.toFunctor ⋙ G.toFunctor).IsEquivalence

variable (F : ModuleFunctor R C M N) [F.toFunctor.IsEquivalence]

/-- The inverse of a module equivalence, as a module functor. Its lineators are those of
`Equivalence.inverseLeftLinear` for `F.toFunctor.asEquivalence`. -/
@[expose] def inv : ModuleFunctor R C N M :=
  letI : F.toFunctor.asEquivalence.functor.Additive := F.isAdditive
  letI : F.toFunctor.asEquivalence.functor.Linear R := F.isLinear
  letI : F.toFunctor.asEquivalence.functor.LeftLinear C := F.leftLinear
  { toFunctor := F.toFunctor.inv
    isAdditive := inferInstanceAs F.toFunctor.asEquivalence.inverse.Additive
    isLinear := inferInstanceAs (F.toFunctor.asEquivalence.inverse.Linear R)
    leftLinear := F.toFunctor.asEquivalence.inverseLeftLinear C }

/-- The underlying functor of the inverse of a module equivalence is the inverse functor. -/
@[simp] theorem inv_toFunctor : F.inv.toFunctor = F.toFunctor.inv := (rfl)

/-- The lax lineator of the inverse of a module equivalence `F` at `c` and `y` is the adjoint,
under the unit of the equivalence, of the oplax lineator of `F` followed by the counit. -/
theorem inv_μₗ (c : C) (y : N) :
    Functor.LaxLeftLinear.μₗ F.inv.toFunctor c y =
      F.toFunctor.asEquivalence.unit.app (c ⊙ₗ F.toFunctor.inv.obj y) ≫
        F.toFunctor.inv.map (Functor.OplaxLeftLinear.δₗ F.toFunctor c (F.toFunctor.inv.obj y) ≫
          c ⊴ₗ F.toFunctor.asEquivalence.counit.app y) :=
  letI : F.toFunctor.asEquivalence.functor.LeftLinear C := F.leftLinear
  F.toFunctor.asEquivalence.inverseLeftLinear_μₗ c y

/-- The oplax lineator of the inverse of a module equivalence is obtained from the lax lineator
of `F`, preceded by the inverse counit and followed by the inverse unit. -/
theorem inv_δₗ (c : C) (y : N) :
    Functor.OplaxLeftLinear.δₗ F.inv.toFunctor c y =
      F.toFunctor.inv.map
          (c ⊴ₗ F.toFunctor.asEquivalence.counitInv.app y ≫
            Functor.LaxLeftLinear.μₗ F.toFunctor c (F.toFunctor.inv.obj y)) ≫
        F.toFunctor.asEquivalence.unitInv.app (c ⊙ₗ F.toFunctor.inv.obj y) :=
  letI : F.toFunctor.asEquivalence.functor.LeftLinear C := F.leftLinear
  F.toFunctor.asEquivalence.inverseLeftLinear_δₗ c y

/-- The inverse of a module equivalence is an equivalence of categories. -/
instance : F.inv.toFunctor.IsEquivalence :=
  inferInstanceAs F.toFunctor.inv.IsEquivalence

/-- The unit of a module equivalence, as an isomorphism of module functors
`id ≅ comp F F.inv`. -/
def unitIso : id ≅ comp F F.inv :=
  letI : F.toFunctor.asEquivalence.functor.LeftLinear C := F.leftLinear
  letI := F.toFunctor.asEquivalence.inverseLeftLinear C
  isoMk F.toFunctor.asEquivalence.unitIso
    (F.toFunctor.asEquivalence.isLeftLinear_unit C)

/-- The counit of a module equivalence, as an isomorphism of module functors
`comp F.inv F ≅ id`. -/
def counitIso : comp F.inv F ≅ id :=
  letI : F.toFunctor.asEquivalence.functor.LeftLinear C := F.leftLinear
  letI := F.toFunctor.asEquivalence.inverseLeftLinear C
  isoMk F.toFunctor.asEquivalence.counitIso
    (F.toFunctor.asEquivalence.isLeftLinear_counit C)

/-- The unit isomorphism of a module equivalence is the unit of the underlying equivalence. -/
@[simp] theorem unitIso_hom_val :
    (unitIso F).hom.val = F.toFunctor.asEquivalence.unit := (rfl)

/-- The inverse unit isomorphism of a module equivalence is the inverse unit of the underlying
equivalence. -/
@[simp] theorem unitIso_inv_val :
    (unitIso F).inv.val = F.toFunctor.asEquivalence.unitInv := (rfl)

/-- The counit isomorphism of a module equivalence is the counit of the underlying
equivalence. -/
@[simp] theorem counitIso_hom_val :
    (counitIso F).hom.val = F.toFunctor.asEquivalence.counit := (rfl)

/-- The inverse counit isomorphism of a module equivalence is the inverse counit of the
underlying equivalence. -/
@[simp] theorem counitIso_inv_val :
    (counitIso F).inv.val = F.toFunctor.asEquivalence.counitInv := (rfl)

/-- The triangle identity of a module equivalence: `F` applied to the unit, followed by the
counit at `F x`, is the identity. -/
@[reassoc]
theorem map_unitIso_hom_val_app_comp_counitIso_hom_val_app (x : M) :
    F.toFunctor.map ((unitIso F).hom.val.app x) ≫
      (counitIso F).hom.val.app (F.toFunctor.obj x) = 𝟙 (F.toFunctor.obj x) :=
  F.toFunctor.asEquivalence.functor_unit_comp x

end Equivalence

/-! ### Evaluation action -/

variable (R C M)

/-- The module endofunctors of `M` act on the left on `M` by evaluation, `F ⊙ₗ m = F m`, with
identity associator and unitor: the tensor product `F ⊗ G = G ⋙ F` evaluates as `F (G m)`. -/
instance evaluationAction : MonoidalLeftAction (ModuleFunctor R C M M) M where
  actionObj F m := F.toFunctor.obj m
  actionHomLeft τ m := τ.val.app m
  actionHomRight F _ _ f := F.toFunctor.map f
  actionAssocIso _ _ _ := Iso.refl _
  actionUnitIso _ := Iso.refl _
  -- These goals are stated through this action's fields and its `Iso.refl` associators, so
  -- expose the underlying functor components before the whiskering lemmas can match.
  whiskerLeft_actionHomLeft F {G G'} τ m := by
    change (F ◁ τ).val.app m = 𝟙 _ ≫ F.toFunctor.map (τ.val.app m) ≫ 𝟙 _
    simp only [whiskerLeft_val, Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
  whiskerRight_actionHomLeft {F G} H τ m := by
    change (τ ▷ H).val.app m = 𝟙 _ ≫ τ.val.app (H.toFunctor.obj m) ≫ 𝟙 _
    simp only [whiskerRight_val, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id]

variable {R C M}

/-- The curried evaluation action forgets the lineators. -/
theorem curriedActionMop_evaluationAction :
    curriedActionMop (ModuleFunctor R C M M) M = forget ⋙ mopFunctor (M ⥤ M) := (rfl)

/-- The curried evaluation action is faithful: it forgets the lineators and passes to the monoidal
opposite, both faithfully. -/
instance curriedActionMop_evaluationAction_faithful :
    (curriedActionMop (ModuleFunctor R C M M) M).Faithful :=
  inferInstanceAs (forget ⋙ mopFunctor (M ⥤ M)).Faithful

/-- A module endofunctor acts on `m` by evaluation. -/
@[simp] theorem evaluationAction_actionObj (F : ModuleFunctor R C M M) (m : M) :
    F ⊙ₗ m = F.toFunctor.obj m := (rfl)

/-- An equivariant transformation acts by its component. -/
@[simp] theorem evaluationAction_actionHomLeft {F G : ModuleFunctor R C M M} (τ : F ⟶ G)
    (m : M) : τ ⊵ₗ m = τ.val.app m := (rfl)

/-- A module endofunctor acts on morphisms by its underlying functor. -/
@[simp] theorem evaluationAction_actionHomRight (F : ModuleFunctor R C M M) {m m' : M}
    (f : m ⟶ m') : F ⊴ₗ f = F.toFunctor.map f := (rfl)

/-- The associator of the evaluation action is the identity of `F (G m)`. -/
@[simp] theorem evaluationAction_actionAssocIso_hom (F G : ModuleFunctor R C M M) (m : M) :
    (αₗ F G m).hom = 𝟙 (F.toFunctor.obj (G.toFunctor.obj m)) := (rfl)

/-- The inverse associator of the evaluation action is the identity of `F (G m)`. -/
@[simp] theorem evaluationAction_actionAssocIso_inv (F G : ModuleFunctor R C M M) (m : M) :
    (αₗ F G m).inv = 𝟙 (F.toFunctor.obj (G.toFunctor.obj m)) := (rfl)

/-- The unitor of the evaluation action is the identity of `m`. -/
@[simp] theorem evaluationAction_actionUnitIso_hom (m : M) :
    (λₗ[ModuleFunctor R C M M] m).hom = 𝟙 m := (rfl)

/-- The inverse unitor of the evaluation action is the identity of `m`. -/
@[simp] theorem evaluationAction_actionUnitIso_inv (m : M) :
    (λₗ[ModuleFunctor R C M M] m).inv = 𝟙 m := (rfl)

/-- The action functor of a module endofunctor for the evaluation action is additive. -/
instance (F : ModuleFunctor R C M M) : (actionLeft M F).Additive :=
  inferInstanceAs F.toFunctor.Additive

/-- The action functor of a module endofunctor for the evaluation action is linear. -/
instance (F : ModuleFunctor R C M M) : (actionLeft M F).Linear R :=
  inferInstanceAs (F.toFunctor.Linear R)

end ModuleFunctor
end TauCeti
