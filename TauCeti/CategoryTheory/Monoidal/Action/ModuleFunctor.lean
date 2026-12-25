/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Scalar-linear module functors

The category `ModuleFunctor R C M N` bundles scalar-linear functors from `M` to `N`
with coherent `C`-module lineators. Morphisms are equivariant natural transformations.
The identity and composition retain these structures; `ModuleFunctor.forget` is the
faithful functor to `M ⥤ N`, and `ModuleFunctor.precompose` acts by an actual module
functor on objects and by left whiskering on equivariant transformations.

A module functor whose underlying functor is an equivalence has an inverse module functor
`ModuleFunctor.inv`, with unit and counit isomorphisms of module functors
`ModuleFunctor.unitIso` and `ModuleFunctor.counitIso`.

Module endofunctors of `M` form a monoidal category `ModuleFunctor.monoidalCategory` whose
tensor product is composition, `F ⊗ G = F ∘ G`; `ModuleFunctor.homMk` and `ModuleFunctor.isoMk`
build its morphisms and isomorphisms from left-linear natural transformations.

These categories and precomposition are used to construct dual tensor categories
and their actions on categories of module functors.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.2, Definition 7.2.1, module functors and module equivalences; §§7.11–7.12, module
  functors and dual categories.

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
@[expose] def id : ModuleFunctor R C M M where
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
@[expose] def comp (F : ModuleFunctor R C M N) (G : ModuleFunctor R C N P) :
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

/-- Precompose module functors and equivariant transformations by an actual module functor. -/
@[expose] def precompose (F : ModuleFunctor R C L M) :
    ModuleFunctor R C M N ⥤ ModuleFunctor R C L N where
  obj G := comp F G
  map τ := by
    letI := τ.property
    exact ⟨Functor.whiskerLeft F.toFunctor τ.val, by
      exact NatTrans.IsLeftLinear.whiskerLeft (C := C) (F₁ := F.toFunctor) τ.val⟩
  map_id G := by
    apply hom_ext
    ext x
    rfl
  map_comp τ σ := by
    apply hom_ext
    ext x
    rfl



/-- Precomposition retains the actual composite module functor and its chosen lineators. -/
theorem precompose_obj (F : ModuleFunctor R C L M) (G : ModuleFunctor R C M N) :
    (precompose F).obj G = comp F G := by
  rfl

/-- Precomposition uses the underlying composite functor. -/
@[simp] theorem precompose_obj_toFunctor (F : ModuleFunctor R C L M)
    (G : ModuleFunctor R C M N) :
    ((precompose F).obj G).toFunctor = F.toFunctor ⋙ G.toFunctor := (rfl)

/-- Precomposition sends every equivariant transformation to left whiskering. -/
@[simp] theorem precompose_map_val (F : ModuleFunctor R C L M)
    {G H : ModuleFunctor R C M N} (τ : G ⟶ H) :
    ((precompose F).map τ).val =
      Functor.whiskerLeft F.toFunctor τ.val := (rfl)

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

/-! ### The tensor product of module endofunctors

Module endofunctors of `M` form a monoidal category whose tensor product is composition, in the
order `F ⊗ G = F ∘ G`: the functor `F ⊗ G` first applies `G` and then `F`. This is the order of
Mathlib's `MonoidalLeftAction.curriedActionMop`, which takes values in the monoidal opposite of
`M ⥤ M`, and of the dual category `C*_M` of [EGNO, §7.12], in which the regular module gives the
reverse of `C`. -/

/-- The monoidal structure on module endofunctors with composition `F ⊗ G = G ⋙ F` as tensor
product and the identity module functor as unit. -/
instance monoidalCategory : MonoidalCategory (ModuleFunctor R C M M) where
  tensorObj F G :=
    { toFunctor := G.toFunctor ⋙ F.toFunctor
      isAdditive := inferInstance
      isLinear := inferInstance
      leftLinear := inferInstance }
  whiskerLeft F _ _ τ := homMk (Functor.whiskerRight τ.val F.toFunctor)
  whiskerRight τ G := homMk (Functor.whiskerLeft G.toFunctor τ.val)
  tensorHom τ σ := homMk (σ.val ◫ τ.val)
  tensorUnit :=
    { toFunctor := 𝟭 M
      isAdditive := inferInstance
      isLinear := inferInstance
      leftLinear := inferInstance }
  associator F G H :=
    isoMk (Functor.associator H.toFunctor G.toFunctor F.toFunctor).symm
      (inferInstanceAs (NatTrans.IsLeftLinear
        (Functor.associator H.toFunctor G.toFunctor F.toFunctor).inv C))
  leftUnitor F := isoMk F.toFunctor.rightUnitor inferInstance
  rightUnitor F := isoMk F.toFunctor.leftUnitor inferInstance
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

end ModuleFunctor
end TauCeti
