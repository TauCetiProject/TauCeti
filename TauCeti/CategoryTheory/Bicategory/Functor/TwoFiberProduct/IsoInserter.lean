/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Inserter.UniversalProperty
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Iso-inserters of pseudofunctors

Let `α β : F ⟶ H` be two strong transformations between pseudofunctors
`LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`. Their iso-inserter classifies objects `x` of `F` with an isomorphism
`α x ≅ β x`. It is the 2-fibre product `F ×_{H × H} H` of `(α, β) : F ⟶ H × H` with the diagonal of
`H`, and we take this as the definition (`TauCeti.Stack.isoInserter`). So the iso-inserter of two
morphisms of stacks is a stack, by the instances for products and 2-fibre products. An object of
this 2-fibre product over `X` is an object `x` of `F` together with an object `h` of `H` and two
isomorphisms `α x ≅ h` and `β x ≅ h`; this file provides the interface in which `h` does not appear.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.fstCompπIsoSnd`: for `z : L ⟶ pi (fun _ : I ↦ H)`, the `i`-th
  component `fst ≫ z ≫ π i ≅ snd` of the `2`-cell of the 2-fibre product of `z` with the diagonal.
* `TauCeti.Stack.isoInserter`: the iso-inserter of two strong transformations.
* `TauCeti.Stack.isoInserter.forget`, `TauCeti.Stack.isoInserter.iso`: the projection to `F` and the
  universal invertible `2`-cell `forget ≫ α ≅ forget ≫ β`.
* `TauCeti.Stack.isoInserter.mk`: the object given by an object `x` of `F` and an isomorphism
  `α x ≅ β x`.
* `TauCeti.Stack.isoInserter.structureIso_map_obj_hom`: the isomorphism `α x ≅ β x` of the pullback
  of an object.
* `TauCeti.Stack.isoInserter.exists_map_forget_eq_iff`: a morphism of `F` comes from a (unique)
  morphism of the iso-inserter if and only if it is compatible with the isomorphisms.
* `TauCeti.Stack.isoInserter.objIsoMk`: the isomorphism between objects of the iso-inserter given by
  a compatible isomorphism in `F`.
* `TauCeti.Stack.isoInserter.objEquiv`: the category of objects of the iso-inserter over `X` is the
  category of objects `x` of `F` over `X` with an isomorphism `α x ≅ β x`.
* `TauCeti.Stack.isoInserter.lift`: the morphism into the iso-inserter given by `a : K ⟶ F` and
  `e : a ≫ α ≅ a ≫ β`.
* `TauCeti.Stack.isoInserter.map`: the morphism between two iso-inserters given by morphisms
  `F ⟶ F'` and `H ⟶ H'` that commute with `α` and `β` up to invertible `2`-cells.
* `TauCeti.Stack.isoInserter.homMk`, `TauCeti.Stack.isoInserter.isoMk`,
  `TauCeti.Stack.isoInserter.hom_ext`: modifications between morphisms into the iso-inserter.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F H K L : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

namespace twoFiberProduct

section fstCompπIsoSnd

variable {I : Type v'} (z : L ⟶ pi.{v'} fun _ : I ↦ H)

/-- For `z : L ⟶ pi (fun _ : I ↦ H)`, the `i`-th component `fst ≫ z ≫ π i ≅ snd` of the
`2`-cell of the 2-fibre product of `z` with the diagonal of `H`: over `X`, its component at
`(l, h, ψ)` is `ψ i : (z l) i ≅ h` (`fstCompπIsoSnd_hom_as_app_toNatTrans_app`). -/
def fstCompπIsoSnd (i : I) :
    fst z (pi.lift fun _ ↦ 𝟙 H) ≫ z ≫ pi.π _ i ≅ snd z (pi.lift fun _ ↦ 𝟙 H) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (iso _ _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (pi.liftCompπ _ i) ≪≫ ρ_ _

@[simp]
lemma fstCompπIsoSnd_hom_as_app_toNatTrans_app (i : I)
    (X : LocallyDiscrete Cᵒᵖ) (k : (twoFiberProduct z (pi.lift fun _ ↦ 𝟙 H)).obj X) :
    ((fstCompπIsoSnd z i).hom.as.app X).toNatTrans.app k = k.iso.hom i := by
  -- The associators and unitors of strong transformations, and the components of
  -- `pi.liftCompπ`, have identities as components; `change` evaluates them.
  change 𝟙 _ ≫ k.iso.hom i ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

@[simp]
lemma fstCompπIsoSnd_inv_as_app_toNatTrans_app (i : I)
    (X : LocallyDiscrete Cᵒᵖ) (k : (twoFiberProduct z (pi.lift fun _ ↦ 𝟙 H)).obj X) :
    ((fstCompπIsoSnd z i).inv.as.app X).toNatTrans.app k = k.iso.inv i := by
  -- As for `fstCompπIsoSnd_hom_as_app_toNatTrans_app`, with the composite in the inverse order.
  change (((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ k.iso.inv i) ≫ 𝟙 _ = _
  simp

end fstCompπIsoSnd

end twoFiberProduct

variable (α β : F ⟶ H)

/-- The **iso-inserter** of two strong transformations `α β : F ⟶ H`: the pseudofunctor of objects
`x` of `F` with an isomorphism `α x ≅ β x`, realised as the 2-fibre product of `(α, β) : F ⟶ H × H`
with the diagonal of `H`. It abbreviates a 2-fibre product, so that it is a stack, or fibred in
groupoids, whenever instance search finds this for `F` and `H`. -/
abbrev isoInserter : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'} :=
  twoFiberProduct.{u', v'} (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![α, β] i.down)
    (pi.lift.{v'} fun _ ↦ 𝟙 H)

namespace isoInserter

-- The body is exposed because the objects underlying `mk x φ` and `lift α β a e` are given by
-- unfolding it. It is not an abbreviation, so that `simp` lemmas can be stated for `forget`.
/-- The projection of the iso-inserter to `F`, which forgets the isomorphism. -/
@[expose]
def forget : isoInserter.{u', v'} α β ⟶ F :=
  twoFiberProduct.fst.{u', v'} _ _

variable {α β} in
/-- The naturality isomorphisms of `forget` are identities. -/
@[simp]
lemma forget_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (k : (isoInserter.{u', v'} α β).obj X) :
    ((forget.{u', v'} α β).naturality f).hom.toNatTrans.app k = 𝟙 _ :=
  (rfl)

variable {α β} in
/-- The inverses of the naturality isomorphisms of `forget` are identities. -/
@[simp]
lemma forget_naturality_inv_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (k : (isoInserter.{u', v'} α β).obj X) :
    ((forget.{u', v'} α β).naturality f).inv.toNatTrans.app k = 𝟙 _ :=
  (rfl)

/-- The universal `2`-cell `forget ≫ α ≅ forget ≫ β` of the iso-inserter. -/
def iso : forget.{u', v'} α β ≫ α ≅ forget.{u', v'} α β ≫ β :=
  let z : F ⟶ pi.{v'} fun _ : ULift.{v'} (Fin 2) ↦ H := pi.lift fun i ↦ ![α, β] i.down
  whiskerLeftIso (forget α β) (pi.liftCompπ (fun i : ULift.{v'} (Fin 2) ↦ ![α, β] i.down)
      (ULift.up 0)).symm ≪≫
    twoFiberProduct.fstCompπIsoSnd z (ULift.up 0) ≪≫
    (twoFiberProduct.fstCompπIsoSnd z (ULift.up 1)).symm ≪≫
    whiskerLeftIso (forget α β) (pi.liftCompπ (fun i : ULift.{v'} (Fin 2) ↦ ![α, β] i.down)
      (ULift.up 1))

variable {α β} {X : LocallyDiscrete Cᵒᵖ}

/-- The projection of the iso-inserter to the auxiliary object `h` of `H`. -/
private abbrev aux : isoInserter.{u', v'} α β ⟶ H :=
  twoFiberProduct.snd.{u', v'} _ _

/-- The isomorphism `α x ≅ h` of an object `(x, h, ψ)` of the iso-inserter: the `0`-th component of
`ψ`, with its source and target written through the projections so that it can be rewritten with. -/
private abbrev isoZero (k : (isoInserter.{u', v'} α β).obj X) :
    (α.app X).toFunctor.obj (((forget.{u', v'} α β).app X).toFunctor.obj k) ≅
      ((aux.{u', v'} (α := α) (β := β)).app X).toFunctor.obj k :=
  Pi.isoApp k.iso ⟨0⟩

/-- The isomorphism `β x ≅ h` of an object `(x, h, ψ)` of the iso-inserter: the `1`-st component of
`ψ`, with its source and target written through the projections so that it can be rewritten with. -/
private abbrev isoOne (k : (isoInserter.{u', v'} α β).obj X) :
    (β.app X).toFunctor.obj (((forget.{u', v'} α β).app X).toFunctor.obj k) ≅
      ((aux.{u', v'} (α := α) (β := β)).app X).toFunctor.obj k :=
  Pi.isoApp k.iso ⟨1⟩

/-- The isomorphism `α x ≅ β x` of an object of the iso-inserter with underlying object `x`. -/
def structureIso (k : (isoInserter.{u', v'} α β).obj X) :
    (α.app X).toFunctor.obj (((forget.{u', v'} α β).app X).toFunctor.obj k) ≅
      (β.app X).toFunctor.obj (((forget.{u', v'} α β).app X).toFunctor.obj k) :=
  isoZero k ≪≫ (isoOne k).symm

/-- The isomorphism `α x ≅ β x` of an object `(x, h, ψ)` of the iso-inserter is
`ψ 0 ≫ (ψ 1)⁻¹`. -/
lemma structureIso_hom (k : (isoInserter.{u', v'} α β).obj X) :
    (structureIso k).hom = k.iso.hom ⟨0⟩ ≫ k.iso.inv ⟨1⟩ := (rfl)

/-- The components of the universal `2`-cell are the structure isomorphisms. -/
@[simp]
lemma iso_hom_as_app_toNatTrans_app (k : (isoInserter.{u', v'} α β).obj X) :
    ((isoInserter.iso.{u', v'} α β).hom.as.app X).toNatTrans.app k = (structureIso k).hom := by
  -- The components of `pi.liftCompπ` are identities; `change` evaluates the composite down to the
  -- components of the two `fstCompπIsoSnd`.
  change 𝟙 _ ≫ ((twoFiberProduct.fstCompπIsoSnd _ ⟨0⟩).hom.as.app X).toNatTrans.app k ≫
    ((twoFiberProduct.fstCompπIsoSnd _ ⟨1⟩).inv.as.app X).toNatTrans.app k ≫ 𝟙 _ = _
  rw [twoFiberProduct.fstCompπIsoSnd_hom_as_app_toNatTrans_app,
    twoFiberProduct.fstCompπIsoSnd_inv_as_app_toNatTrans_app, Category.id_comp]
  -- The last identity lives over an object of `H` that is only definitionally the target of
  -- `k.iso.inv ⟨1⟩`.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- The components of the inverse of the universal `2`-cell are the inverses of the structure
isomorphisms. -/
@[simp]
lemma iso_inv_as_app_toNatTrans_app (k : (isoInserter.{u', v'} α β).obj X) :
    ((isoInserter.iso.{u', v'} α β).inv.as.app X).toNatTrans.app k = (structureIso k).inv := by
  -- As for `iso_hom_as_app_toNatTrans_app`, with the composite in the inverse order.
  change ((𝟙 _ ≫ ((twoFiberProduct.fstCompπIsoSnd _ ⟨1⟩).hom.as.app X).toNatTrans.app k) ≫
    ((twoFiberProduct.fstCompπIsoSnd _ ⟨0⟩).inv.as.app X).toNatTrans.app k) ≫ 𝟙 _ = _
  rw [twoFiberProduct.fstCompπIsoSnd_hom_as_app_toNatTrans_app,
    twoFiberProduct.fstCompπIsoSnd_inv_as_app_toNatTrans_app]
  exact (Category.comp_id _).trans (congrArg (· ≫ _) (Category.id_comp _))

-- The body is exposed because the statement of `structureIso_mk` compares isomorphisms whose source
-- and target involve the object underlying `mk x φ`.
/-- The object of the iso-inserter given by an object `x` of `F` and an isomorphism
`α x ≅ β x`. -/
@[expose]
def mk (x : F.obj X) (φ : (α.app X).toFunctor.obj x ≅ (β.app X).toFunctor.obj x) :
    (isoInserter.{u', v'} α β).obj X :=
  ⟨x, (β.app X).toFunctor.obj x, Pi.isoMk fun
    | ⟨0⟩ => φ
    | ⟨1⟩ => Iso.refl _⟩

/-- The object underlying `mk x φ` is `x`. -/
@[simp]
lemma forget_app_obj_mk (x : F.obj X)
    (φ : (α.app X).toFunctor.obj x ≅ (β.app X).toFunctor.obj x) :
    ((forget.{u', v'} α β).app X).toFunctor.obj (mk x φ) = x := (rfl)

/-- The structure isomorphism of `mk x φ` is `φ`. -/
@[simp]
lemma structureIso_mk (x : F.obj X)
    (φ : (α.app X).toFunctor.obj x ≅ (β.app X).toFunctor.obj x) :
    structureIso (mk x φ) = φ :=
  -- The two isomorphisms of `mk x φ` are `φ` and `Iso.refl _`, so `structureIso (mk x φ)` is
  -- `φ ≪≫ (Iso.refl _).symm` by definition.
  Iso.ext (Category.comp_id φ.hom)

/-- A morphism `f` of the iso-inserter is compatible with the isomorphisms `α x ≅ h`. -/
private lemma map_forget_comp_isoZero_hom {k l : (isoInserter.{u', v'} α β).obj X} (f : k ⟶ l) :
    (α.app X).toFunctor.map (((forget.{u', v'} α β).app X).toFunctor.map f) ≫ (isoZero l).hom =
      (isoZero k).hom ≫ ((aux.{u', v'} (α := α) (β := β)).app X).toFunctor.map f :=
  -- The `0`-th component of the compatibility of `f` with the isomorphisms `ψ`: `forget` and `aux`
  -- send `f` to `f.fst` and `f.snd`, and the image of `f.snd` under the diagonal has `f.snd` as
  -- components, by definition.
  congrFun f.w ⟨0⟩

/-- A morphism `f` of the iso-inserter is compatible with the isomorphisms `β x ≅ h`. -/
private lemma map_forget_comp_isoOne_hom {k l : (isoInserter.{u', v'} α β).obj X} (f : k ⟶ l) :
    (β.app X).toFunctor.map (((forget.{u', v'} α β).app X).toFunctor.map f) ≫ (isoOne l).hom =
      (isoOne k).hom ≫ ((aux.{u', v'} (α := α) (β := β)).app X).toFunctor.map f :=
  -- As for `map_forget_comp_isoZero_hom`, with the `1`-st component.
  congrFun f.w ⟨1⟩

variable (α β X) in
/-- A morphism of the iso-inserter is determined by the underlying morphism of `F`. -/
instance faithful_forget_app : ((forget.{u', v'} α β).app X).toFunctor.Faithful :=
  -- The image of a morphism under the diagonal has this morphism as components, by definition.
  have : ((pi.lift.{v'} fun _ : ULift.{v'} (Fin 2) ↦ 𝟙 H).app X).toFunctor.Faithful :=
    ⟨fun h ↦ congrFun h ⟨0⟩⟩
  twoFiberProduct.faithful_fst_app _ _ X

/-- A morphism between the underlying objects comes from a morphism of the iso-inserter if and only
if it is compatible with the structure isomorphisms. -/
lemma exists_map_forget_eq_iff {k l : (isoInserter.{u', v'} α β).obj X}
    (a : ((forget.{u', v'} α β).app X).toFunctor.obj k ⟶
      ((forget.{u', v'} α β).app X).toFunctor.obj l) :
    (∃ f : k ⟶ l, ((forget.{u', v'} α β).app X).toFunctor.map f = a) ↔
      (α.app X).toFunctor.map a ≫ (structureIso l).hom =
        (structureIso k).hom ≫ (β.app X).toFunctor.map a := by
  rw [structureIso, structureIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    ← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc]
  constructor
  · rintro ⟨f, rfl⟩
    rw [map_forget_comp_isoZero_hom, map_forget_comp_isoOne_hom, Iso.inv_hom_id_assoc]
  · intro h
    -- The components of the compatibility condition are these equations by definition, as for
    -- `map_forget_comp_isoZero_hom`.
    exact ⟨⟨a, (isoOne k).inv ≫ (β.app X).toFunctor.map a ≫ (isoOne l).hom, funext fun
      | ⟨0⟩ => h
      | ⟨1⟩ => (Iso.hom_inv_id_assoc (isoOne k) _).symm⟩, rfl⟩

/-- The structure isomorphisms are natural in the object of the iso-inserter. -/
@[reassoc]
lemma structureIso_hom_naturality {k l : (isoInserter.{u', v'} α β).obj X} (f : k ⟶ l) :
    (α.app X).toFunctor.map (((forget.{u', v'} α β).app X).toFunctor.map f) ≫
        (structureIso l).hom =
      (structureIso k).hom ≫
        (β.app X).toFunctor.map (((forget.{u', v'} α β).app X).toFunctor.map f) :=
  (exists_map_forget_eq_iff _).mp ⟨f, rfl⟩

/-- The structure isomorphism of the pullback of `k` along `f` is the pullback of that of `k`, up to
the naturality isomorphisms of `α` and `β`. -/
@[simp]
lemma structureIso_map_obj_hom {Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (k : (isoInserter.{u', v'} α β).obj X) :
    (structureIso (((isoInserter.{u', v'} α β).map f).toFunctor.obj k)).hom =
      (α.naturality f).hom.toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k) ≫
        (H.map f).toFunctor.map (structureIso k).hom ≫
          (β.naturality f).inv.toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k) := by
  have h := congrArg (fun m ↦ m.toNatTrans.app k) ((iso.{u', v'} α β).hom.as.naturality f)
  simp only [Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
  -- The naturality isomorphisms of `forget` are identities (`forget_naturality_hom_app`).
  have h' : ((iso.{u', v'} α β).hom.as.app Y).toNatTrans.app
        (((isoInserter.{u', v'} α β).map f).toFunctor.obj k) ≫ (β.app Y).toFunctor.map (𝟙 _) ≫
          (β.naturality f).hom.toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k) =
      ((α.app Y).toFunctor.map (𝟙 _) ≫
        (α.naturality f).hom.toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k)) ≫
          (H.map f).toFunctor.map (((iso.{u', v'} α β).hom.as.app X).toNatTrans.app k) := h
  rw [iso_hom_as_app_toNatTrans_app, iso_hom_as_app_toNatTrans_app,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h'
  -- The object over which the remaining identity lives is the source of the naturality isomorphism
  -- of `β` only by definition.
  exact ((Iso.eq_comp_inv ((Cat.Hom.toNatIso (β.naturality f)).app _)).mpr
    ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans h')).trans (Category.assoc _ _ _)

/-- The inverse of the structure isomorphism of the pullback of `k` along `f`, as in
`structureIso_map_obj_hom`. -/
@[simp]
lemma structureIso_map_obj_inv {Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (k : (isoInserter.{u', v'} α β).obj X) :
    (structureIso (((isoInserter.{u', v'} α β).map f).toFunctor.obj k)).inv =
      (β.naturality f).hom.toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k) ≫
        (H.map f).toFunctor.map (structureIso k).inv ≫
          (α.naturality f).inv.toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k) := by
  -- The right side of `structureIso_map_obj_hom` is the morphism of the following isomorphism.
  let e := (Cat.Hom.toNatIso (α.naturality f)).app
      (((forget.{u', v'} α β).app X).toFunctor.obj k) ≪≫
    (H.map f).toFunctor.mapIso (structureIso k) ≪≫
      ((Cat.Hom.toNatIso (β.naturality f)).app _).symm
  exact (congrArg Iso.inv (Iso.ext (β := e) (structureIso_map_obj_hom f k))).trans
    (Category.assoc _ _ _)

section objEquiv

variable (α β X)

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- The functor sending an object of the iso-inserter over `X` to the underlying object `x` of `F`
with its structure isomorphism `α x ≅ β x`. It is an equivalence, see `objEquiv`. -/
@[expose, simps! obj_obj_obj obj_obj_hom map_hom_hom]
noncomputable def toIsoInserter : (isoInserter.{u', v'} α β).obj X ⥤
    Inserter.IsoInserter (α.app X).toFunctor (β.app X).toFunctor :=
  Inserter.IsoInserter.lift ((forget.{u', v'} α β).app X).toFunctor
    (NatIso.ofComponents structureIso fun f ↦ structureIso_hom_naturality f)

instance : (toIsoInserter.{u', v'} α β X).Faithful where
  map_injective {k l f g} h := ((forget α β).app X).toFunctor.map_injective <| by
    rw [← toIsoInserter_map_hom_hom, ← toIsoInserter_map_hom_hom, h]

instance : (toIsoInserter.{u', v'} α β X).Full where
  map_surjective {k l} g := by
    have h := g.hom.comm
    rw [toIsoInserter_obj_obj_hom, toIsoInserter_obj_obj_hom] at h
    obtain ⟨f, hf⟩ := (exists_map_forget_eq_iff g.hom.hom).mpr h
    exact ⟨f, Inserter.IsoInserter.hom_ext ((toIsoInserter_map_hom_hom α β X f).trans hf)⟩

variable {α β X} in
/-- The preimage of a morphism `g` under the fully faithful functor `toIsoInserter` has the same
underlying morphism of `F` as `g`. -/
@[simp]
lemma forget_app_map_toIsoInserter_preimage {k l : (isoInserter.{u', v'} α β).obj X}
    (g : (toIsoInserter α β X).obj k ⟶ (toIsoInserter α β X).obj l) :
    ((forget.{u', v'} α β).app X).toFunctor.map ((toIsoInserter α β X).preimage g) = g.hom.hom :=
  (toIsoInserter_map_hom_hom α β X _).symm.trans
    (congrArg (fun q ↦ q.hom.hom) ((toIsoInserter α β X).map_preimage g))

section

variable {α β X}

/-- An isomorphism between the underlying objects of `k` and `l` that is compatible with the
structure isomorphisms gives an isomorphism between `k` and `l`. -/
noncomputable def objIsoMk {k l : (isoInserter.{u', v'} α β).obj X}
    (e : ((forget.{u', v'} α β).app X).toFunctor.obj k ≅
      ((forget.{u', v'} α β).app X).toFunctor.obj l)
    (h : (α.app X).toFunctor.map e.hom ≫ (structureIso l).hom =
      (structureIso k).hom ≫ (β.app X).toFunctor.map e.hom) : k ≅ l :=
  (toIsoInserter α β X).preimageIso (Inserter.IsoInserter.isoMk e (by
    rw [toIsoInserter_obj_obj_hom, toIsoInserter_obj_obj_hom]
    exact h))

/-- The morphism of `F` underlying `objIsoMk e h` is `e`. -/
@[simp]
lemma forget_app_map_objIsoMk_hom {k l : (isoInserter.{u', v'} α β).obj X}
    (e : ((forget.{u', v'} α β).app X).toFunctor.obj k ≅
      ((forget.{u', v'} α β).app X).toFunctor.obj l)
    (h : (α.app X).toFunctor.map e.hom ≫ (structureIso l).hom =
      (structureIso k).hom ≫ (β.app X).toFunctor.map e.hom) :
    ((forget.{u', v'} α β).app X).toFunctor.map (objIsoMk e h).hom = e.hom :=
  forget_app_map_toIsoInserter_preimage _

/-- The morphism of `F` underlying the inverse of `objIsoMk e h` is the inverse of `e`. -/
@[simp]
lemma forget_app_map_objIsoMk_inv {k l : (isoInserter.{u', v'} α β).obj X}
    (e : ((forget.{u', v'} α β).app X).toFunctor.obj k ≅
      ((forget.{u', v'} α β).app X).toFunctor.obj l)
    (h : (α.app X).toFunctor.map e.hom ≫ (structureIso l).hom =
      (structureIso k).hom ≫ (β.app X).toFunctor.map e.hom) :
    ((forget.{u', v'} α β).app X).toFunctor.map (objIsoMk e h).inv = e.inv :=
  forget_app_map_toIsoInserter_preimage _

end

variable {α β X} in
/-- The iso-inserter of categories contains the image of `mk x φ` as the pair `(x, φ)`. -/
@[simp]
lemma toIsoInserter_obj_mk (x : F.obj X)
    (φ : (α.app X).toFunctor.obj x ≅ (β.app X).toFunctor.obj x) :
    (toIsoInserter.{u', v'} α β X).obj (mk x φ) = Inserter.IsoInserter.mk x φ :=
  -- The two objects of the inserter have the same underlying object `x`.
  ObjectProperty.FullSubcategory.ext <|
    congrArg (fun u : (α.app X).toFunctor.obj x ≅ (β.app X).toFunctor.obj x ↦
      ({ obj := x, hom := u.hom } : Inserter (α.app X).toFunctor (β.app X).toFunctor))
      (structureIso_mk x φ)

variable {α β X} in
-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- The image of `mk x φ` under `toIsoInserter`, for the pair `(x, φ)` underlying `E`, is `E`. The
isomorphism is the identity on underlying objects. -/
@[expose, simps! hom_hom_hom inv_hom_hom]
noncomputable def toIsoInserterObjMkIso
    (E : Inserter.IsoInserter (α.app X).toFunctor (β.app X).toFunctor) :
    (toIsoInserter.{u', v'} α β X).obj (mk E.obj.obj (Inserter.IsoInserter.diagonal E).iso) ≅ E :=
  Inserter.IsoInserter.isoMk (Iso.refl E.obj.obj) (by
    rw [toIsoInserter_obj_obj_hom, structureIso_mk]
    -- The object underlying `mk E.obj.obj _` is `E.obj.obj` by definition.
    exact (Functor.comp_eq_map_comp_of_eq_id (α.app X).toFunctor E.obj.hom rfl
      ((β.app X).toFunctor.map_id _)).symm)

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- The category of objects over `X` of the iso-inserter of `α β : F ⟶ H` is equivalent to the
category of objects `x` of `F` over `X` with an isomorphism `α x ≅ β x`. Its inverse sends such a
pair to `mk x φ`. -/
@[expose, simps functor inverse_obj]
noncomputable def objEquiv : (isoInserter.{u', v'} α β).obj X ≌
    Inserter.IsoInserter (α.app X).toFunctor (β.app X).toFunctor where
  functor := toIsoInserter α β X
  inverse :=
    { obj E := mk E.obj.obj (Inserter.IsoInserter.diagonal E).iso
      map {E E'} f := (toIsoInserter α β X).preimage
        ((toIsoInserterObjMkIso E).hom ≫ f ≫ (toIsoInserterObjMkIso E').inv)
      map_id E := (toIsoInserter α β X).map_injective (by simp)
      map_comp f g := (toIsoInserter α β X).map_injective (by simp) }
  unitIso := NatIso.ofComponents
    (fun k ↦ (toIsoInserter α β X).preimageIso (toIsoInserterObjMkIso _).symm)
    fun f ↦ (toIsoInserter α β X).map_injective (by simp)
  counitIso := NatIso.ofComponents toIsoInserterObjMkIso
  functor_unitIso_comp k := by simp

instance : (toIsoInserter.{u', v'} α β X).IsEquivalence :=
  (objEquiv α β X).isEquivalence_functor

variable {α β X}

/-- The inverse of `objEquiv` keeps the underlying morphisms. -/
@[simp]
lemma forget_app_map_objEquiv_inverse_map
    {E E' : Inserter.IsoInserter (α.app X).toFunctor (β.app X).toFunctor} (f : E ⟶ E') :
    ((forget.{u', v'} α β).app X).toFunctor.map ((objEquiv α β X).inverse.map f) = f.hom.hom :=
  -- The inverse sends `f` to the preimage of its composite with two isomorphisms, which are the
  -- identity on underlying objects.
  (forget_app_map_toIsoInserter_preimage
    ((toIsoInserterObjMkIso E).hom ≫ f ≫ (toIsoInserterObjMkIso E').inv)).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- The unit of `objEquiv` is the identity on underlying objects. -/
@[simp]
lemma forget_app_map_objEquiv_unitIso_hom_app (k : (isoInserter.{u', v'} α β).obj X) :
    ((forget.{u', v'} α β).app X).toFunctor.map ((objEquiv α β X).unitIso.hom.app k) =
      𝟙 (((forget.{u', v'} α β).app X).toFunctor.obj k) :=
  -- The component is the preimage of an isomorphism that is the identity on underlying objects.
  forget_app_map_toIsoInserter_preimage (toIsoInserterObjMkIso ((toIsoInserter α β X).obj k)).inv

/-- The inverse of the unit of `objEquiv` is the identity on underlying objects. -/
@[simp]
lemma forget_app_map_objEquiv_unitIso_inv_app (k : (isoInserter.{u', v'} α β).obj X) :
    ((forget.{u', v'} α β).app X).toFunctor.map ((objEquiv α β X).unitIso.inv.app k) =
      𝟙 (((forget.{u', v'} α β).app X).toFunctor.obj k) :=
  -- The component is the preimage of an isomorphism that is the identity on underlying objects.
  forget_app_map_toIsoInserter_preimage (toIsoInserterObjMkIso ((toIsoInserter α β X).obj k)).hom

/-- The counit of `objEquiv` is the identity on underlying objects. -/
@[simp]
lemma objEquiv_counitIso_hom_app_hom_hom
    (E : Inserter.IsoInserter (α.app X).toFunctor (β.app X).toFunctor) :
    ((objEquiv.{u', v'} α β X).counitIso.hom.app E).hom.hom = 𝟙 E.obj.obj := (rfl)

/-- The inverse of the counit of `objEquiv` is the identity on underlying objects. -/
@[simp]
lemma objEquiv_counitIso_inv_app_hom_hom
    (E : Inserter.IsoInserter (α.app X).toFunctor (β.app X).toFunctor) :
    ((objEquiv.{u', v'} α β X).counitIso.inv.app E).hom.hom = 𝟙 E.obj.obj := (rfl)

end objEquiv

section lift

variable (α β) (a : K ⟶ F) (e : a ≫ α ≅ a ≫ β)

-- The body is exposed because the statement of `structureIso_lift_app_obj_hom` compares morphisms
-- whose sources and targets involve the object underlying the image of `k` under `lift α β a e`.
/-- The morphism into the iso-inserter given by `a : K ⟶ F` and an invertible `2`-cell
`a ≫ α ≅ a ≫ β`. -/
@[expose]
def lift : K ⟶ isoInserter.{u', v'} α β :=
  twoFiberProduct.lift _ _ a (a ≫ β) (pi.isoMk fun
    | ⟨0⟩ => α_ _ _ _ ≪≫
        whiskerLeftIso a (pi.liftCompπ (fun i : ULift.{v'} (Fin 2) ↦ ![α, β] i.down) ⟨0⟩) ≪≫ e ≪≫
        (ρ_ _).symm ≪≫ whiskerLeftIso (a ≫ β) (pi.liftCompπ (fun _ ↦ 𝟙 H) _).symm ≪≫
        (α_ _ _ _).symm
    | ⟨1⟩ => α_ _ _ _ ≪≫
        whiskerLeftIso a (pi.liftCompπ (fun i : ULift.{v'} (Fin 2) ↦ ![α, β] i.down) ⟨1⟩) ≪≫
        (ρ_ _).symm ≪≫ whiskerLeftIso (a ≫ β) (pi.liftCompπ (fun _ ↦ 𝟙 H) _).symm ≪≫
        (α_ _ _ _).symm)

/-- The object underlying the image of `k` under `lift α β a e` is the image of `k` under `a`. -/
@[simp]
lemma forget_app_obj_lift_app_obj (X : LocallyDiscrete Cᵒᵖ) (k : K.obj X) :
    ((forget α β).app X).toFunctor.obj (((lift α β a e).app X).toFunctor.obj k) =
      (a.app X).toFunctor.obj k := (rfl)

/-- The morphism underlying the image of `f` under `lift α β a e` is the image of `f` under `a`. -/
@[simp]
lemma forget_app_map_lift_app_map (X : LocallyDiscrete Cᵒᵖ) {k l : K.obj X} (f : k ⟶ l) :
    ((forget α β).app X).toFunctor.map (((lift α β a e).app X).toFunctor.map f) =
      (a.app X).toFunctor.map f := (rfl)

/-- The morphism underlying `lift α β a e` is `a`. -/
def liftCompForget : lift α β a e ≫ forget α β ≅ a :=
  twoFiberProduct.liftCompFst _ _ _ _ _

/-- The components of `liftCompForget` are identities. -/
@[simp]
lemma liftCompForget_hom_as_app (X : LocallyDiscrete Cᵒᵖ) :
    (liftCompForget α β a e).hom.as.app X = 𝟙 _ := (rfl)

/-- The components of the inverse of `liftCompForget` are identities. -/
@[simp]
lemma liftCompForget_inv_as_app (X : LocallyDiscrete Cᵒᵖ) :
    (liftCompForget α β a e).inv.as.app X = 𝟙 _ := (rfl)

/-- The structure isomorphism of the image of `k` under `lift α β a e` is the component of `e`. -/
@[simp]
lemma structureIso_lift_app_obj_hom (X : LocallyDiscrete Cᵒᵖ) (k : K.obj X) :
    (structureIso (((lift α β a e).app X).toFunctor.obj k)).hom =
      (e.hom.as.app X).toNatTrans.app k := by
  -- The two isomorphisms of this object are the components of the `2`-cells in the definition of
  -- `lift`, whose associators, unitors and `pi.liftCompπ` have identities as components.
  change (𝟙 _ ≫ 𝟙 _ ≫ (e.hom.as.app X).toNatTrans.app k ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
    ((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

/-- The inverse of the structure isomorphism of the image of `k` under `lift α β a e` is the
component of the inverse of `e`. -/
@[simp]
lemma structureIso_lift_app_obj_inv (X : LocallyDiscrete Cᵒᵖ) (k : K.obj X) :
    (structureIso (((lift α β a e).app X).toFunctor.obj k)).inv =
      (e.inv.as.app X).toNatTrans.app k :=
  -- The object underlying the image of `k` is `(a.app X).toFunctor.obj k` by definition.
  congrArg Iso.inv (Iso.ext (β := twoFiberProduct.liftIso α β a a e X k)
    (structureIso_lift_app_obj_hom α β a e X k))

/-- The universal `2`-cell of the iso-inserter pulls back along `lift α β a e` to `e`. -/
lemma whiskerLeft_lift_iso_hom :
    lift α β a e ◁ (isoInserter.iso α β).hom =
      (α_ _ _ _).inv ≫ (liftCompForget α β a e).hom ▷ α ≫ e.hom ≫
        (liftCompForget α β a e).inv ▷ β ≫ (α_ _ _ _).hom := by
  refine (Pseudofunctor.StrongTrans.whiskerLeft_eq_iff _ _ _ _ _).mpr fun X k ↦ ?_
  rw [iso_hom_as_app_toNatTrans_app, liftCompForget_hom_as_app, liftCompForget_inv_as_app]
  refine (structureIso_lift_app_obj_hom α β a e X k).trans ?_
  -- The components of the identities are identities, by definition.
  change _ = (α.app X).toFunctor.map (𝟙 _) ≫ _ ≫ (β.app X).toFunctor.map (𝟙 _)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end lift

section map

variable {F' H' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} {α' β' : F' ⟶ H'}
  (a : F ⟶ F') (b : H ⟶ H') (κα : α ≫ b ≅ a ≫ α') (κβ : β ≫ b ≅ a ≫ β')

-- The body is exposed for the same reason as that of `lift`.
/-- The morphism between iso-inserters given by morphisms `a : F ⟶ F'` and `b : H ⟶ H'` that
commute with `α, α'` and with `β, β'` up to invertible `2`-cells. It sends an object `x` of `F` with
an isomorphism `α x ≅ β x` to `a x`, with the isomorphism `α' (a x) ≅ b (α x) ≅ b (β x) ≅ β' (a x)`.
-/
@[expose]
def map : isoInserter.{u', v'} α β ⟶ isoInserter.{u', v'} α' β' :=
  lift α' β' (forget.{u', v'} α β ≫ a) (pasteIso (isoInserter.iso.{u', v'} α β) κα κβ)

/-- The object underlying the image of `k` under `map a b κα κβ` is the image under `a` of the
object underlying `k`. -/
@[simp]
lemma forget_app_obj_map_app_obj (k : (isoInserter.{u', v'} α β).obj X) :
    ((forget.{u', v'} α' β').app X).toFunctor.obj (((map a b κα κβ).app X).toFunctor.obj k) =
      (a.app X).toFunctor.obj (((forget.{u', v'} α β).app X).toFunctor.obj k) := (rfl)

/-- The morphism underlying the image of `f` under `map a b κα κβ` is the image under `a` of the
morphism underlying `f`. -/
@[simp]
lemma forget_app_map_map_app_map {k l : (isoInserter.{u', v'} α β).obj X} (f : k ⟶ l) :
    ((forget.{u', v'} α' β').app X).toFunctor.map (((map a b κα κβ).app X).toFunctor.map f) =
      (a.app X).toFunctor.map (((forget.{u', v'} α β).app X).toFunctor.map f) := (rfl)

/-- The structure isomorphism of the image of `k` under `map a b κα κβ` is the image under `b` of
that of `k`, conjugated by the components of `κα` and `κβ`. -/
@[simp]
lemma structureIso_map_app_obj_hom (k : (isoInserter.{u', v'} α β).obj X) :
    (structureIso (((map a b κα κβ).app X).toFunctor.obj k)).hom =
      (κα.inv.as.app X).toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k) ≫
        (b.app X).toFunctor.map (structureIso k).hom ≫
          (κβ.hom.as.app X).toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k) := by
  rw [← iso_hom_as_app_toNatTrans_app k]
  -- `map` is by definition `lift` of the pasted `2`-cell, and the components of a composite are the
  -- composites of the components.
  exact (structureIso_lift_app_obj_hom α' β' (forget.{u', v'} α β ≫ a)
    (pasteIso (isoInserter.iso.{u', v'} α β) κα κβ) X k).trans
      (Pseudofunctor.StrongTrans.pasteIso_hom_as_app_toNatTrans_app _ _ _ X k)

/-- The inverse of the structure isomorphism of the image of `k` under `map a b κα κβ`, as in
`structureIso_map_app_obj_hom`. -/
@[simp]
lemma structureIso_map_app_obj_inv (k : (isoInserter.{u', v'} α β).obj X) :
    (structureIso (((map a b κα κβ).app X).toFunctor.obj k)).inv =
      (κβ.inv.as.app X).toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k) ≫
        (b.app X).toFunctor.map (structureIso k).inv ≫
          (κα.hom.as.app X).toNatTrans.app (((forget.{u', v'} α β).app X).toFunctor.obj k) := by
  rw [← iso_inv_as_app_toNatTrans_app k]
  -- `map` is by definition `lift` of the pasted `2`-cell, and the components of a composite are the
  -- composites of the components.
  exact (structureIso_lift_app_obj_inv α' β' (forget.{u', v'} α β ≫ a)
    (pasteIso (isoInserter.iso.{u', v'} α β) κα κβ) X k).trans
      (Pseudofunctor.StrongTrans.pasteIso_inv_as_app_toNatTrans_app _ _ _ X k)

/-- The object underlying `map a b κα κβ` is the underlying object followed by `a`. -/
def mapCompForget :
    map a b κα κβ ≫ forget.{u', v'} α' β' ≅ forget.{u', v'} α β ≫ a :=
  liftCompForget _ _ _ _

/-- The components of `mapCompForget` are identities. -/
@[simp]
lemma mapCompForget_hom_as_app (X : LocallyDiscrete Cᵒᵖ) :
    (mapCompForget a b κα κβ).hom.as.app X = 𝟙 _ :=
  liftCompForget_hom_as_app _ _ _ _ X

/-- The components of the inverse of `mapCompForget` are identities. -/
@[simp]
lemma mapCompForget_inv_as_app (X : LocallyDiscrete Cᵒᵖ) :
    (mapCompForget a b κα κβ).inv.as.app X = 𝟙 _ :=
  liftCompForget_inv_as_app _ _ _ _ X

end map

section homMk

variable {φ ψ : K ⟶ isoInserter.{u', v'} α β}

/-- Two modifications between strong transformations into the iso-inserter agree when their
composites with `forget` do. -/
lemma hom_ext {m n : φ ⟶ ψ} (h : m ▷ forget α β = n ▷ forget α β) : m = n := by
  ext X k
  have h' := congrArg (fun m ↦ (m.as.app X).toNatTrans.app k) h
  simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app] at h'
  -- The component of `m ▷ forget` at `k` is the image of that of `m` under `forget`, by definition.
  exact ((forget α β).app X).toFunctor.map_injective h'

/-- The `2`-cell `forget ≫ β ≅ aux`, whose components are the isomorphisms `β x ≅ h`. -/
private def forgetCompIsoAux : forget.{u', v'} α β ≫ β ≅ aux :=
  let z : F ⟶ pi.{v'} fun _ : ULift.{v'} (Fin 2) ↦ H := pi.lift fun i ↦ ![α, β] i.down
  whiskerLeftIso (forget α β) (pi.liftCompπ (fun i : ULift.{v'} (Fin 2) ↦ ![α, β] i.down)
    (ULift.up 1)).symm ≪≫ twoFiberProduct.fstCompπIsoSnd z (ULift.up 1)

private lemma forgetCompIsoAux_hom_app (k : (isoInserter.{u', v'} α β).obj X) :
    ((forgetCompIsoAux (α := α) (β := β)).hom.as.app X).toNatTrans.app k = (isoOne k).hom := by
  -- The components of `pi.liftCompπ` are identities.
  change 𝟙 _ ≫ ((twoFiberProduct.fstCompπIsoSnd _ ⟨1⟩).hom.as.app X).toNatTrans.app k = _
  rw [twoFiberProduct.fstCompπIsoSnd_hom_as_app_toNatTrans_app]
  exact Category.id_comp _

private lemma forgetCompIsoAux_inv_app (k : (isoInserter.{u', v'} α β).obj X) :
    ((forgetCompIsoAux (α := α) (β := β)).inv.as.app X).toNatTrans.app k = (isoOne k).inv := by
  -- As for `forgetCompIsoAux_hom_app`.
  change ((twoFiberProduct.fstCompπIsoSnd _ ⟨1⟩).inv.as.app X).toNatTrans.app k ≫ 𝟙 _ = _
  rw [twoFiberProduct.fstCompπIsoSnd_inv_as_app_toNatTrans_app]
  exact Category.comp_id _

/-- The modification on the auxiliary objects `h` induced by `m : φ ≫ forget ⟶ ψ ≫ forget`. -/
private def homMkAux (m : φ ≫ forget α β ⟶ ψ ≫ forget α β) : φ ≫ aux ⟶ ψ ≫ aux :=
  φ ◁ forgetCompIsoAux.inv ≫ (α_ _ _ _).inv ≫ m ▷ β ≫ (α_ _ _ _).hom ≫ ψ ◁ forgetCompIsoAux.hom

/-- If the component of `m` at `k` is the image under `forget` of a morphism `f` of the
iso-inserter, then the component of `homMkAux m` at `k` is the image of `f` under `aux`. -/
private lemma homMkAux_app (m : φ ≫ forget α β ⟶ ψ ≫ forget α β) (k : K.obj X)
    (f : (φ.app X).toFunctor.obj k ⟶ (ψ.app X).toFunctor.obj k)
    (hf : ((forget α β).app X).toFunctor.map f = (m.as.app X).toNatTrans.app k) :
    ((homMkAux m).as.app X).toNatTrans.app k = (aux.app X).toFunctor.map f := by
  -- The associators have identities as components, and the components of whiskerings are those of
  -- the whiskered `2`-cells, by definition.
  change (forgetCompIsoAux.inv.as.app X).toNatTrans.app ((φ.app X).toFunctor.obj k) ≫ 𝟙 _ ≫
    (β.app X).toFunctor.map ((m.as.app X).toNatTrans.app k) ≫ 𝟙 _ ≫
      (forgetCompIsoAux.hom.as.app X).toNatTrans.app ((ψ.app X).toFunctor.obj k) = _
  rw [forgetCompIsoAux_hom_app, forgetCompIsoAux_inv_app, ← hf]
  -- The two identities live over objects that agree with those of `isoOne` by definition.
  exact (congrArg (_ ≫ ·)
    ((Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _)))).trans
      ((Iso.inv_comp_eq _).mpr (map_forget_comp_isoOne_hom f))

/-- The compatibility of a modification `m : φ ≫ forget ⟶ ψ ≫ forget` with `iso`, on components. -/
private lemma homMk_w (m : φ ≫ forget α β ⟶ ψ ≫ forget α β)
    (w : m ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv ≫ m ▷ β)
    (X : LocallyDiscrete Cᵒᵖ) (k : K.obj X) :
    (α.app X).toFunctor.map ((m.as.app X).toNatTrans.app k) ≫
        (structureIso ((ψ.app X).toFunctor.obj k)).hom =
      (structureIso ((φ.app X).toFunctor.obj k)).hom ≫
        (β.app X).toFunctor.map ((m.as.app X).toNatTrans.app k) := by
  have h := (Pseudofunctor.StrongTrans.whiskerRight_comp_whiskerLeft_eq_iff _ _ _).mp w X k
  rwa [iso_hom_as_app_toNatTrans_app, iso_hom_as_app_toNatTrans_app] at h

/-- If `m` is compatible with `iso`, then `m` and `homMkAux m` are compatible with the `2`-cell of
the 2-fibre product. -/
private lemma homMkAux_w (m : φ ≫ forget α β ⟶ ψ ≫ forget α β)
    (w : m ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv ≫ m ▷ β) :
    m ▷ _ ≫ (α_ _ _ _).hom ≫ ψ ◁ (twoFiberProduct.iso _ _).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (twoFiberProduct.iso _ _).hom ≫ (α_ _ _ _).inv ≫ homMkAux m ▷ _ := by
  refine (Pseudofunctor.StrongTrans.whiskerRight_comp_whiskerLeft_eq_iff _ _ _).mpr fun X k ↦ ?_
  obtain ⟨f, hf⟩ := (exists_map_forget_eq_iff _).mpr (homMk_w m w X k)
  rw [homMkAux_app m k f hf, ← hf, twoFiberProduct.iso_hom_as_app_toNatTrans_app,
    twoFiberProduct.iso_hom_as_app_toNatTrans_app]
  -- `forget` and `aux` send `f` to its two components, by definition.
  exact f.w

/-- A modification `φ ⟶ ψ` between strong transformations into the iso-inserter, from a modification
`m : φ ≫ forget ⟶ ψ ≫ forget` compatible with `iso`. -/
def homMk (m : φ ≫ forget α β ⟶ ψ ≫ forget α β)
    (w : m ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv ≫ m ▷ β) : φ ⟶ ψ :=
  twoFiberProduct.homMk _ _ m (homMkAux m) (homMkAux_w m w)

/-- The composite of `homMk m w` with `forget` is `m`. -/
@[simp]
lemma homMk_whiskerRight_forget (m : φ ≫ forget α β ⟶ ψ ≫ forget α β)
    (w : m ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv ≫ m ▷ β) :
    homMk m w ▷ forget α β = m :=
  twoFiberProduct.homMk_whiskerRight_fst _ _ _ _ _

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- An isomorphism `φ ≅ ψ` between strong transformations into the iso-inserter, from an isomorphism
`e : φ ≫ forget ≅ ψ ≫ forget` compatible with `iso`. -/
@[expose, simps]
def isoMk (e : φ ≫ forget α β ≅ ψ ≫ forget α β)
    (w : e.hom ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv ≫ e.hom ▷ β) : φ ≅ ψ where
  hom := homMk e.hom w
  inv := homMk e.inv (whiskerRight_inv_comp_eq_of_whiskerRight_hom_comp_eq _ _ _ w)
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

end homMk

end isoInserter

end TauCeti.Stack
