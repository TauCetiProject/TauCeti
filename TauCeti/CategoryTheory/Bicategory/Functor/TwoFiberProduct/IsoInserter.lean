/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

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
* `TauCeti.Stack.isoInserter.exists_map_forget_eq_iff`: a morphism of `F` comes from a (unique)
  morphism of the iso-inserter if and only if it is compatible with the isomorphisms.
* `TauCeti.Stack.isoInserter.lift`: the morphism into the iso-inserter given by `a : K ⟶ F` and
  `e : a ≫ α ≅ a ≫ β`.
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

/-- The projection of the iso-inserter to `F`, which forgets the isomorphism. -/
abbrev forget : isoInserter.{u', v'} α β ⟶ F :=
  twoFiberProduct.fst.{u', v'} _ _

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

-- Not a `simp` lemma: `simp` first rewrites `forget`, which abbreviates `twoFiberProduct.fst`.
/-- The object underlying `mk x φ` is `x`. -/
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
instance faithful_forget_app : ((forget.{u', v'} α β).app X).toFunctor.Faithful where
  map_injective {k l f g} h := by
    -- `h`, and the second component of `f = g`, are stated through the projections, which send a
    -- morphism to its two components by definition.
    refine CategoricalPullback.hom_ext h ((cancel_epi (isoZero k).hom).mp ?_)
    exact (map_forget_comp_isoZero_hom f).symm.trans
      ((congrArg (fun m ↦ (α.app X).toFunctor.map m ≫ (isoZero l).hom) h).trans
        (map_forget_comp_isoZero_hom g))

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

/-- The universal `2`-cell of the iso-inserter pulls back along `lift α β a e` to `e`. -/
lemma whiskerLeft_lift_iso_hom :
    lift α β a e ◁ (isoInserter.iso α β).hom =
      (α_ _ _ _).inv ≫ (liftCompForget α β a e).hom ▷ α ≫ e.hom ≫
        (liftCompForget α β a e).inv ▷ β ≫ (α_ _ _ _).hom := by
  ext X k
  -- The components of `liftCompForget`, of the associators and of the unitors are identities
  -- between `1`-morphisms that agree only by definition, so `change` states the goal with the
  -- components evaluated, as for `twoFiberProduct.whiskerLeft_lift_iso_hom`.
  change _ = 𝟙 _ ≫ (α.app X).toFunctor.map (𝟙 _) ≫
    (e.hom.as.app X).toNatTrans.app k ≫ (β.app X).toFunctor.map (𝟙 _) ≫ 𝟙 _
  rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  -- The component of a whiskered natural transformation at `k` is its component at the image of
  -- `k`, by definition.
  change ((isoInserter.iso α β).hom.as.app X).toNatTrans.app _ = _
  rw [iso_hom_as_app_toNatTrans_app]
  simp only [Category.id_comp, CategoryTheory.Functor.map_id]
  -- The remaining identities live over objects that agree with the target of `e` by definition.
  exact (structureIso_lift_app_obj_hom α β a e X k).trans
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm

end lift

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
  have h := congrArg (fun m ↦ (m.as.app X).toNatTrans.app k) w
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app] at h
  have h' : (α.app X).toFunctor.map ((m.as.app X).toNatTrans.app k) ≫ 𝟙 _ ≫
      ((isoInserter.iso α β).hom.as.app X).toNatTrans.app ((ψ.app X).toFunctor.obj k) ≫ 𝟙 _ =
        𝟙 _ ≫ ((isoInserter.iso α β).hom.as.app X).toNatTrans.app ((φ.app X).toFunctor.obj k) ≫
          𝟙 _ ≫ (β.app X).toFunctor.map ((m.as.app X).toNatTrans.app k) := h
  rw [iso_hom_as_app_toNatTrans_app, iso_hom_as_app_toNatTrans_app] at h'
  simp only [Category.id_comp] at h'
  -- The remaining identities live over objects that agree with those of `structureIso` by
  -- definition.
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm.trans
    (h'.trans (congrArg (_ ≫ ·) (Category.id_comp _)))

/-- If `m` is compatible with `iso`, then `m` and `homMkAux m` are compatible with the `2`-cell of
the 2-fibre product. -/
private lemma homMkAux_w (m : φ ≫ forget α β ⟶ ψ ≫ forget α β)
    (w : m ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv ≫ m ▷ β) :
    m ▷ _ ≫ (α_ _ _ _).hom ≫ ψ ◁ (twoFiberProduct.iso _ _).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (twoFiberProduct.iso _ _).hom ≫ (α_ _ _ _).inv ≫ homMkAux m ▷ _ := by
  ext X k
  obtain ⟨f, hf⟩ := (exists_map_forget_eq_iff _).mpr (homMk_w m w X k)
  have h := homMkAux_app m k f hf
  -- The associators have identities as components, and the `i`-th components of the whiskerings
  -- of `iso` are `isoZero` and `isoOne`, by definition. The identities that `simp` leaves live over
  -- objects that agree with those of `isoZero` and `isoOne` by definition.
  funext ⟨i⟩
  match i with
  | 0 =>
    change (α.app X).toFunctor.map ((m.as.app X).toNatTrans.app k) ≫ 𝟙 _ ≫
      (isoZero ((ψ.app X).toFunctor.obj k)).hom ≫ 𝟙 _ =
        𝟙 _ ≫ (isoZero ((φ.app X).toFunctor.obj k)).hom ≫ 𝟙 _ ≫
          ((homMkAux m).as.app X).toNatTrans.app k
    rw [h, ← hf]
    simp only [Category.id_comp]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((map_forget_comp_isoZero_hom f).trans (congrArg (_ ≫ ·) (Category.id_comp _)).symm)
  | 1 =>
    change (β.app X).toFunctor.map ((m.as.app X).toNatTrans.app k) ≫ 𝟙 _ ≫
      (isoOne ((ψ.app X).toFunctor.obj k)).hom ≫ 𝟙 _ =
        𝟙 _ ≫ (isoOne ((φ.app X).toFunctor.obj k)).hom ≫ 𝟙 _ ≫
          ((homMkAux m).as.app X).toNatTrans.app k
    rw [h, ← hf]
    simp only [Category.id_comp]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((map_forget_comp_isoOne_hom f).trans (congrArg (_ ≫ ·) (Category.id_comp _)).symm)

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

/-- An isomorphism `φ ≅ ψ` between strong transformations into the iso-inserter, from an isomorphism
`e : φ ≫ forget ≅ ψ ≫ forget` compatible with `iso`. -/
@[expose, simps]
def isoMk (e : φ ≫ forget α β ≅ ψ ≫ forget α β)
    (w : e.hom ▷ α ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoInserter.iso α β).hom ≫ (α_ _ _ _).inv ≫ e.hom ▷ β) : φ ≅ ψ where
  hom := homMk e.hom w
  inv := homMk e.inv (by
    rw [← cancel_epi (e.hom ▷ α), ← cancel_mono (e.hom ▷ β)]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight,
      Category.comp_id]
    exact w.symm)
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

end homMk

end isoInserter

end TauCeti.Stack
