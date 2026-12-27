/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal.Pi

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

* `TauCeti.Stack.isoInserter`: the iso-inserter of two strong transformations.
* `TauCeti.Stack.isoInserter.forget`, `TauCeti.Stack.isoInserter.iso`: the projection to `F` and the
  universal invertible `2`-cell `forget ≫ α ≅ forget ≫ β`.
* `TauCeti.Stack.isoInserter.mk`: the object given by an object `x` of `F` and an isomorphism
  `α x ≅ β x`.
* `TauCeti.Stack.isoInserter.exists_map_forget_eq_iff`: a morphism of `F` comes from a (unique)
  morphism of the iso-inserter if and only if it is compatible with the isomorphisms.
* `TauCeti.Stack.isoInserter.lift`: the morphism into the iso-inserter given by `a : K ⟶ F` and
  `e : a ≫ α ≅ a ≫ β`.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} (α β : F ⟶ H)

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
  let z : F ⟶ pi.{v'} fun _ : ULift.{v'} (Fin 2) ↦ H := pi.lift.{v'} fun i ↦ ![α, β] i.down
  let e₀ : z ≫ pi.π _ ⟨0⟩ ≅ α := pi.liftCompπ (fun i : ULift.{v'} (Fin 2) ↦ ![α, β] i.down) ⟨0⟩
  let e₁ : z ≫ pi.π _ ⟨1⟩ ≅ β := pi.liftCompπ (fun i : ULift.{v'} (Fin 2) ↦ ![α, β] i.down) ⟨1⟩
  whiskerLeftIso (forget α β) e₀.symm ≪≫ twoFiberProduct.fstCompπIsoSnd z ⟨0⟩ ≪≫
    (twoFiberProduct.fstCompπIsoSnd z ⟨1⟩).symm ≪≫ whiskerLeftIso (forget α β) e₁

variable {α β} {X : LocallyDiscrete Cᵒᵖ}

/-- The isomorphism `α x ≅ h` of an object `(x, h)` of the iso-inserter, with its source and target
written through `α` and `h`. -/
private abbrev isoZero (k : (isoInserter.{u', v'} α β).obj X) :
    (α.app X).toFunctor.obj k.fst ≅ k.snd :=
  Pi.isoApp k.iso ⟨0⟩

/-- The isomorphism `β x ≅ h` of an object `(x, h)` of the iso-inserter, with its source and target
written through `β` and `h`. -/
private abbrev isoOne (k : (isoInserter.{u', v'} α β).obj X) :
    (β.app X).toFunctor.obj k.fst ≅ k.snd :=
  Pi.isoApp k.iso ⟨1⟩

-- This is a component of the compatibility of `f` with the isomorphisms: the image of `f.snd` under
-- the diagonal has `f.snd` as components, by definition.
private lemma fst_comp_isoZero_hom {k l : (isoInserter.{u', v'} α β).obj X} (f : k ⟶ l) :
    (α.app X).toFunctor.map f.fst ≫ (isoZero l).hom = (isoZero k).hom ≫ f.snd :=
  congrFun f.w ⟨0⟩

private lemma snd_eq {k l : (isoInserter.{u', v'} α β).obj X} (f : k ⟶ l) :
    f.snd = (isoZero k).inv ≫ (α.app X).toFunctor.map f.fst ≫ (isoZero l).hom := by
  rw [fst_comp_isoZero_hom, Iso.inv_hom_id_assoc]

/-- The isomorphism `α x ≅ β x` of an object of the iso-inserter with underlying object `x`. -/
def structureIso (k : (isoInserter.{u', v'} α β).obj X) :
    (α.app X).toFunctor.obj (((forget.{u', v'} α β).app X).toFunctor.obj k) ≅
      (β.app X).toFunctor.obj (((forget.{u', v'} α β).app X).toFunctor.obj k) :=
  isoZero k ≪≫ (isoOne k).symm

/-- The components of the universal `2`-cell are the structure isomorphisms. -/
@[simp]
lemma iso_hom_as_app_toNatTrans_app (k : (isoInserter.{u', v'} α β).obj X) :
    ((isoInserter.iso.{u', v'} α β).hom.as.app X).toNatTrans.app k = (structureIso k).hom := by
  -- `change` evaluates the associators, the unitors and the components of `pi.liftCompπ`, which are
  -- identities, down to the components of the two `fstCompπIsoSnd`.
  change 𝟙 _ ≫ ((twoFiberProduct.fstCompπIsoSnd _ ⟨0⟩).hom.as.app X).toNatTrans.app k ≫
    ((twoFiberProduct.fstCompπIsoSnd _ ⟨1⟩).inv.as.app X).toNatTrans.app k ≫ 𝟙 _ = _
  rw [twoFiberProduct.fstCompπIsoSnd_hom_as_app_toNatTrans_app,
    twoFiberProduct.fstCompπIsoSnd_inv_as_app_toNatTrans_app, Category.id_comp]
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
    structureIso (mk x φ) = φ := by
  exact Iso.ext (Category.comp_id φ.hom)

variable (α β X) in
/-- A morphism of the iso-inserter is determined by the underlying morphism of `F`. -/
instance faithful_forget_app : ((forget.{u', v'} α β).app X).toFunctor.Faithful := by
  refine ⟨fun {k l} m n h ↦ CategoricalPullback.hom_ext h ?_⟩
  have h' : m.fst = n.fst := h
  rw [snd_eq m, snd_eq n, h']

private lemma comp_hom_eq_of_comp_eq {D : Type*} [Category* D] {a b c a' b' c' : D}
    (p : a ≅ c) (q : b ≅ c) (p' : a' ≅ c') (q' : b' ≅ c') (s : a ⟶ a') (t : b ⟶ b')
    (h : s ≫ p'.hom ≫ q'.inv = (p.hom ≫ q.inv) ≫ t) :
    t ≫ q'.hom = q.hom ≫ p.inv ≫ s ≫ p'.hom := by
  have h' := h =≫ q'.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  simp [h']

/-- A morphism between the underlying objects comes from a morphism of the iso-inserter if and only
if it is compatible with the structure isomorphisms. -/
lemma exists_map_forget_eq_iff {k l : (isoInserter.{u', v'} α β).obj X}
    (a : ((forget.{u', v'} α β).app X).toFunctor.obj k ⟶
      ((forget.{u', v'} α β).app X).toFunctor.obj l) :
    (∃ f : k ⟶ l, ((forget.{u', v'} α β).app X).toFunctor.map f = a) ↔
      (α.app X).toFunctor.map a ≫ (structureIso l).hom =
        (structureIso k).hom ≫ (β.app X).toFunctor.map a := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ((congrArg (_ ≫ ·) (iso_hom_as_app_toNatTrans_app l)).symm.trans
      (((isoInserter.iso α β).hom.as.app X).toNatTrans.naturality f)).trans
        (congrArg (· ≫ _) (iso_hom_as_app_toNatTrans_app k))
  · intro h
    -- The components of the compatibility condition are these equations by definition, as for
    -- `fst_comp_isoZero_hom`.
    exact ⟨⟨a, (isoZero k).inv ≫ (α.app X).toFunctor.map a ≫ (isoZero l).hom, funext fun
      | ⟨0⟩ => (Iso.hom_inv_id_assoc (isoZero k) _).symm
      | ⟨1⟩ => comp_hom_eq_of_comp_eq _ _ _ _ _ _ h⟩, rfl⟩

section lift

variable (α β) (a : K ⟶ F) (e : a ≫ α ≅ a ≫ β)

/-- The morphism into the iso-inserter given by `a : K ⟶ F` and an invertible `2`-cell
`a ≫ α ≅ a ≫ β`. -/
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
  change ((isoInserter.iso α β).hom.as.app X).toNatTrans.app _ = _
  rw [iso_hom_as_app_toNatTrans_app]
  change (𝟙 _ ≫ 𝟙 _ ≫ (e.hom.as.app X).toNatTrans.app k ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
    ((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
  -- The remaining identities live over objects that agree with the target of `e` by definition.
  exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm

end lift

end isoInserter

end TauCeti.Stack
