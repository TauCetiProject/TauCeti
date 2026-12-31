/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.IsoInserter
import TauCeti.CategoryTheory.Aut.Conjugation

/-!
# Chains of objects with isomorphisms between their images

Let `r j : M ⟶ R j`, for `j : Fin k`, be strong transformations between pseudofunctors
`LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`. The pseudofunctor `TauCeti.Stack.isoChain r` classifies chains
`x₀, …, x_k` of objects of `M` with isomorphisms `r j (x_j) ≅ r j (x_{j + 1})`. For `k = 1` this is
the 2-fibre product of `r 0` with itself. If `M` is the stack of vector bundles on a scheme and
`r j` is the restriction to an open subscheme, these are chains of modifications.

It is the iso-inserter of two morphisms `M^{k + 1} ⟶ ∏ j, R j`, so it is a stack when `M` and every
`R j` are stacks, by instance search.

## Main declarations

* `TauCeti.Stack.isoChain`: the pseudofunctor of chains.
* `TauCeti.Stack.isoChain.proj`, `TauCeti.Stack.isoChain.step`: the `j`-th object `x_j` and the
  universal invertible `2`-cell `proj j ≫ r j ≅ proj (j + 1) ≫ r j`.
* `TauCeti.Stack.isoChain.mk`: the chain given by objects and isomorphisms.
* `TauCeti.Stack.isoChain.stepIso_map_obj_hom`: the isomorphisms of the pullback of a chain.
* `TauCeti.Stack.isoChain.exists_map_proj_eq_iff`: which families of morphisms come from a morphism
  of chains.
* `TauCeti.Stack.isoChain.objIsoMk`: the isomorphism of chains given by compatible isomorphisms
  between their objects.
* `TauCeti.Stack.isoChain.const`, `TauCeti.Stack.isoChain.mapConstIso`: the chain whose objects are
  all `x` and whose isomorphisms are identities, and its pullback.
* `TauCeti.Stack.isoChain.constTwisted`, `TauCeti.Stack.isoChain.mapConstTwistedIso`: the constant
  chain with an isomorphism `θ x ≅ x` for an endomorphism `θ` of `M`, and its pullback.
* `TauCeti.Stack.isoChain.lift`: the morphism into the pseudofunctor of chains given by morphisms
  `a j : K ⟶ M` and `e j : a j ≫ r j ≅ a (j + 1) ≫ r j`.
* `TauCeti.Stack.isoChain.map`: the morphism between two pseudofunctors of chains given by morphisms
  `M ⟶ M'` and `R j ⟶ R' j` that commute with the `r j` up to invertible `2`-cells.
* `TauCeti.Stack.isoChain.structureIso_lift_lift_app_obj_hom`,
  `TauCeti.Stack.isoChain.structureIso_map_map_app_obj_hom`: for chains with an isomorphism between
  their first object, twisted by an endomorphism of `M`, and their last object, this isomorphism for
  the image under `lift` and for the image under a morphism of chains.
* `TauCeti.Stack.isoChain.homMk`, `TauCeti.Stack.isoChain.isoMk`, `TauCeti.Stack.isoChain.hom_ext`:
  modifications between morphisms into the pseudofunctor of chains.
* `TauCeti.Stack.isoChain.isEquivalence_proj_app`: chains of length zero are objects of `M`.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack

universe u' v' v u

variable {C : Type u} [Category.{v} C] {k : ℕ}
  {K M : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  {R : Fin k → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} (r : ∀ j, M ⟶ R j)

/-- The pseudofunctor of **chains** `x₀, …, x_k` of objects of `M` with isomorphisms
`r j (x_j) ≅ r j (x_{j + 1})`. It abbreviates the iso-inserter of the two morphisms
`(x_j)_j ↦ (r j (x_j))_j` and `(x_j)_j ↦ (r j (x_{j + 1}))_j`, so that it is a stack, or fibred in
groupoids, whenever instance search finds this for `M` and the `R j`. -/
abbrev isoChain : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'} :=
  isoInserter.{u', v'} (F := pi.{0} fun _ : Fin (k + 1) ↦ M) (H := pi.{0} R)
    (pi.lift.{0} fun j ↦ pi.π _ j.castSucc ≫ r j) (pi.lift.{0} fun j ↦ pi.π _ j.succ ≫ r j)

namespace isoChain

-- The body is exposed because the objects of `mk x φ` and `lift r a e` are given by unfolding it.
-- It is not an abbreviation, so that `simp` lemmas can be stated for `proj`.
/-- The `j`-th object of a chain, as a morphism `isoChain r ⟶ M`. -/
@[expose]
def proj (j : Fin (k + 1)) : isoChain.{u', v'} r ⟶ M :=
  isoInserter.forget.{u', v'} _ _ ≫ pi.π.{0} (fun _ : Fin (k + 1) ↦ M) j

variable {r} in
/-- The naturality isomorphisms of `proj r j` are identities. -/
@[simp]
lemma proj_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (x : (isoChain.{u', v'} r).obj X) (j : Fin (k + 1)) :
    ((proj.{u', v'} r j).naturality f).hom.toNatTrans.app x = 𝟙 _ :=
  -- `proj r j` is a composite of two projections whose naturality isomorphisms are identities.
  (Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ f x).trans
    ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))

variable {r} in
/-- The inverses of the naturality isomorphisms of `proj r j` are identities. -/
@[simp]
lemma proj_naturality_inv_app {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (x : (isoChain.{u', v'} r).obj X) (j : Fin (k + 1)) :
    ((proj.{u', v'} r j).naturality f).inv.toNatTrans.app x = 𝟙 _ :=
  -- As for `proj_naturality_hom_app`.
  (Pseudofunctor.StrongTrans.comp_naturality_inv_app _ _ f x).trans
    ((Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _))

/-- The universal `2`-cell between the images of the `j`-th and the `j + 1`-st object. -/
def step (j : Fin k) : proj.{u', v'} r j.castSucc ≫ r j ≅ proj.{u', v'} r j.succ ≫ r j :=
  pasteIso (isoInserter.iso.{u', v'} _ _) (pi.liftCompπ.{0} _ j) (pi.liftCompπ.{0} _ j)

variable {r} {X : LocallyDiscrete Cᵒᵖ}

/-- The isomorphism `r j (x_j) ≅ r j (x_{j + 1})` of a chain. -/
def stepIso (x : (isoChain.{u', v'} r).obj X) (j : Fin k) :
    ((r j).app X).toFunctor.obj (((proj.{u', v'} r j.castSucc).app X).toFunctor.obj x) ≅
      ((r j).app X).toFunctor.obj (((proj.{u', v'} r j.succ).app X).toFunctor.obj x) :=
  Pi.isoApp (isoInserter.structureIso x) j

/-- The components of the universal `2`-cells are the isomorphisms of the chain. -/
@[simp]
lemma step_hom_as_app_toNatTrans_app (x : (isoChain.{u', v'} r).obj X) (j : Fin k) :
    ((isoChain.step.{u', v'} r j).hom.as.app X).toNatTrans.app x = (stepIso x j).hom := by
  let α : pi.{0} (fun _ : Fin (k + 1) ↦ M) ⟶ pi.{0} R := pi.lift.{0} fun j ↦ pi.π _ j.castSucc ≫ r j
  let β : pi.{0} (fun _ : Fin (k + 1) ↦ M) ⟶ pi.{0} R := pi.lift.{0} fun j ↦ pi.π _ j.succ ≫ r j
  have h := Pseudofunctor.StrongTrans.pasteIso_hom_as_app_toNatTrans_app
    (isoInserter.iso.{u', v'} α β) (pi.liftCompπ.{0} _ j) (pi.liftCompπ.{0} _ j) X x
  rw [pi.liftCompπ_hom_as_app, pi.liftCompπ_inv_as_app,
    isoInserter.iso_hom_as_app_toNatTrans_app] at h
  -- `step` is by definition the pasting in `h`, and `pi.π R j` evaluates at `j`.
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The components of the inverses of the universal `2`-cells are the inverses of the isomorphisms
of the chain. -/
@[simp]
lemma step_inv_as_app_toNatTrans_app (x : (isoChain.{u', v'} r).obj X) (j : Fin k) :
    ((isoChain.step.{u', v'} r j).inv.as.app X).toNatTrans.app x = (stepIso x j).inv := by
  let α : pi.{0} (fun _ : Fin (k + 1) ↦ M) ⟶ pi.{0} R := pi.lift.{0} fun j ↦ pi.π _ j.castSucc ≫ r j
  let β : pi.{0} (fun _ : Fin (k + 1) ↦ M) ⟶ pi.{0} R := pi.lift.{0} fun j ↦ pi.π _ j.succ ≫ r j
  have h := Pseudofunctor.StrongTrans.pasteIso_inv_as_app_toNatTrans_app
    (isoInserter.iso.{u', v'} α β) (pi.liftCompπ.{0} _ j) (pi.liftCompπ.{0} _ j) X x
  rw [pi.liftCompπ_hom_as_app, pi.liftCompπ_inv_as_app,
    isoInserter.iso_inv_as_app_toNatTrans_app] at h
  -- As for `step_hom_as_app_toNatTrans_app`.
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

-- The body is exposed because the statement of `stepIso_mk` compares isomorphisms whose sources
-- and targets involve the objects of `mk x φ`.
/-- The chain given by objects `x_j` of `M` and isomorphisms `r j (x_j) ≅ r j (x_{j + 1})`. -/
@[expose]
def mk (x : Fin (k + 1) → M.obj X)
    (φ : ∀ j, ((r j).app X).toFunctor.obj (x j.castSucc) ≅ ((r j).app X).toFunctor.obj (x j.succ)) :
    (isoChain.{u', v'} r).obj X :=
  isoInserter.mk.{u', v'} (F := pi.{0} fun _ : Fin (k + 1) ↦ M) (H := pi.{0} R) x (Pi.isoMk φ)

/-- The `j`-th object of `mk x φ` is `x j`. -/
@[simp]
lemma proj_app_obj_mk (x : Fin (k + 1) → M.obj X)
    (φ : ∀ j, ((r j).app X).toFunctor.obj (x j.castSucc) ≅ ((r j).app X).toFunctor.obj (x j.succ))
    (j : Fin (k + 1)) : ((proj.{u', v'} r j).app X).toFunctor.obj (mk x φ) = x j := (rfl)

/-- The isomorphisms of the chain `mk x φ` are the `φ j`. -/
@[simp]
lemma stepIso_mk (x : Fin (k + 1) → M.obj X)
    (φ : ∀ j, ((r j).app X).toFunctor.obj (x j.castSucc) ≅ ((r j).app X).toFunctor.obj (x j.succ))
    (j : Fin k) : stepIso (mk x φ) j = φ j := by
  have h := isoInserter.structureIso_mk.{u', v'} (F := pi.{0} fun _ : Fin (k + 1) ↦ M)
    (H := pi.{0} R) (α := pi.lift.{0} fun j ↦ pi.π _ j.castSucc ≫ r j)
    (β := pi.lift.{0} fun j ↦ pi.π _ j.succ ≫ r j) x (Pi.isoMk φ)
  -- `stepIso` is the `j`-th component `Pi.isoApp` of `structureIso`, and that of `Pi.isoMk φ` is
  -- `φ j` by definition.
  exact Iso.ext (congrFun (congrArg Iso.hom h) j)

/-- A morphism of chains is determined by its components. -/
lemma obj_hom_ext {x y : (isoChain.{u', v'} r).obj X} {f g : x ⟶ y}
    (h : ∀ j, ((proj.{u', v'} r j).app X).toFunctor.map f =
      ((proj.{u', v'} r j).app X).toFunctor.map g) : f = g :=
  -- The image of `f` under `proj r j` is the `j`-th component of its image under `forget`, by
  -- definition.
  ((isoInserter.forget.{u', v'} _ _).app X).toFunctor.map_injective (funext h)

/-- Morphisms `a j` between the objects of two chains are the components of a morphism of chains if
and only if they are compatible with the isomorphisms of the chains. -/
lemma exists_map_proj_eq_iff {x y : (isoChain.{u', v'} r).obj X}
    (a : ∀ j, ((proj.{u', v'} r j).app X).toFunctor.obj x ⟶
      ((proj.{u', v'} r j).app X).toFunctor.obj y) :
    (∃ f : x ⟶ y, ∀ j, ((proj.{u', v'} r j).app X).toFunctor.map f = a j) ↔
      ∀ j : Fin k, ((r j).app X).toFunctor.map (a j.castSucc) ≫ (stepIso y j).hom =
        (stepIso x j).hom ≫ ((r j).app X).toFunctor.map (a j.succ) := by
  -- As in `obj_hom_ext`, both sides of `h` are the families of the two sides here, by definition.
  have h := isoInserter.exists_map_forget_eq_iff.{u', v'} (k := x) (l := y) a
  exact ⟨fun ⟨f, hf⟩ ↦ congrFun (h.mp ⟨f, funext hf⟩),
    fun H ↦ (h.mpr (funext H)).imp fun f hf ↦ congrFun hf⟩

/-- Isomorphisms `e j` between the objects of two chains that are compatible with the isomorphisms
of the chains give an isomorphism of chains. -/
noncomputable def objIsoMk {x y : (isoChain.{u', v'} r).obj X}
    (e : ∀ j, ((proj.{u', v'} r j).app X).toFunctor.obj x ≅
      ((proj.{u', v'} r j).app X).toFunctor.obj y)
    (h : ∀ j : Fin k, ((r j).app X).toFunctor.map (e j.castSucc).hom ≫ (stepIso y j).hom =
      (stepIso x j).hom ≫ ((r j).app X).toFunctor.map (e j.succ).hom) : x ≅ y :=
  -- As in `obj_hom_ext`, both sides of the compatibility condition of `isoInserter.objIsoMk` are
  -- the families of the two sides of `h`, by definition.
  isoInserter.objIsoMk.{u', v'} (k := x) (l := y) (Pi.isoMk e) (funext h)

/-- The morphism between the `j`-th objects given by `objIsoMk e h` is `e j`. -/
@[simp]
lemma proj_app_map_objIsoMk_hom {x y : (isoChain.{u', v'} r).obj X}
    (e : ∀ j, ((proj.{u', v'} r j).app X).toFunctor.obj x ≅
      ((proj.{u', v'} r j).app X).toFunctor.obj y)
    (h : ∀ j : Fin k, ((r j).app X).toFunctor.map (e j.castSucc).hom ≫ (stepIso y j).hom =
      (stepIso x j).hom ≫ ((r j).app X).toFunctor.map (e j.succ).hom) (j : Fin (k + 1)) :
    ((proj.{u', v'} r j).app X).toFunctor.map (objIsoMk e h).hom = (e j).hom :=
  -- The image under `proj r j` is the `j`-th component of the image under `forget`, by definition.
  congrFun (isoInserter.forget_app_map_objIsoMk_hom.{u', v'} (k := x) (l := y) (Pi.isoMk e)
    (funext h)) j

/-- The morphism between the `j`-th objects given by the inverse of `objIsoMk e h` is the inverse of
`e j`. -/
@[simp]
lemma proj_app_map_objIsoMk_inv {x y : (isoChain.{u', v'} r).obj X}
    (e : ∀ j, ((proj.{u', v'} r j).app X).toFunctor.obj x ≅
      ((proj.{u', v'} r j).app X).toFunctor.obj y)
    (h : ∀ j : Fin k, ((r j).app X).toFunctor.map (e j.castSucc).hom ≫ (stepIso y j).hom =
      (stepIso x j).hom ≫ ((r j).app X).toFunctor.map (e j.succ).hom) (j : Fin (k + 1)) :
    ((proj.{u', v'} r j).app X).toFunctor.map (objIsoMk e h).inv = (e j).inv :=
  -- As for `proj_app_map_objIsoMk_hom`.
  congrFun (isoInserter.forget_app_map_objIsoMk_inv.{u', v'} (k := x) (l := y) (Pi.isoMk e)
    (funext h)) j

/-- The isomorphisms of a chain are natural in the chain. -/
@[reassoc]
lemma stepIso_hom_naturality {x y : (isoChain.{u', v'} r).obj X} (f : x ⟶ y) (j : Fin k) :
    ((r j).app X).toFunctor.map (((proj.{u', v'} r j.castSucc).app X).toFunctor.map f) ≫
        (stepIso y j).hom =
      (stepIso x j).hom ≫
        ((r j).app X).toFunctor.map (((proj.{u', v'} r j.succ).app X).toFunctor.map f) :=
  (exists_map_proj_eq_iff _).mp ⟨f, fun _ ↦ rfl⟩ j

/-- The isomorphisms of the pullback of a chain along `f` are the pullbacks of those of the chain,
up to the naturality isomorphisms of the `r j`. -/
@[simp]
lemma stepIso_map_obj_hom {Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (x : (isoChain.{u', v'} r).obj X)
    (j : Fin k) :
    (stepIso (((isoChain.{u', v'} r).map f).toFunctor.obj x) j).hom =
      ((r j).naturality f).hom.toNatTrans.app
          (((proj.{u', v'} r j.castSucc).app X).toFunctor.obj x) ≫
        ((R j).map f).toFunctor.map (stepIso x j).hom ≫
          ((r j).naturality f).inv.toNatTrans.app
            (((proj.{u', v'} r j.succ).app X).toFunctor.obj x) := by
  have h := congrFun (isoInserter.structureIso_map_obj_hom.{u', v'} f x) j
  let y := ((isoInserter.forget.{u', v'} _ _).app X).toFunctor.obj x
  -- The naturality isomorphisms of `pi.π _ i ≫ r j` are those of `r j`. The equations are composed
  -- as terms, because `pi.π _ i` commutes with pullback along `f` only by definition.
  have h₁ := (Pseudofunctor.StrongTrans.comp_naturality_hom_app (pi.π.{0} _ j.castSucc) (r j) f
    y).trans ((congrArg (((r j).app Y).toFunctor.map · ≫ _) (pi.π_naturality_hom_app _ _ f y)).trans
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)))
  have h₂ := (Pseudofunctor.StrongTrans.comp_naturality_inv_app (pi.π.{0} _ j.succ) (r j) f
    y).trans ((congrArg (_ ≫ ((r j).app Y).toFunctor.map ·) (pi.π_naturality_inv_app _ _ f y)).trans
      ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))
  -- `stepIso` is the `j`-th component of `structureIso`, and the naturality isomorphisms of the two
  -- morphisms `M^{k + 1} ⟶ ∏ j, R j` have those of `pi.π _ i ≫ r j` as components, by definition.
  exact h.trans (congrArg₂ (· ≫ ((R j).map f).toFunctor.map (stepIso x j).hom ≫ ·) h₁ h₂)

/-- The inverses of the isomorphisms of the pullback of a chain along `f`, as in
`stepIso_map_obj_hom`. -/
@[simp]
lemma stepIso_map_obj_inv {Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) (x : (isoChain.{u', v'} r).obj X)
    (j : Fin k) :
    (stepIso (((isoChain.{u', v'} r).map f).toFunctor.obj x) j).inv =
      ((r j).naturality f).hom.toNatTrans.app
          (((proj.{u', v'} r j.succ).app X).toFunctor.obj x) ≫
        ((R j).map f).toFunctor.map (stepIso x j).inv ≫
          ((r j).naturality f).inv.toNatTrans.app
            (((proj.{u', v'} r j.castSucc).app X).toFunctor.obj x) := by
  -- The right side of `stepIso_map_obj_hom` is the morphism of the following isomorphism.
  let e := (Cat.Hom.toNatIso ((r j).naturality f)).app
      (((proj.{u', v'} r j.castSucc).app X).toFunctor.obj x) ≪≫
    ((R j).map f).toFunctor.mapIso (stepIso x j) ≪≫
      ((Cat.Hom.toNatIso ((r j).naturality f)).app _).symm
  exact (congrArg Iso.inv (Iso.ext (β := e) (stepIso_map_obj_hom f x j))).trans
    (Category.assoc _ _ _)

/-- Let `e` be an isomorphism from the pullback of a chain `x` along `f` to a chain `y`. On the
`j`-th objects, transporting the pullback of an automorphism `φ` of `x` along `e` is transporting
the pullback of the automorphism of the `j`-th object given by `φ`. -/
lemma mapAut_proj_app_autMulEquivOfIso_mapAut {Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    {x : (isoChain.{u', v'} r).obj X} {y : (isoChain.{u', v'} r).obj Y}
    (e : ((isoChain.{u', v'} r).map f).toFunctor.obj x ≅ y) (j : Fin (k + 1)) (φ : Aut x) :
    ((proj.{u', v'} r j).app Y).toFunctor.mapAut y
        (Aut.autMulEquivOfIso e (((isoChain.{u', v'} r).map f).toFunctor.mapAut x φ)) =
      Aut.autMulEquivOfIso (((proj.{u', v'} r j).app Y).toFunctor.mapIso e)
        ((M.map f).toFunctor.mapAut _ (((proj.{u', v'} r j).app X).toFunctor.mapAut x φ)) :=
  -- `proj r j` commutes with pullback along `f` by definition.
  Functor.mapAut_autMulEquivOfIso _ _ _

/-! ### Constant chains -/

section Const

variable {Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) {x : M.obj X} {y : M.obj Y}
  (e : (M.map f).toFunctor.obj x ≅ y)

variable (r) in
/-- The **constant chain** at an object `x` of `M`: all its objects are `x` and all its isomorphisms
are identities. It abbreviates an instance of `mk`, so that the lemmas about `mk` apply. -/
abbrev const (x : M.obj X) : (isoChain.{u', v'} r).obj X :=
  mk.{u', v'} (fun _ ↦ x) fun _ ↦ Iso.refl _

variable (r) in
/-- An isomorphism `e` from the pullback of `x` along `f` to `y` gives an isomorphism from the
pullback of the constant chain at `x` to the constant chain at `y`. -/
noncomputable def mapConstIso :
    ((isoChain.{u', v'} r).map f).toFunctor.obj (const r x) ≅ const r y :=
  objIsoMk.{u', v'} (fun _ ↦ e) fun j ↦ by
    -- The statement for the pullback functor of `R j`. The naturality isomorphisms cancel. It is
    -- applied as a term, because the objects of the constant chain are `x` only by definition.
    have key {C C' : Type _} [Category C] [Category C'] (F : C ⥤ C') {a b : C'} {c : C}
        (n : a ≅ F.obj c) (f : a ⟶ b) : f ≫ 𝟙 b = (n.hom ≫ F.map (𝟙 c) ≫ n.inv) ≫ f := by simp
    rw [stepIso_map_obj_hom, stepIso_mk, stepIso_mk]
    exact key ((R j).map f).toFunctor ((Cat.Hom.toNatIso ((r j).naturality f)).app x) _

/-- On every object of the chains, `mapConstIso r f e` is `e`. -/
@[simp]
lemma proj_app_mapIso_mapConstIso (j : Fin (k + 1)) :
    ((proj.{u', v'} r j).app Y).toFunctor.mapIso (mapConstIso r f e) = e :=
  Iso.ext (proj_app_map_objIsoMk_hom.{u', v'} _ _ j)

variable {θ : M ⟶ M} (c : (θ.app X).toFunctor.obj x ≅ x) (d : (θ.app Y).toFunctor.obj y ≅ y)

variable (r) in
/-- The constant chain at `x` with an isomorphism `c : θ x ≅ x`, as an object of the pseudofunctor
of chains `x₀, …, x_k` with an isomorphism `θ x₀ ≅ x_k`. It abbreviates an instance of
`isoInserter.mk`, so that the lemmas about `isoInserter.mk` apply. -/
abbrev constTwisted :
    (isoInserter.{u', v'} (proj.{u', v'} r 0 ≫ θ) (proj.{u', v'} r (Fin.last k))).obj X :=
  isoInserter.mk.{u', v'} (const r x) c

variable (h : (θ.app Y).toFunctor.map e.hom ≫ d.hom =
  (θ.naturality f).hom.toNatTrans.app x ≫ (M.map f).toFunctor.map c.hom ≫ e.hom)

variable (r) in
/-- An isomorphism `e` from the pullback of `x` along `f` to `y` that is compatible with
`c : θ x ≅ x` and `d : θ y ≅ y` gives an isomorphism from the pullback of `constTwisted r c` along
`f` to `constTwisted r d`. Its underlying isomorphism of chains is `mapConstIso r f e`
(`forget_app_mapIso_mapConstTwistedIso`). -/
noncomputable def mapConstTwistedIso :
    ((isoInserter.{u', v'} (proj.{u', v'} r 0 ≫ θ) (proj.{u', v'} r (Fin.last k))).map
      f).toFunctor.obj (constTwisted r c) ≅ constTwisted r d :=
  isoInserter.objIsoMk.{u', v'} (mapConstIso r f e) (by
    have hp (j) : ((proj.{u', v'} r j).app Y).toFunctor.map (mapConstIso r f e).hom = e.hom :=
      congrArg Iso.hom (proj_app_mapIso_mapConstIso f e j)
    have hs {Z : LocallyDiscrete Cᵒᵖ} {z : M.obj Z} (c : (θ.app Z).toFunctor.obj z ≅ z) :
        isoInserter.structureIso.{u', v'} (constTwisted r c) = c :=
      isoInserter.structureIso_mk _ _
    -- The compatibility `h`, with the identities that the naturality isomorphisms of the
    -- projections contribute. It is applied as a term, because the objects of the constant chains
    -- are `x` and `y`, and `proj r j` commutes with pullback along `f`, only by definition.
    have key {A B : Type _} [Category A] [Category B] (F : A ⥤ B) {a a' : A} {b₁ b₂ b₃ : B}
        {p : a ⟶ a'} {w : F.obj a' ⟶ b₃} {n : F.obj a ⟶ b₁} {m : b₁ ⟶ b₂} {q : b₂ ⟶ b₃}
        (h : F.map p ≫ w = n ≫ m ≫ q) : F.map p ≫ w = ((F.map (𝟙 a) ≫ n) ≫ m ≫ 𝟙 _) ≫ q := by
      simp [h]
    rw [isoInserter.structureIso_map_obj_hom, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      proj_naturality_hom_app, proj_naturality_inv_app, hs, hs]
    exact (congrArg ((θ.app _).toFunctor.map · ≫ _) (hp 0)).trans
      ((key _ h).trans (congrArg (_ ≫ ·) (hp _).symm)))

/-- The isomorphism of chains underlying `mapConstTwistedIso r f e c d h` is `mapConstIso r f e`. -/
@[simp]
lemma forget_app_mapIso_mapConstTwistedIso :
    ((isoInserter.forget.{u', v'} (proj.{u', v'} r 0 ≫ θ)
      (proj.{u', v'} r (Fin.last k))).app Y).toFunctor.mapIso (mapConstTwistedIso r f e c d h) =
        -- Elaborating this with the expected type takes too long.
        (mapConstIso r f e :) :=
  Iso.ext (isoInserter.forget_app_map_objIsoMk_hom.{u', v'} _ _)

/-- On every object of the chains, `mapConstTwistedIso r f e c d h` is `e`. -/
lemma forget_comp_proj_app_mapIso_mapConstTwistedIso (j : Fin (k + 1)) :
    ((isoInserter.forget.{u', v'} (proj.{u', v'} r 0 ≫ θ) (proj.{u', v'} r (Fin.last k)) ≫
      proj.{u', v'} r j).app Y).toFunctor.mapIso (mapConstTwistedIso r f e c d h) = e :=
  -- The component of a composite is the composite of the components, by definition.
  (congrArg ((proj.{u', v'} r j).app Y).toFunctor.mapIso
    (forget_app_mapIso_mapConstTwistedIso f e c d h)).trans (proj_app_mapIso_mapConstIso f e j)

/-- On the `j`-th objects, transporting the pullback of an automorphism `φ` of `constTwisted r c`
along `mapConstTwistedIso r f e c d h` is transporting the pullback of the automorphism of `x` given
by `φ` along `e`. -/
lemma mapAut_forget_comp_proj_app_autMulEquivOfIso_mapAut (j : Fin (k + 1))
    (φ : Aut (constTwisted r c)) :
    ((isoInserter.forget.{u', v'} (proj.{u', v'} r 0 ≫ θ) (proj.{u', v'} r (Fin.last k)) ≫
      proj.{u', v'} r j).app Y).toFunctor.mapAut _
        (Aut.autMulEquivOfIso (mapConstTwistedIso r f e c d h)
          (((isoInserter.{u', v'} (proj.{u', v'} r 0 ≫ θ) (proj.{u', v'} r (Fin.last k))).map
            f).toFunctor.mapAut _ φ)) =
      Aut.autMulEquivOfIso e ((M.map f).toFunctor.mapAut _
        (((isoInserter.forget.{u', v'} (proj.{u', v'} r 0 ≫ θ) (proj.{u', v'} r (Fin.last k)) ≫
          proj.{u', v'} r j).app X).toFunctor.mapAut _ φ)) := by
  have H := Functor.mapAut_autMulEquivOfIso
    ((isoInserter.forget.{u', v'} (proj.{u', v'} r 0 ≫ θ) (proj.{u', v'} r (Fin.last k)) ≫
      proj.{u', v'} r j).app Y).toFunctor (mapConstTwistedIso r f e c d h) (Functor.mapAut _ _ φ)
  rw [forget_comp_proj_app_mapIso_mapConstTwistedIso] at H
  -- The projections commute with pullback along `f` by definition.
  exact H

end Const

/-- A chain of length zero is a single object of `M`. -/
instance isEquivalence_proj_app
    {R : Fin 0 → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (r : ∀ j, M ⟶ R j) (j : Fin 1) : ((proj.{u', v'} r j).app X).toFunctor.IsEquivalence where
  faithful := ⟨fun {x y} f g h ↦ obj_hom_ext fun i ↦ by
    rwa [show i = j from Subsingleton.elim (α := Fin 1) i j]⟩
  full := ⟨fun {x y} a ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 j
    obtain ⟨f, hf⟩ := (exists_map_proj_eq_iff (x := x) (y := y)
      fun i ↦ Fin.cases a (fun i ↦ i.elim0) i).mpr fun i ↦ i.elim0
    exact ⟨f, hf 0⟩⟩
  essSurj := ⟨fun x ↦ ⟨mk (fun _ ↦ x) fun i ↦ i.elim0, ⟨eqToIso (proj_app_obj_mk _ _ j)⟩⟩⟩

section lift

variable (r) (a : Fin (k + 1) → (K ⟶ M)) (e : ∀ j : Fin k, a j.castSucc ≫ r j ≅ a j.succ ≫ r j)

/-- The `2`-cell between the two morphisms `K ⟶ ∏ j, R j` given by the `e j`. -/
def liftIso :
    pi.lift.{0} a ≫ (pi.lift.{0} fun j ↦ pi.π (fun _ : Fin (k + 1) ↦ M) j.castSucc ≫ r j) ≅
      pi.lift.{0} a ≫ pi.lift.{0} fun j ↦ pi.π (fun _ : Fin (k + 1) ↦ M) j.succ ≫ r j :=
  let P := pi.{0} fun _ : Fin (k + 1) ↦ M
  let α : P ⟶ pi.{0} R := pi.lift.{0} fun j ↦ pi.π _ j.castSucc ≫ r j
  let β : P ⟶ pi.{0} R := pi.lift.{0} fun j ↦ pi.π _ j.succ ≫ r j
  let p : K ⟶ P := pi.lift.{0} a
  pi.isoMk.{0} fun j ↦
    let c : α ≫ pi.π.{0} R j ≅ pi.π _ j.castSucc ≫ r j := pi.liftCompπ.{0} _ j
    let c' : β ≫ pi.π.{0} R j ≅ pi.π _ j.succ ≫ r j := pi.liftCompπ.{0} _ j
    let d (i : Fin (k + 1)) : p ≫ pi.π _ i ≅ a i := pi.liftCompπ.{0} a i
    α_ p α _ ≪≫ whiskerLeftIso p c ≪≫ (α_ p _ (r j)).symm ≪≫ whiskerRightIso (d _) (r j) ≪≫
      e j ≪≫ whiskerRightIso (d _).symm (r j) ≪≫ α_ p _ (r j) ≪≫ whiskerLeftIso p c'.symm ≪≫
      (α_ p β _).symm

-- The body is exposed because the statement of `stepIso_lift_app_obj_hom` compares morphisms whose
-- sources and targets involve the objects of the image of `x` under `lift r a e`.
/-- The morphism into the pseudofunctor of chains given by morphisms `a j : K ⟶ M` and invertible
`2`-cells `a j ≫ r j ≅ a (j + 1) ≫ r j`. -/
@[expose]
def lift : K ⟶ isoChain.{u', v'} r :=
  isoInserter.lift.{u', v'} _ _ (pi.lift.{0} a) (liftIso r a e)

/-- The `j`-th object of the image of `x` under `lift r a e` is the image of `x` under `a j`. -/
@[simp]
lemma proj_app_obj_lift_app_obj (j : Fin (k + 1)) (X : LocallyDiscrete Cᵒᵖ) (x : K.obj X) :
    ((proj.{u', v'} r j).app X).toFunctor.obj (((lift r a e).app X).toFunctor.obj x) =
      ((a j).app X).toFunctor.obj x := (rfl)

/-- The `j`-th component of the image of `f` under `lift r a e` is the image of `f` under `a j`. -/
@[simp]
lemma proj_app_map_lift_app_map (j : Fin (k + 1)) (X : LocallyDiscrete Cᵒᵖ) {x y : K.obj X}
    (f : x ⟶ y) :
    ((proj.{u', v'} r j).app X).toFunctor.map (((lift r a e).app X).toFunctor.map f) =
      ((a j).app X).toFunctor.map f := (rfl)

/-- The `j`-th object of `lift r a e` is `a j`. -/
def liftCompProj (j : Fin (k + 1)) : lift r a e ≫ proj.{u', v'} r j ≅ a j :=
  let p : isoChain.{u', v'} r ⟶ pi.{0} fun _ : Fin (k + 1) ↦ M := isoInserter.forget.{u', v'} _ _
  let c : lift r a e ≫ p ≅ pi.lift.{0} a := isoInserter.liftCompForget _ _ _ _
  (α_ (lift r a e) p (pi.π.{0} _ j)).symm ≪≫ whiskerRightIso c _ ≪≫ pi.liftCompπ.{0} a j

/-- The components of `liftCompProj` are identities. -/
@[simp]
lemma liftCompProj_hom_as_app (j : Fin (k + 1)) (X : LocallyDiscrete Cᵒᵖ) :
    (liftCompProj r a e j).hom.as.app X = 𝟙 _ := by
  ext x
  -- The components of the associator and of `pi.liftCompπ` are identities, and that of the
  -- whiskering is the `j`-th entry of the component of `liftCompForget`, by definition.
  change 𝟙 _ ≫ ((isoInserter.liftCompForget _ _ (pi.lift.{0} a) (liftIso r a e)).hom.as.app
    X).toNatTrans.app x j ≫ 𝟙 _ = 𝟙 _
  rw [isoInserter.liftCompForget_hom_as_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The components of the inverse of `liftCompProj` are identities. -/
@[simp]
lemma liftCompProj_inv_as_app (j : Fin (k + 1)) (X : LocallyDiscrete Cᵒᵖ) :
    (liftCompProj r a e j).inv.as.app X = 𝟙 _ := by
  ext x
  -- As for `liftCompProj_hom_as_app`, with the composite in the inverse order.
  change (𝟙 _ ≫ ((isoInserter.liftCompForget _ _ (pi.lift.{0} a) (liftIso r a e)).inv.as.app
    X).toNatTrans.app x j) ≫ 𝟙 _ = 𝟙 _
  rw [isoInserter.liftCompForget_inv_as_app]
  exact (Category.comp_id _).trans (Category.id_comp _)

/-- The isomorphisms of the image of `x` under `lift r a e` are the components of the `e j`. -/
@[simp]
lemma stepIso_lift_app_obj_hom (X : LocallyDiscrete Cᵒᵖ) (x : K.obj X) (j : Fin k) :
    (stepIso (((lift r a e).app X).toFunctor.obj x) j).hom =
      ((e j).hom.as.app X).toNatTrans.app x := by
  have h := isoInserter.structureIso_lift_app_obj_hom.{u', v'} _ _ (pi.lift.{0} a) (liftIso r a e)
    X x
  -- `stepIso` is the `j`-th component of `structureIso`, and the associators, whiskerings and
  -- `pi.liftCompπ` in `liftIso` have identities as components, by definition.
  refine (congrFun h j).trans ?_
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ ((r j).app X).toFunctor.map (𝟙 _) ≫
    ((e j).hom.as.app X).toNatTrans.app x ≫ ((r j).app X).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
  -- The remaining identities live over objects that agree with the target of `e j` by definition.
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)

/-- The inverses of the isomorphisms of the image of `x` under `lift r a e` are the components of
the inverses of the `e j`. -/
@[simp]
lemma stepIso_lift_app_obj_inv (X : LocallyDiscrete Cᵒᵖ) (x : K.obj X) (j : Fin k) :
    (stepIso (((lift r a e).app X).toFunctor.obj x) j).inv =
      ((e j).inv.as.app X).toNatTrans.app x :=
  -- The objects of the image of `x` are the images of `x` under the `a j` by definition.
  congrArg Iso.inv (Iso.ext
    (β := twoFiberProduct.liftIso (r j) (r j) (a j.castSucc) (a j.succ) (e j) X x)
    (stepIso_lift_app_obj_hom r a e X x j))

/-- The universal `2`-cells pull back along `lift r a e` to the `e j`. -/
lemma whiskerLeft_lift_step_hom (j : Fin k) :
    lift r a e ◁ (isoChain.step.{u', v'} r j).hom =
      (α_ _ _ _).inv ≫ (liftCompProj r a e j.castSucc).hom ▷ r j ≫ (e j).hom ≫
        (liftCompProj r a e j.succ).inv ▷ r j ≫ (α_ _ _ _).hom := by
  refine (Pseudofunctor.StrongTrans.whiskerLeft_eq_iff _ _ _ _ _).mpr fun X x ↦ ?_
  rw [step_hom_as_app_toNatTrans_app, liftCompProj_hom_as_app, liftCompProj_inv_as_app]
  refine (stepIso_lift_app_obj_hom r a e X x j).trans ?_
  -- As for `isoInserter.whiskerLeft_lift_iso_hom`.
  change _ = ((r j).app X).toFunctor.map (𝟙 _) ≫ _ ≫ ((r j).app X).toFunctor.map (𝟙 _)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

-- This lemma, its inverse form and the two lemmas `structureIso_map_map_app_obj_hom` and `_inv` are
-- not `simp` lemmas: their left-hand sides are not in simp normal form, since `simp` rewrites them
-- with the lemmas on the structure isomorphisms of `isoInserter.lift` and `isoInserter.map`.
/-- Let `lift r a e : K ⟶ isoChain r` be given by the objects `a j : K ⟶ M` and the isomorphisms
`e j`, and let `ε : a 0 ≫ φ ≅ a (Fin.last k)` be an isomorphism between its first object, twisted by
`φ`, and its last object. The structure isomorphism of the image of `z` is the component of `ε` at
`z`. -/
lemma structureIso_lift_lift_app_obj_hom (φ : M ⟶ M) (ε : a 0 ≫ φ ≅ a (Fin.last k))
    (z : K.obj X) :
    (isoInserter.structureIso.{u', v'} (((isoInserter.lift.{u', v'}
      (proj.{u', v'} r 0 ≫ φ) (proj.{u', v'} r (Fin.last k)) (lift r a e)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (liftCompProj r a e 0) φ ≪≫
        ε ≪≫ (liftCompProj r a e (Fin.last k)).symm)).app X).toFunctor.obj z)).hom =
      (ε.hom.as.app X).toNatTrans.app z := by
  refine (isoInserter.structureIso_lift_app_obj_hom.{u', v'} _ _ _ _ _ z).trans ?_
  have key {D D' : Type _} [Category D] [Category D'] (G : D ⥤ D') {A : D} {B : D'} {g : A ⟶ A}
      (hg : g = 𝟙 A) (x : G.obj A ⟶ B) {g' : B ⟶ B} (hg' : g' = 𝟙 B) :
      𝟙 _ ≫ G.map g ≫ x ≫ g' = x := by
    simp [hg, hg']
  -- The associator and the comparisons `liftCompProj` have identities as components.
  exact key (φ.app X).toFunctor
    congr($(liftCompProj_hom_as_app r a e 0 X).toNatTrans.app z) _
    congr($(liftCompProj_inv_as_app r a e (Fin.last k) X).toNatTrans.app z)

/-- The inverse of the structure isomorphism in `structureIso_lift_lift_app_obj_hom`. -/
lemma structureIso_lift_lift_app_obj_inv (φ : M ⟶ M) (ε : a 0 ≫ φ ≅ a (Fin.last k))
    (z : K.obj X) :
    (isoInserter.structureIso.{u', v'} (((isoInserter.lift.{u', v'}
      (proj.{u', v'} r 0 ≫ φ) (proj.{u', v'} r (Fin.last k)) (lift r a e)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (liftCompProj r a e 0) φ ≪≫
        ε ≪≫ (liftCompProj r a e (Fin.last k)).symm)).app X).toFunctor.obj z)).inv =
      (ε.inv.as.app X).toNatTrans.app z :=
  congrArg Iso.inv (Iso.ext
    (β := ⟨_, _, Pseudofunctor.StrongTrans.hom_inv_id_as_app_toNatTrans_app ε X z,
      Pseudofunctor.StrongTrans.inv_hom_id_as_app_toNatTrans_app ε X z⟩)
    (structureIso_lift_lift_app_obj_hom r a e φ ε z))

end lift

section map

variable {M' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  {R' : Fin k → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} {r' : ∀ j, M' ⟶ R' j}
  (a : M ⟶ M') (b : ∀ j, R j ⟶ R' j) (κ : ∀ j, r j ≫ b j ≅ a ≫ r' j)

-- The body is exposed for the same reason as that of `lift`.
/-- The morphism between pseudofunctors of chains given by morphisms `a : M ⟶ M'` and
`b j : R j ⟶ R' j` that commute with `r` and `r'` up to invertible `2`-cells. It sends a chain with
objects `x_j` to the chain with objects `a (x_j)` and isomorphisms
`r' j (a (x_j)) ≅ b j (r j (x_j)) ≅ b j (r j (x_{j + 1})) ≅ r' j (a (x_{j + 1}))`. -/
@[expose]
def map : isoChain.{u', v'} r ⟶ isoChain.{u', v'} r' :=
  lift r' (fun j ↦ proj.{u', v'} r j ≫ a) fun j ↦
    pasteIso (isoChain.step.{u', v'} r j) (κ j) (κ j)

/-- The `j`-th object of the image of a chain `x` under `map a b κ` is the image under `a` of the
`j`-th object of `x`. -/
@[simp]
lemma proj_app_obj_map_app_obj (j : Fin (k + 1)) (x : (isoChain.{u', v'} r).obj X) :
    ((proj.{u', v'} r' j).app X).toFunctor.obj (((map a b κ).app X).toFunctor.obj x) =
      (a.app X).toFunctor.obj (((proj.{u', v'} r j).app X).toFunctor.obj x) := (rfl)

/-- The `j`-th component of the image of a morphism `f` of chains under `map a b κ` is the image
under `a` of the `j`-th component of `f`. -/
@[simp]
lemma proj_app_map_map_app_map (j : Fin (k + 1)) {x y : (isoChain.{u', v'} r).obj X} (f : x ⟶ y) :
    ((proj.{u', v'} r' j).app X).toFunctor.map (((map a b κ).app X).toFunctor.map f) =
      (a.app X).toFunctor.map (((proj.{u', v'} r j).app X).toFunctor.map f) := (rfl)

/-- The isomorphisms of the image of a chain `x` under `map a b κ` are the images under the `b j` of
those of `x`, conjugated by the components of the `κ j`. -/
@[simp]
lemma stepIso_map_app_obj_hom (x : (isoChain.{u', v'} r).obj X) (j : Fin k) :
    (stepIso (((map a b κ).app X).toFunctor.obj x) j).hom =
      ((κ j).inv.as.app X).toNatTrans.app
          (((proj.{u', v'} r j.castSucc).app X).toFunctor.obj x) ≫
        ((b j).app X).toFunctor.map (stepIso x j).hom ≫
          ((κ j).hom.as.app X).toNatTrans.app
            (((proj.{u', v'} r j.succ).app X).toFunctor.obj x) := by
  rw [← step_hom_as_app_toNatTrans_app x]
  -- `map` is by definition `lift` of the pasted `2`-cell, and the components of a composite are the
  -- composites of the components.
  exact (stepIso_lift_app_obj_hom r' (fun j ↦ proj.{u', v'} r j ≫ a)
    (fun j ↦ pasteIso (isoChain.step.{u', v'} r j) (κ j) (κ j)) X x j).trans
      (Pseudofunctor.StrongTrans.pasteIso_hom_as_app_toNatTrans_app _ _ _ X x)

/-- The inverses of the isomorphisms of the image of a chain `x` under `map a b κ`, as in
`stepIso_map_app_obj_hom`. -/
@[simp]
lemma stepIso_map_app_obj_inv (x : (isoChain.{u', v'} r).obj X) (j : Fin k) :
    (stepIso (((map a b κ).app X).toFunctor.obj x) j).inv =
      ((κ j).inv.as.app X).toNatTrans.app
          (((proj.{u', v'} r j.succ).app X).toFunctor.obj x) ≫
        ((b j).app X).toFunctor.map (stepIso x j).inv ≫
          ((κ j).hom.as.app X).toNatTrans.app
            (((proj.{u', v'} r j.castSucc).app X).toFunctor.obj x) := by
  rw [← step_inv_as_app_toNatTrans_app x]
  -- `map` is by definition `lift` of the pasted `2`-cell, and the components of a composite are the
  -- composites of the components.
  exact (stepIso_lift_app_obj_inv r' (fun j ↦ proj.{u', v'} r j ≫ a)
    (fun j ↦ pasteIso (isoChain.step.{u', v'} r j) (κ j) (κ j)) X x j).trans
      (Pseudofunctor.StrongTrans.pasteIso_inv_as_app_toNatTrans_app _ _ _ X x)

/-- The `j`-th object of `map a b κ` is the `j`-th object followed by `a`. -/
def mapCompProj (j : Fin (k + 1)) :
    map a b κ ≫ proj.{u', v'} r' j ≅ proj.{u', v'} r j ≫ a :=
  liftCompProj _ _ _ j

/-- The components of `mapCompProj` are identities. -/
@[simp]
lemma mapCompProj_hom_as_app (j : Fin (k + 1)) (X : LocallyDiscrete Cᵒᵖ) :
    (mapCompProj a b κ j).hom.as.app X = 𝟙 _ :=
  liftCompProj_hom_as_app _ _ _ j X

/-- The components of the inverse of `mapCompProj` are identities. -/
@[simp]
lemma mapCompProj_inv_as_app (j : Fin (k + 1)) (X : LocallyDiscrete Cᵒᵖ) :
    (mapCompProj a b κ j).inv.as.app X = 𝟙 _ :=
  liftCompProj_inv_as_app _ _ _ j X

/-- Consider chains with an isomorphism between their first object, twisted by an endomorphism `φ`
of `M`, and their last object, and the morphism to the chains of the same kind for `φ'` given by
`map a b κ` and `e : φ ≫ a ≅ a ≫ φ'`. The structure isomorphism of the image of `z` is the image
under `a` of that of `z`, preceded by the component of the inverse of `e`. -/
lemma structureIso_map_map_app_obj_hom (φ : M ⟶ M) (φ' : M' ⟶ M') (e : φ ≫ a ≅ a ≫ φ')
    (z : (isoInserter.{u', v'} (proj.{u', v'} r 0 ≫ φ) (proj.{u', v'} r (Fin.last k))).obj X) :
    (isoInserter.structureIso.{u', v'} (((isoInserter.map.{u', v'} (map a b κ) a
      (α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (mapCompProj a b κ 0).symm φ' ≪≫ α_ _ _ _)
      (mapCompProj a b κ (Fin.last k)).symm).app X).toFunctor.obj z)).hom =
    (e.inv.as.app X).toNatTrans.app (((proj.{u', v'} r 0).app X).toFunctor.obj
        (((isoInserter.forget.{u', v'} _ _).app X).toFunctor.obj z)) ≫
      (a.app X).toFunctor.map (isoInserter.structureIso.{u', v'} z).hom := by
  refine (isoInserter.structureIso_map_app_obj_hom.{u', v'} _ _ _ _ z).trans ?_
  have key {D D' : Type _} [Category D] [Category D'] (G : D ⥤ D') {A : D} {B B' : D'} {g : A ⟶ A}
      (hg : g = 𝟙 A) (x : G.obj A ⟶ B) (y : B ⟶ B') {g' : B' ⟶ B'} (hg' : g' = 𝟙 B') :
      ((((𝟙 _ ≫ G.map g) ≫ 𝟙 _) ≫ x) ≫ 𝟙 _) ≫ y ≫ g' = x ≫ y := by
    simp [hg, hg']
  -- The associators and the comparisons `mapCompProj` have identities as components.
  exact key (φ'.app X).toFunctor
    congr($(mapCompProj_hom_as_app a b κ 0 X).toNatTrans.app _) _ _
    congr($(mapCompProj_inv_as_app a b κ (Fin.last k) X).toNatTrans.app _)

/-- The inverse of the structure isomorphism in `structureIso_map_map_app_obj_hom`. -/
lemma structureIso_map_map_app_obj_inv (φ : M ⟶ M) (φ' : M' ⟶ M') (e : φ ≫ a ≅ a ≫ φ')
    (z : (isoInserter.{u', v'} (proj.{u', v'} r 0 ≫ φ) (proj.{u', v'} r (Fin.last k))).obj X) :
    (isoInserter.structureIso.{u', v'} (((isoInserter.map.{u', v'} (map a b κ) a
      (α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (mapCompProj a b κ 0).symm φ' ≪≫ α_ _ _ _)
      (mapCompProj a b κ (Fin.last k)).symm).app X).toFunctor.obj z)).inv =
    (a.app X).toFunctor.map (isoInserter.structureIso.{u', v'} z).inv ≫
      (e.hom.as.app X).toNatTrans.app (((proj.{u', v'} r 0).app X).toFunctor.obj
        (((isoInserter.forget.{u', v'} _ _).app X).toFunctor.obj z)) :=
  congrArg Iso.inv (Iso.ext
    (β := ⟨_, _, Pseudofunctor.StrongTrans.inv_hom_id_as_app_toNatTrans_app e X _,
        Pseudofunctor.StrongTrans.hom_inv_id_as_app_toNatTrans_app e X _⟩ ≪≫
      (a.app X).toFunctor.mapIso (isoInserter.structureIso.{u', v'} z))
    (structureIso_map_map_app_obj_hom a b κ φ φ' e z))

end map

section homMk

variable {φ ψ : K ⟶ isoChain.{u', v'} r}

/-- Two modifications between strong transformations into the pseudofunctor of chains agree when
their composites with all `proj r j` do. -/
lemma hom_ext {m n : φ ⟶ ψ} (h : ∀ j, m ▷ proj.{u', v'} r j = n ▷ proj.{u', v'} r j) : m = n := by
  ext X x
  refine obj_hom_ext fun j ↦ ?_
  have h' := congrArg (fun m ↦ (m.as.app X).toNatTrans.app x) (h j)
  simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app] at h'
  -- The component of `m ▷ proj r j` at `x` is the image of that of `m` under `proj r j`, by
  -- definition.
  exact h'

/-- The compatibility of modifications `m j : φ ≫ proj r j ⟶ ψ ≫ proj r j` with `step r j`, on
components. -/
private lemma homMk_w (m : ∀ j, φ ≫ proj.{u', v'} r j ⟶ ψ ≫ proj.{u', v'} r j) (j : Fin k)
    (w : m j.castSucc ▷ r j ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoChain.step.{u', v'} r j).hom ≫
        (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoChain.step.{u', v'} r j).hom ≫ (α_ _ _ _).inv ≫ m j.succ ▷ r j)
    (X : LocallyDiscrete Cᵒᵖ) (x : K.obj X) :
    ((r j).app X).toFunctor.map (((m j.castSucc).as.app X).toNatTrans.app x) ≫
        (stepIso ((ψ.app X).toFunctor.obj x) j).hom =
      (stepIso ((φ.app X).toFunctor.obj x) j).hom ≫
        ((r j).app X).toFunctor.map (((m j.succ).as.app X).toNatTrans.app x) := by
  have h := (Pseudofunctor.StrongTrans.whiskerRight_comp_whiskerLeft_eq_iff _ _ _).mp w X x
  rwa [step_hom_as_app_toNatTrans_app, step_hom_as_app_toNatTrans_app] at h

/-- The modification between the composites with `isoInserter.forget` given by the `m j`. -/
private def homMkForget (m : ∀ j, φ ≫ proj.{u', v'} r j ⟶ ψ ≫ proj.{u', v'} r j) :
    φ ≫ isoInserter.forget.{u', v'} _ _ ⟶ ψ ≫ isoInserter.forget.{u', v'} _ _ :=
  pi.homMk.{0} fun j ↦ (α_ _ _ _).hom ≫ m j ≫ (α_ _ _ _).inv

private lemma homMkForget_app (m : ∀ j, φ ≫ proj.{u', v'} r j ⟶ ψ ≫ proj.{u', v'} r j)
    (x : K.obj X) (j : Fin (k + 1)) :
    ((homMkForget m).as.app X).toNatTrans.app x j = ((m j).as.app X).toNatTrans.app x :=
  -- The associators have identities as components, by definition.
  (Category.id_comp _).trans (Category.comp_id _)

/-- If the `m j` are compatible with the `2`-cells `step r j`, then `homMkForget m` is compatible
with the universal `2`-cell of the iso-inserter. -/
private lemma homMkForget_w (m : ∀ j, φ ≫ proj.{u', v'} r j ⟶ ψ ≫ proj.{u', v'} r j)
    (w : ∀ j : Fin k, m j.castSucc ▷ r j ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoChain.step.{u', v'} r j).hom ≫
        (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoChain.step.{u', v'} r j).hom ≫ (α_ _ _ _).inv ≫ m j.succ ▷ r j) :
    homMkForget m ▷ _ ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoInserter.iso.{u', v'} _ _).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoInserter.iso.{u', v'} _ _).hom ≫ (α_ _ _ _).inv ≫
        homMkForget m ▷ _ := by
  refine (Pseudofunctor.StrongTrans.whiskerRight_comp_whiskerLeft_eq_iff _ _ _).mpr fun X x ↦ ?_
  rw [isoInserter.iso_hom_as_app_toNatTrans_app, isoInserter.iso_hom_as_app_toNatTrans_app]
  funext j
  have h := homMk_w m j (w j) X x
  rw [← homMkForget_app, ← homMkForget_app] at h
  -- `stepIso` is the `j`-th component of `structureIso`, and the components of `pi.lift` are
  -- composites with the `r j`, by definition.
  exact h

/-- A modification `φ ⟶ ψ` between strong transformations into the pseudofunctor of chains, from
modifications `m j : φ ≫ proj r j ⟶ ψ ≫ proj r j` compatible with the `2`-cells `step r j`. -/
def homMk (m : ∀ j, φ ≫ proj.{u', v'} r j ⟶ ψ ≫ proj.{u', v'} r j)
    (w : ∀ j : Fin k, m j.castSucc ▷ r j ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoChain.step.{u', v'} r j).hom ≫
        (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoChain.step.{u', v'} r j).hom ≫ (α_ _ _ _).inv ≫ m j.succ ▷ r j) :
    φ ⟶ ψ :=
  isoInserter.homMk.{u', v'} (homMkForget m) (homMkForget_w m w)

/-- The composite of `homMk m w` with `proj r j` is `m j`. -/
@[simp]
lemma homMk_whiskerRight_proj (m : ∀ j, φ ≫ proj.{u', v'} r j ⟶ ψ ≫ proj.{u', v'} r j)
    (w : ∀ j : Fin k, m j.castSucc ▷ r j ≫ (α_ _ _ _).hom ≫ ψ ◁ (isoChain.step.{u', v'} r j).hom ≫
        (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoChain.step.{u', v'} r j).hom ≫ (α_ _ _ _).inv ≫ m j.succ ▷ r j)
    (j : Fin (k + 1)) : homMk m w ▷ proj.{u', v'} r j = m j := by
  ext X x
  have h := congrArg (fun m ↦ (m.as.app X).toNatTrans.app x j)
    (isoInserter.homMk_whiskerRight_forget.{u', v'} (homMkForget m) (homMkForget_w m w))
  -- The component at `x` of whiskering with `proj r j` is the `j`-th entry of that of whiskering
  -- with `forget`, by definition.
  exact h.trans (homMkForget_app m x j)

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- An isomorphism `φ ≅ ψ` between strong transformations into the pseudofunctor of chains, from
isomorphisms `e j : φ ≫ proj r j ≅ ψ ≫ proj r j` compatible with the `2`-cells `step r j`. -/
@[expose, simps]
def isoMk (e : ∀ j, φ ≫ proj.{u', v'} r j ≅ ψ ≫ proj.{u', v'} r j)
    (w : ∀ j : Fin k, (e j.castSucc).hom ▷ r j ≫ (α_ _ _ _).hom ≫
        ψ ◁ (isoChain.step.{u', v'} r j).hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ φ ◁ (isoChain.step.{u', v'} r j).hom ≫ (α_ _ _ _).inv ≫
        (e j.succ).hom ▷ r j) : φ ≅ ψ where
  hom := homMk (fun j ↦ (e j).hom) w
  inv := homMk (fun j ↦ (e j).inv) fun j ↦
    whiskerRight_inv_comp_eq_of_whiskerRight_hom_comp_eq _ _ _ (w j)
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

end homMk

end isoChain

end TauCeti.Stack
