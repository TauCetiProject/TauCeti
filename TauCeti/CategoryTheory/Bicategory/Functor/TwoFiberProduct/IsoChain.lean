/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.IsoInserter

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
* `TauCeti.Stack.isoChain.exists_map_proj_eq_iff`: which families of morphisms come from a morphism
  of chains.
* `TauCeti.Stack.isoChain.isEquivalence_proj_app`: chains of length zero are objects of `M`.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack

universe u' v' v u

variable {C : Type u} [Category.{v} C] {k : ℕ}
  {M : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
  {R : Fin k → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} (r : ∀ j, M ⟶ R j)

/-- The pseudofunctor of **chains** `x₀, …, x_k` of objects of `M` with isomorphisms
`r j (x_j) ≅ r j (x_{j + 1})`. It abbreviates the iso-inserter of the two morphisms
`(x_j)_j ↦ (r j (x_j))_j` and `(x_j)_j ↦ (r j (x_{j + 1}))_j`, so that it is a stack, or fibred in
groupoids, whenever instance search finds this for `M` and the `R j`. -/
abbrev isoChain : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'} :=
  isoInserter.{u', v'} (F := pi.{0} fun _ : Fin (k + 1) ↦ M) (H := pi.{0} R)
    (pi.lift.{0} fun j ↦ pi.π _ j.castSucc ≫ r j) (pi.lift.{0} fun j ↦ pi.π _ j.succ ≫ r j)

namespace isoChain

/-- The `j`-th object of a chain, as a morphism `isoChain r ⟶ M`. -/
abbrev proj (j : Fin (k + 1)) : isoChain.{u', v'} r ⟶ M :=
  isoInserter.forget.{u', v'} _ _ ≫ pi.π.{0} (fun _ : Fin (k + 1) ↦ M) j

/-- The universal `2`-cell between the images of the `j`-th and the `j + 1`-st object. -/
def step (j : Fin k) : proj.{u', v'} r j.castSucc ≫ r j ≅ proj.{u', v'} r j.succ ≫ r j :=
  let P := pi.{0} fun _ : Fin (k + 1) ↦ M
  let α : P ⟶ pi.{0} R := pi.lift.{0} fun j ↦ pi.π _ j.castSucc ≫ r j
  let β : P ⟶ pi.{0} R := pi.lift.{0} fun j ↦ pi.π _ j.succ ≫ r j
  let p : isoChain.{u', v'} r ⟶ P := isoInserter.forget.{u', v'} α β
  let e : α ≫ pi.π.{0} R j ≅ pi.π _ j.castSucc ≫ r j := pi.liftCompπ.{0} _ j
  let e' : β ≫ pi.π.{0} R j ≅ pi.π _ j.succ ≫ r j := pi.liftCompπ.{0} _ j
  α_ p _ (r j) ≪≫ whiskerLeftIso p e.symm ≪≫ (α_ p α _).symm ≪≫
    whiskerRightIso (isoInserter.iso.{u', v'} α β) (pi.π.{0} R j) ≪≫ α_ p β _ ≪≫
    whiskerLeftIso p e' ≪≫ (α_ p _ (r j)).symm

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
  -- `change` evaluates the associators and the components of `pi.liftCompπ`, which are identities,
  -- down to the component of the universal `2`-cell of the iso-inserter.
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ ((isoInserter.iso _ _).hom.as.app X).toNatTrans.app x j ≫
    𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  rw [isoInserter.iso_hom_as_app_toNatTrans_app]
  simp only [Category.id_comp]
  exact Category.comp_id _

/-- The components of the inverses of the universal `2`-cells are the inverses of the isomorphisms
of the chain. -/
@[simp]
lemma step_inv_as_app_toNatTrans_app (x : (isoChain.{u', v'} r).obj X) (j : Fin k) :
    ((isoChain.step.{u', v'} r j).inv.as.app X).toNatTrans.app x = (stepIso x j).inv := by
  -- As for `step_hom_as_app_toNatTrans_app`, with the composite in the inverse order.
  change ((((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ ((isoInserter.iso _ _).inv.as.app X).toNatTrans.app x j) ≫
    𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) = _
  rw [isoInserter.iso_inv_as_app_toNatTrans_app]
  simp only [Category.comp_id]
  exact Category.id_comp _

-- The body is exposed because the statement of `stepIso_mk` compares isomorphisms whose sources
-- and targets involve the objects of `mk x φ`.
/-- The chain given by objects `x_j` of `M` and isomorphisms `r j (x_j) ≅ r j (x_{j + 1})`. -/
@[expose]
def mk (x : Fin (k + 1) → M.obj X)
    (φ : ∀ j, ((r j).app X).toFunctor.obj (x j.castSucc) ≅ ((r j).app X).toFunctor.obj (x j.succ)) :
    (isoChain.{u', v'} r).obj X :=
  isoInserter.mk.{u', v'} (F := pi.{0} fun _ : Fin (k + 1) ↦ M) (H := pi.{0} R) x (Pi.isoMk φ)

-- Not a `simp` lemma: `simp` first rewrites `proj`, which abbreviates a composite of projections.
/-- The `j`-th object of `mk x φ` is `x j`. -/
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
lemma hom_ext {x y : (isoChain.{u', v'} r).obj X} {f g : x ⟶ y}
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
  -- As in `hom_ext`, both sides of `h` are the families of the two sides here, by definition.
  have h := isoInserter.exists_map_forget_eq_iff.{u', v'} (k := x) (l := y) a
  exact ⟨fun ⟨f, hf⟩ ↦ congrFun (h.mp ⟨f, funext hf⟩),
    fun H ↦ (h.mpr (funext H)).imp fun f hf ↦ congrFun hf⟩

/-- A chain of length zero is a single object of `M`. -/
instance isEquivalence_proj_app
    {R : Fin 0 → Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}
    (r : ∀ j, M ⟶ R j) (j : Fin 1) : ((proj.{u', v'} r j).app X).toFunctor.IsEquivalence where
  faithful := ⟨fun {x y} f g h ↦ hom_ext fun i ↦ by
    rwa [show i = j from Subsingleton.elim (α := Fin 1) i j]⟩
  full := ⟨fun {x y} a ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 j
    obtain ⟨f, hf⟩ := (exists_map_proj_eq_iff (x := x) (y := y)
      fun i ↦ Fin.cases a (fun i ↦ i.elim0) i).mpr fun i ↦ i.elim0
    exact ⟨f, hf 0⟩⟩
  essSurj := ⟨fun x ↦ ⟨mk (fun _ ↦ x) fun i ↦ i.elim0, ⟨eqToIso (proj_app_obj_mk _ _ j)⟩⟩⟩

end isoChain

end TauCeti.Stack
