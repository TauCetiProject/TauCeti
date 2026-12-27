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
* `TauCeti.Stack.isoChain.lift`: the morphism into the pseudofunctor of chains given by morphisms
  `a j : K ⟶ M` and `e j : a j ≫ r j ≅ a (j + 1) ≫ r j`.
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

section lift

variable (r) (a : Fin (k + 1) → (K ⟶ M)) (e : ∀ j : Fin k, a j.castSucc ≫ r j ≅ a j.succ ≫ r j)

/-- The `2`-cell between the two morphisms `K ⟶ ∏ j, R j` given by the `e j`. -/
private def liftIso :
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

/-- The morphism into the pseudofunctor of chains given by morphisms `a j : K ⟶ M` and invertible
`2`-cells `a j ≫ r j ≅ a (j + 1) ≫ r j`. -/
def lift : K ⟶ isoChain.{u', v'} r :=
  isoInserter.lift.{u', v'} _ _ (pi.lift.{0} a) (liftIso r a e)

/-- The `j`-th object of `lift r a e` is `a j`. -/
def liftCompProj (j : Fin (k + 1)) : lift r a e ≫ proj.{u', v'} r j ≅ a j :=
  let p : isoChain.{u', v'} r ⟶ pi.{0} fun _ : Fin (k + 1) ↦ M := isoInserter.forget.{u', v'} _ _
  let c : lift r a e ≫ p ≅ pi.lift.{0} a := isoInserter.liftCompForget _ _ _ _
  (α_ (lift r a e) p (pi.π.{0} _ j)).symm ≪≫ whiskerRightIso c _ ≪≫ pi.liftCompπ.{0} a j

/-- The isomorphisms of the image of `x` under `lift r a e` are the components of the `e j`. -/
private lemma stepIso_lift_app_obj_hom (X : LocallyDiscrete Cᵒᵖ) (x : K.obj X) (j : Fin k) :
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

/-- The universal `2`-cells pull back along `lift r a e` to the `e j`. -/
lemma whiskerLeft_lift_step_hom (j : Fin k) :
    lift r a e ◁ (isoChain.step.{u', v'} r j).hom =
      (α_ _ _ _).inv ≫ (liftCompProj r a e j.castSucc).hom ▷ r j ≫ (e j).hom ≫
        (liftCompProj r a e j.succ).inv ▷ r j ≫ (α_ _ _ _).hom := by
  ext X x
  -- As for `isoInserter.whiskerLeft_lift_iso_hom`, `change` states both sides with their components
  -- evaluated: those of `liftCompProj` and of the associators are identities by definition.
  change _ =
    𝟙 _ ≫ ((r j).app X).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ ((e j).hom.as.app X).toNatTrans.app x ≫
      ((r j).app X).toFunctor.map ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _
  rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  change ((isoChain.step.{u', v'} r j).hom.as.app X).toNatTrans.app _ = _
  rw [step_hom_as_app_toNatTrans_app]
  simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
  -- As in `stepIso_lift_app_obj_hom`, for the remaining identities.
  exact (stepIso_lift_app_obj_hom r a e X x j).trans
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm
end lift

end isoChain

end TauCeti.Stack
