/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Internal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp

/-!
# Degreewise algebra of internal simplicial monoids, groups and actions

Internal simplicial monoids, groups and actions give ordinary monoids, groups and
actions in every degree. The simplicial group `simplicialGroupOfGrpObj` has the
original underlying simplicial set, so Moore's theorem applies to it.
The maps `modObjMap` and `modObjApp` express equivariance under simplicial operators
and morphisms of internal actions.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj ConcreteCategory
open CategoryTheory.Monoidal.MonFunctorCategoryEquivalence

universe u

namespace SSet

variable (M : SSet.{u}) [MonObj M]

/-- The monoid of simplices in a fixed degree of an internal monoid. -/
@[instance_reducible, expose]
def monObjMonoid (n : SimplexCategoryᵒᵖ) : Monoid (M.obj n) :=
  ((functorObj M ⋙ monTypeEquivalenceMon.functor).obj n).str

attribute [local instance] monObjMonoid

/-- The unit simplex is the value of the internal unit. -/
@[simp]
lemma monObjMonoid_one (n : SimplexCategoryᵒᵖ) :
    (1 : M.obj n) = η[M].app n PUnit.unit := rfl

/-- Multiplication of simplices evaluates internal multiplication. -/
@[simp]
lemma monObjMonoid_mul {n : SimplexCategoryᵒᵖ} (x y : M.obj n) :
    x * y = μ[M].app n (x, y) := rfl

/-- Evaluation preserves the pointwise unit and product by identity maps. -/
local instance evaluationMonoidal (n : SimplexCategoryᵒᵖ) :
    (SSet.evaluation.{u}.obj n).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := by intros; rfl
      μIso_hom_natural_right := by intros; rfl
      associativity := by intros; rfl
      left_unitality := by intros; rfl
      right_unitality := by intros; rfl }

variable (G : SSet.{u}) [GrpObj G]

/-- Bundle the degreewise groups of an internal group as a simplicial group.
The underlying simplicial set is unchanged. -/
@[expose]
def simplicialGroupOfGrpObj : SimplicialObject GrpCat.{u} where
  obj n := ((SSet.evaluation.obj n).mapGrp ⋙ GrpTypeEquivalenceGrp.functor).obj (Grp.mk G)
  map f := GrpTypeEquivalenceGrp.functor.map
    ((Functor.mapGrpNatTrans (SSet.evaluation.map f)).app (Grp.mk G))
  map_id n := by
    ext x
    exact congr_hom (G.map_id n) x
  map_comp f g := by
    ext x
    exact congr_hom (G.map_comp f g) x

/-- Bundling the groups leaves the underlying sets of simplices unchanged. -/
@[simp]
lemma simplicialGroupOfGrpObj_obj (n : SimplexCategoryᵒᵖ) :
    ((simplicialGroupOfGrpObj G).obj n : Type u) = G.obj n := by rfl

/-- The group of simplices in a fixed degree of an internal group. -/
@[instance_reducible, expose]
def grpObjGroup (n : SimplexCategoryᵒᵖ) : Group (G.obj n) :=
  (((SSet.evaluation.obj n).mapGrp ⋙ GrpTypeEquivalenceGrp.functor).obj (Grp.mk G)).str

attribute [local instance] grpObjGroup

/-- Inversion of simplices evaluates the internal inverse. -/
@[simp]
lemma grpObjGroup_inv {n : SimplexCategoryᵒᵖ} (x : G.obj n) :
    x⁻¹ = ι[G].app n x := rfl

/-- Reindexing the degreewise group is the given simplicial operator. -/
@[simp]
lemma simplicialGroupOfGrpObj_map_apply {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : G.obj m) :
    dsimp% (simplicialGroupOfGrpObj G).map f x = G.map f x := rfl

/-- The passage to degreewise groups gives the original simplicial set after forgetting. -/
theorem simplicialGroupOfGrpObj_comp_forget :
    simplicialGroupOfGrpObj G ⋙ forget GrpCat = G := rfl

variable (X : SSet.{u}) [ModObj M X]

/-- Every internal action gives a degreewise action of monoids on sets. -/
@[instance_reducible, expose]
def modObjMulAction (n : SimplexCategoryᵒᵖ) : MulAction (M.obj n) (X.obj n) :=
  let e : (stdSimplex.obj n.unop ⟶ M) ≃* M.obj n :=
    { yonedaEquiv with map_mul' := fun _ _ ↦ rfl }
  letI := MulAction.compHom (stdSimplex.obj n.unop ⟶ X) e.symm.toMonoidHom
  Equiv.mulAction (M.obj n) (yonedaEquiv (X := X) (n := n.unop)).symm

attribute [local instance] modObjMulAction

/-- Yoneda identifies the action on maps out of a simplex with the degreewise action. -/
lemma yonedaEquiv_smul {n : SimplexCategory} (g : stdSimplex.obj n ⟶ M)
    (x : stdSimplex.obj n ⟶ X) :
    yonedaEquiv (g • x) = yonedaEquiv g • yonedaEquiv x := by
  -- The transported action is defined by the inverse Yoneda bijection on both inputs.
  change _ = yonedaEquiv (yonedaEquiv.symm (yonedaEquiv g) • yonedaEquiv.symm (yonedaEquiv x))
  simp

/-- Evaluating the action on maps at the identity simplex computes the internal action. -/
lemma yonedaEquiv_smul_eq_app {n : SimplexCategory} (g : stdSimplex.obj n ⟶ M)
    (x : stdSimplex.obj n ⟶ X) :
    yonedaEquiv (g • x) = γ[M,X].app _ (yonedaEquiv g, yonedaEquiv x) := by
  -- The action on maps pairs the two maps and composes with the action morphism.
  rfl

/-- Acting on simplices evaluates the internal action. -/
@[simp]
lemma modObjMulAction_smul {n : SimplexCategoryᵒᵖ} (g : M.obj n) (x : X.obj n) :
    g • x = γ[M,X].app n (g, x) := by
  obtain ⟨g, rfl⟩ := (yonedaEquiv (X := M) (n := n.unop)).surjective g
  obtain ⟨x, rfl⟩ := (yonedaEquiv (X := X) (n := n.unop)).surjective x
  rw [← yonedaEquiv_smul, yonedaEquiv_smul_eq_app]

/-- A simplicial operator reindexes both the acting monoid simplex and the simplex it acts on. -/
def modObjMap {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    MulActionHom (M.map f) (X.obj m) (X.obj n) where
  toFun := X.map f
  map_smul' g x := by
    rw [modObjMulAction_smul, modObjMulAction_smul]
    exact congrArg (fun h : (M ⊗ X).obj m ⟶ X.obj n ↦ h (g, x))
      (γ[M,X].naturality f).symm

/-- The underlying function of the reindexing map is the simplicial operator. -/
@[simp]
lemma modObjMap_apply {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : X.obj m) :
    modObjMap M X f x = X.map f x := (rfl)

/-- A morphism of internal actions induces a morphism of ordinary actions in each degree. -/
def modObjApp {X Y : SSet.{u}} [ModObj M X] [ModObj M Y]
    (p : X ⟶ Y) [IsModHom M p] (n : SimplexCategoryᵒᵖ) :
    MulActionHom (@id (M.obj n)) (X.obj n) (Y.obj n) where
  toFun := p.app n
  map_smul' g x := by
    rw [modObjMulAction_smul, modObjMulAction_smul]
    exact congrArg (fun h : M ⊗ X ⟶ Y ↦ h.app n (g, x))
      (IsModHom.smul_hom (A := M) (f := p))

/-- The underlying function of the equivariant map is the component at this degree. -/
@[simp]
lemma modObjApp_apply {X Y : SSet.{u}} [ModObj M X] [ModObj M Y]
    (p : X ⟶ Y) [IsModHom M p] (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    modObjApp M p n x = p.app n x := (rfl)

open Simplicial

/-- Surjectivity in positive degrees implies surjectivity in every degree. -/
lemma surjective_app_of_surjective_succ {A B : SSet.{u}} (p : A ⟶ B)
    (hs : ∀ n : ℕ, Function.Surjective (p.app (Opposite.op ⦋n + 1⦌)))
    (n : SimplexCategoryᵒᵖ) : Function.Surjective (p.app n) := by
  intro y
  obtain ⟨x, hx⟩ := hs n.unop.len (B.σ 0 y)
  refine ⟨A.δ (Fin.castSucc (0 : Fin (n.unop.len + 1))) x, ?_⟩
  exact (p.naturality_apply _ x).trans
    ((congrArg (B.δ (Fin.castSucc (0 : Fin (n.unop.len + 1)))) hx).trans
      (SSet.δ_comp_σ_self_apply 0 y))

variable {G} {H : SSet.{u}} [MonObj H] (p : G ⟶ H) [IsMonHom p]

/-- A quotient of a simplicial group in simplicial monoids is degreewise a group.
Its inverse acts by inversion in each degree. -/
@[instance_reducible, expose]
def grpObjOfSurjective
    (hs : ∀ n : ℕ, Function.Surjective (p.app (Opposite.op ⦋n + 1⦌))) :
    GrpObj H := by
  let φ : Mon.mk G ⟶ Mon.mk H := Mon.Hom.mk p
  letI (n : SimplexCategoryᵒᵖ) : Group (H.obj n) := groupOfIsUnit fun y ↦ by
    obtain ⟨x, rfl⟩ := surjective_app_of_surjective_succ p hs n y
    exact IsUnit.map (monTypeEquivalenceMon.functor.map ((functor.map φ).app n)).hom
      (Group.isUnit x)
  exact
    { inv :=
        { app n := ↾fun x ↦ x⁻¹
          naturality m n f := by
            ext x
            let φ : H.obj m →* H.obj n :=
              ((functorObj H ⋙ monTypeEquivalenceMon.functor).map f).hom
            exact (map_inv φ x).symm }
      left_inv := by
        ext n x
        exact inv_mul_cancel x
      right_inv := by
        ext n x
        exact mul_inv_cancel x }

/-- The inverse on the quotient is the group inverse in each degree. -/
lemma grpObjOfSurjective_inv_app
    (hs : ∀ n : ℕ, Function.Surjective (p.app (Opposite.op ⦋n + 1⦌)))
    (n : SimplexCategoryᵒᵖ) (x : H.obj n) :
    letI := grpObjOfSurjective p hs
    ι[H].app n x = x⁻¹ := by
  let := grpObjOfSurjective p hs
  exact (grpObjGroup_inv H x).symm

end SSet
