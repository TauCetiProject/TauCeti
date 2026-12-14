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

For monoids we use Mathlib's `MonFunctorCategoryEquivalence.functorObj` and
`monTypeEquivalenceMon`. Evaluation is monoidal for the pointwise product, so
`Functor.mapGrp` and `GrpTypeEquivalenceGrp.functor` give degreewise groups via
`GrpTypeEquivalenceGrp.grpGroup`. The action on simplices is the action on maps
out of a representable (`Hom.mulAction`), transported along `SSet.yonedaEquiv`.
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
abbrev simplicialGroupOfGrpObj : SimplicialObject GrpCat.{u} where
  obj n := ((SSet.evaluation.obj n).mapGrp ⋙ GrpTypeEquivalenceGrp.functor).obj (Grp.mk G)
  map f := GrpTypeEquivalenceGrp.functor.map
    ((Functor.mapGrpNatTrans (SSet.evaluation.map f)).app (Grp.mk G))
  map_id n := by
    ext x
    exact congr_hom (G.map_id n) x
  map_comp f g := by
    ext x
    exact congr_hom (G.map_comp f g) x

/-- The group of simplices in a fixed degree of an internal group. -/
@[instance_reducible, expose]
def grpObjGroup (n : SimplexCategoryᵒᵖ) : Group (G.obj n) :=
  ((simplicialGroupOfGrpObj G).obj n).str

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
  change _ = yonedaEquiv (yonedaEquiv.symm (yonedaEquiv g) • yonedaEquiv.symm (yonedaEquiv x))
  simp

/-- Acting on simplices evaluates the internal action. -/
@[simp]
lemma modObjMulAction_smul {n : SimplexCategoryᵒᵖ} (g : M.obj n) (x : X.obj n) :
    g • x = γ[M,X].app n (g, x) := by
  obtain ⟨g, rfl⟩ := (yonedaEquiv (X := M) (n := n.unop)).surjective g
  obtain ⟨x, rfl⟩ := (yonedaEquiv (X := X) (n := n.unop)).surjective x
  rw [← yonedaEquiv_smul]
  rfl

/-- A simplicial operator reindexes both the acting monoid simplex and the simplex it acts on. -/
def modObjMap {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    MulActionHom (M.map f) (X.obj m) (X.obj n) where
  toFun := X.map f
  map_smul' g x := by
    obtain ⟨g, rfl⟩ := (yonedaEquiv (X := M) (n := m.unop)).surjective g
    obtain ⟨x, rfl⟩ := (yonedaEquiv (X := X) (n := m.unop)).surjective x
    rw [← yonedaEquiv_smul]
    refine (yonedaEquiv_naturality f.unop (g • x)).trans ?_
    rw [ModObj.comp_smul, yonedaEquiv_smul,
      ← yonedaEquiv_naturality, ← yonedaEquiv_naturality]
    -- Both sides use the same operator since f.unop.op is definitionally f.
    rfl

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
    obtain ⟨g, rfl⟩ := (yonedaEquiv (X := M) (n := n.unop)).surjective g
    obtain ⟨x, rfl⟩ := (yonedaEquiv (X := X) (n := n.unop)).surjective x
    rw [← yonedaEquiv_smul, ← yonedaEquiv_comp, ← yonedaEquiv_comp, id_eq, ← yonedaEquiv_smul]
    exact congrArg yonedaEquiv
      ((IsModHom.mulActionHom (M := M) p (stdSimplex.obj n.unop)).map_smul' g x)

/-- The underlying function of the equivariant map is the component at this degree. -/
@[simp]
lemma modObjApp_apply {X Y : SSet.{u}} [ModObj M X] [ModObj M Y]
    (p : X ⟶ Y) [IsModHom M p] (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    modObjApp M p n x = p.app n x := (rfl)

end SSet
