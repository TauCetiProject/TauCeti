/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Fibration

/-!
# Internal simplicial groups and their degreewise groups

Evaluate internal monoids, groups and actions on simplicial sets at a simplex.
This connects internal group objects and their morphisms to Moore's theorem and
the Kan fibration criterion for degreewise surjective morphisms.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj ConcreteCategory HomotopicalAlgebra Simplicial
open SSet.modelCategoryQuillen

universe u

namespace SSet

variable (M : SSet.{u}) [MonObj M]

/-- The monoid of simplices in a fixed degree of an internal monoid. -/
@[instance_reducible, expose]
def monObjMonoid (n : SimplexCategoryᵒᵖ) : Monoid (M.obj n) where
  one := η[M].app n PUnit.unit
  mul x y := μ[M].app n (x, y)
  one_mul x := by
    have h := congr_hom (NatTrans.congr_app (MonObj.one_mul M) n)
    exact h (PUnit.unit, x)
  mul_one x := by
    have h := congr_hom (NatTrans.congr_app (MonObj.mul_one M) n)
    exact h (x, PUnit.unit)
  mul_assoc x y z := by
    have h := congr_hom (NatTrans.congr_app (MonObj.mul_assoc M) n)
    exact h ((x, y), z)

attribute [local instance] monObjMonoid

/-- All simplicial operators of an internal monoid are monoid homomorphisms. -/
abbrev monObjMap {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) : M.obj m →* M.obj n where
  toFun := M.map f
  map_one' := (η[M].naturality_apply f PUnit.unit).symm
  map_mul' x y := by
    have h := μ[M].naturality_apply f
    exact (h (x, y)).symm

/-- A morphism of internal monoids is multiplicative in each degree. -/
abbrev monObjApp {M N : SSet.{u}} [MonObj M] [MonObj N] (p : M ⟶ N) [IsMonHom p]
    (n : SimplexCategoryᵒᵖ) : M.obj n →* N.obj n where
  toFun := p.app n
  map_one' := congr_hom (NatTrans.congr_app (IsMonHom.one_hom p) n) PUnit.unit
  map_mul' x y := by
    have h := congr_hom (NatTrans.congr_app (IsMonHom.mul_hom p) n)
    exact h (x, y)

variable (G : SSet.{u}) [GrpObj G]

/-- The group of simplices in a fixed degree of an internal group. -/
@[instance_reducible, expose]
def grpObjGroup (n : SimplexCategoryᵒᵖ) : Group (G.obj n) where
  toMonoid := monObjMonoid G n
  inv := ι[G].app n
  inv_mul_cancel x := congr_hom (NatTrans.congr_app (GrpObj.left_inv G) n) x

attribute [local instance] grpObjGroup

/-- Internal group objects in simplicial sets are Kan complexes. -/
theorem kanComplex_of_grpObj : G.KanComplex :=
  kanComplex_of_group (X := G) fun _ _ f x y ↦ map_mul (monObjMap G f) x y

/-- A morphism of internal simplicial groups surjective in positive degrees is a Kan fibration. -/
theorem fibration_of_grpObj_of_surjective {G H : SSet.{u}} [GrpObj G] [GrpObj H]
    (p : G ⟶ H) [IsMonHom p]
    (hs : ∀ n : ℕ, Function.Surjective (p.app (Opposite.op ⦋n + 1⦌))) : Fibration p :=
  p.fibration_of_group_of_surjective (fun _ _ f x y ↦ map_mul (monObjMap G f) x y)
    (fun n x y ↦ map_mul (monObjApp p n) x y) hs

/-- Bundle the degreewise groups of an internal group as a simplicial group.
The underlying simplicial set is unchanged. -/
abbrev simplicialGroupOfGrpObj : SimplicialObject GrpCat.{u} where
  obj n := GrpCat.of (G.obj n)
  map f := GrpCat.ofHom (monObjMap G f)
  map_id n := by
    ext x
    exact congr_hom (G.map_id n) x
  map_comp f g := by
    ext x
    exact congr_hom (G.map_comp f g) x

/-- The passage to degreewise groups gives the original simplicial set after forgetting. -/
theorem simplicialGroupOfGrpObj_comp_forget :
    simplicialGroupOfGrpObj G ⋙ forget GrpCat = G := rfl

variable (X : SSet.{u}) [ModObj M X]

/-- Every internal action gives a degreewise action of monoids on sets. -/
@[instance_reducible, expose]
def modObjMulAction (n : SimplexCategoryᵒᵖ) : MulAction (M.obj n) (X.obj n) where
  smul g x := γ[M,X].app n (g, x)
  one_smul x := by
    have h := congr_hom (NatTrans.congr_app (ModObj.one_smul_self M X) n)
    exact h (PUnit.unit, x)
  mul_smul g k x := by
    have h := congr_hom (NatTrans.congr_app (ModObj.mul_smul_self M X) n)
    exact h ((g, k), x)

attribute [local instance] modObjMulAction

/-- Reindexing an action on simplices reindexes both the group element and the argument.
In particular this describes the faces and degeneracies of translates. -/
abbrev modObjMap {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    MulActionHom (M.map f) (X.obj m) (X.obj n) where
  toFun := X.map f
  map_smul' g x := by
    have h := γ[M,X].naturality_apply f
    exact (h (g, x)).symm

/-- A morphism of internal actions induces a morphism of ordinary actions in each degree. -/
abbrev modObjApp {X Y : SSet.{u}} [ModObj M X] [ModObj M Y]
    (p : X ⟶ Y) [IsModHom M p] (n : SimplexCategoryᵒᵖ) :
    MulActionHom (@id (M.obj n)) (X.obj n) (Y.obj n) where
  toFun := p.app n
  map_smul' g x := by
    have h := congr_hom (NatTrans.congr_app (IsModHom.smul_hom (A := M) (f := p)) n)
    exact h (g, x)

end SSet
