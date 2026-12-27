/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient
public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.AutomorphismGroupSpace.GroupSpace
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Stabilizer

/-!
# Automorphism groups of objects of stacks

* Every `T`-valued point `x` of a scheme has trivial automorphism group space, so `G_x` is `T`
  itself (`isAlgebraicSpace_and_isIso_toBase_ofScheme`), and the group algebraic space `G_x` is
  trivial (`isIso_toUnit_groupSpace_ofScheme`).
* For a group scheme `G` over `S` with its trivial action on `X`, the automorphism group sheaf of
  every point `x : T ⟶ X` of `[X/G]` has sections `V ⟶ G` over every `V ⟶ T`
  (`trivialActionEquiv`). For `X = S`, the automorphisms over `V ⟶ T` of the point of `[S/G]`
  given by `T ⟶ S` are the morphisms `V ⟶ G`. All `V` are used: for `G = μ_p` over a field of
  characteristic `p` the sheaf is nontrivial although `μ_p` has only one point over every field.
* For `G` acting on itself by translation, the points of `[G/G]` have no nontrivial automorphisms
  (`subsingleton_aut_regular`).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.AutomorphismGroupExample

open TauCeti.AlgebraicGeometry StackInGroupoids ModObj.actionQuotient

/-- The automorphism group space of a `T`-valued point `x` of a scheme `Y` is an algebraic space,
and its structure morphism to `T` is an isomorphism. -/
theorem isAlgebraicSpace_and_isIso_toBase_ofScheme {T Y : Scheme.{u}}
    (x : (ofScheme Y).toSchPseudofunctor.obj (.mk (op T))) :
    Spaces.IsAlgebraicSpace (automorphismGroupSpace (X := ofScheme Y) x).obj ∧
      IsIso (automorphismGroupSpace.toBase (X := ofScheme Y) x) :=
  have : IsIso (automorphismGroupSpace.toBase (X := ofScheme Y) x) :=
    automorphismGroupSpace.isIso_toBase_ofSheaf (Scheme.fppfTopology.yoneda.obj Y) x
  ⟨(Spaces.IsAlgebraicSpace.yoneda_obj T).of_iso ((sheafToPresheaf _ _).mapIso
    (asIso (automorphismGroupSpace.toBase (X := ofScheme Y) x))).symm, this⟩

/-- The group algebraic space of automorphisms of a `T`-valued point `x` of a scheme `Y` is the
trivial one. -/
theorem isIso_toUnit_groupSpace_ofScheme {T Y : Scheme.{u}}
    (x : (ofScheme Y).toSchPseudofunctor.obj (.mk (op T))) :
    IsIso (SemiCartesianMonoidalCategory.toUnit (automorphismGroupSpace.groupSpace
      (X := ofScheme Y) x (IsAlgebraicStack.ofScheme Y).diagonal).obj) :=
  (automorphismGroupSpace.isIso_toUnit_groupSpace_iff (X := ofScheme Y) x _).2
    (isAlgebraicSpace_and_isIso_toBase_ofScheme x).2

variable {S : Scheme.{u}} (G X : Over S) [GrpObj G] {T V : Over S}

section Trivial

attribute [local instance] ModObj.trivialAction

/-- For the trivial action of `G` on `X`, the automorphism group sheaf of the point of `[X/G]`
given by `x : T ⟶ X` has sections `V ⟶ G` over `f : V ⟶ T`. -/
def trivialActionEquiv (x : T ⟶ X) (f : V ⟶ T) :
    ((Over.actionQuotient G X).automorphismPresheaf
        (point (Scheme.fppfTopology.over S) (G := G) x)).obj (op (Over.mk f)) ≃* (V ⟶ G) :=
  (automorphismPresheafObjMulEquivStabilizer (Scheme.fppfTopology.over S) x f).trans
    ((MulEquiv.subgroupCongr (eq_top_iff.2 fun g _ ↦
      show g • (f ≫ x) = f ≫ x by
        rw [Hom.smul_def]
        exact CartesianMonoidalCategory.lift_snd _ _)).trans Subgroup.topEquiv)

end Trivial

attribute [local instance] ModObj.regular in
/-- For the action of `G` on itself by translation, the points of `[G/G]` have only the trivial
automorphism over every `V ⟶ T`. -/
theorem subsingleton_aut_regular (x : T ⟶ G) (f : V ⟶ T) :
    Subsingleton (((Over.actionQuotient G G).automorphismPresheaf
      (point (Scheme.fppfTopology.over S) (G := G) x)).obj (op (Over.mk f))) := by
  have h (g : MulAction.stabilizer (V ⟶ G) (f ≫ x)) : g = 1 := by
    have hg : (g : V ⟶ G) • (f ≫ x) = f ≫ x := g.property
    rw [TauCeti.ModObj.regular_smul_eq_mul, mul_eq_right] at hg
    exact Subtype.ext hg
  exact ⟨fun a b ↦
    (automorphismPresheafObjMulEquivStabilizer (Scheme.fppfTopology.over S) x f).injective
      ((h _).trans (h _).symm)⟩

end TauCeti.AutomorphismGroupExample
