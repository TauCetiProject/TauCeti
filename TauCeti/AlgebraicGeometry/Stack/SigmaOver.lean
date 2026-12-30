/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.CategoryTheory.Sites.Descent.SigmaOver

/-!
# Extending a stack over a scheme to all schemes

A groupoid-valued fppf stack on the big site of `S` gives a stack on all schemes with a
projection to `S`. We use `Pseudofunctor.sigmaOver` and the subcanonicity of the fppf topology.
-/

public section

universe u

open CategoryTheory Opposite AlgebraicGeometry Bicategory

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
  [∀ T, IsGroupoid (F.obj T)] [F.IsStack (Scheme.fppfTopology.over S)]

/-- The stack of pairs of a map `a : T ⟶ S` and an object of `F` over `a`. -/
-- Expose the fibres so that the projection can use the dependent sum description.
@[expose]
noncomputable def sigmaOver : StackInGroupoids.{u} where
  toSchPseudofunctor := Pseudofunctor.sigmaOver F
  isGroupoid _ := inferInstanceAs (IsGroupoid (Pseudofunctor.sigmaOver.Obj _ _))
  isStack := Pseudofunctor.isStack_sigmaOver.{u, u + 1} _
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- The pseudofunctor of the extended stack is the dependent sum over maps to `S`. -/
@[simp]
lemma sigmaOver_toSchPseudofunctor :
    (sigmaOver F).toSchPseudofunctor = Pseudofunctor.sigmaOver F :=
  (rfl)

namespace sigmaOver

/-- The structure morphism of the extended stack to `S`. -/
noncomputable def toBase : (sigmaOver F).Hom (ofScheme S) :=
  -- The source and target agree by sigmaOver_toSchPseudofunctor and
  -- ofScheme_toSchPseudofunctor, both definitional equalities.
  Pseudofunctor.sigmaOver.fst.{u + 1} F

/-- The structure morphism is the first projection of the dependent sum. -/
lemma toBase_def : toBase F = Pseudofunctor.sigmaOver.fst.{u + 1} F :=
  (rfl)

/-- The projection of a pair over `T` recovers the map `T ⟶ S`. -/
@[simp]
lemma objEquiv_toBase_app_toFunctor_obj {T : Scheme.{u}}
    (x : (sigmaOver F).toSchPseudofunctor.obj (.mk (op T))) :
    ofScheme.objEquiv S T (((toBase F).app (.mk (op T))).toFunctor.obj x) =
      Pseudofunctor.sigmaOver.Obj.base x := by
  rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv, toBase_def]
  -- As in toBase, both pseudofunctors agree by definition.
  exact Pseudofunctor.sigmaOver.objEquiv_fst_app_toFunctor_obj _ x

end sigmaOver

end TauCeti.AlgebraicGeometry.StackInGroupoids
