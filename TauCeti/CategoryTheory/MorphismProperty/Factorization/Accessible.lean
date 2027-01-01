/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Basic
public import TauCeti.CategoryTheory.MorphismProperty.Factorization
import TauCeti.CategoryTheory.Comma.Arrow.Accessible
import TauCeti.CategoryTheory.Comma.Arrow.StageColimits

/-!
# Accessible functorial factorizations

A functorial factorization sends an arrow `f` to `i_f ≫ p_f`, and `lFun` and `rFun` are the
endofunctors `f ↦ i_f` and `f ↦ p_f` of the arrow category. When the middle-object functor `Z` is
accessible, `rFun` is accessible, and `lFun` is accessible if the domain functor of the arrow
category is. The two cases differ because the codomain functor has a right adjoint, the functor
sending an object to its identity, and so preserves all colimits; the domain functor need not
preserve them.
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R) [F.Z.IsAccessible.{w}]

/-- The first-factor endofunctor of a functorial factorization with accessible middle-object
functor is accessible if the domain functor of the arrow category is accessible. -/
theorem isAccessible_lFun [(Arrow.leftFunc : Arrow C ⥤ C).IsAccessible.{w}] :
    (lFun F).IsAccessible.{w} := by
  have : (lFun F ⋙ Arrow.leftFunc).IsAccessible.{w} := by
    rw [lFun_comp_leftFunc]
    infer_instance
  have : (lFun F ⋙ Arrow.rightFunc).IsAccessible.{w} := by
    rw [lFun_comp_rightFunc]
    infer_instance
  exact (lFun F).isAccessible_of_comp_leftFunc_of_comp_rightFunc

/-- The second-factor endofunctor of a functorial factorization with accessible middle-object
functor is accessible. -/
theorem isAccessible_rFun : (rFun F).IsAccessible.{w} := by
  have : (rFun F ⋙ Arrow.leftFunc).IsAccessible.{w} := by
    rw [rFun_comp_leftFunc]
    infer_instance
  have : (rFun F ⋙ Arrow.rightFunc).IsAccessible.{w} := by
    rw [rFun_comp_rightFunc]
    have := TauCeti.rightFuncIdentityArrowAdjunction (I := C).isLeftAdjoint
    have := Cardinal.fact_isRegular_aleph0.{w}
    exact Arrow.rightFunc.isAccessible_of_isCardinalAccessible .aleph0
  exact (rFun F).isAccessible_of_comp_leftFunc_of_comp_rightFunc

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
