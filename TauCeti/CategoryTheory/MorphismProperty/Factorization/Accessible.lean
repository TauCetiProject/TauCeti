/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.Comma
import TauCeti.CategoryTheory.Comma.Arrow.Accessible

/-!
# Accessible functorial factorizations

A functorial factorization sends an arrow `f` to `i_f ≫ p_f`, and `lFun` and `rFun` are the
endofunctors `f ↦ i_f` and `f ↦ p_f` of the arrow category. On an accessible category both are
accessible when the middle-object functor `Z` is, because their composites with the domain and the
codomain functor are `Z` and one of these two functors.
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} [Category.{v} C] [IsAccessibleCategory.{w} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R) [F.Z.IsAccessible.{w}]

/-- On an accessible category, the first-factor endofunctor of a functorial factorization with
accessible middle-object functor is accessible. -/
theorem isAccessible_lFun : (lFun F).IsAccessible.{w} := by
  have : (lFun F ⋙ Arrow.leftFunc).IsAccessible.{w} := by
    rw [lFun_comp_leftFunc]
    infer_instance
  have : (lFun F ⋙ Arrow.rightFunc).IsAccessible.{w} := by
    rw [lFun_comp_rightFunc]
    infer_instance
  exact (lFun F).isAccessible_of_comp_leftFunc_of_comp_rightFunc

/-- On an accessible category, the second-factor endofunctor of a functorial factorization with
accessible middle-object functor is accessible. -/
theorem isAccessible_rFun : (rFun F).IsAccessible.{w} := by
  have : (rFun F ⋙ Arrow.leftFunc).IsAccessible.{w} := by
    rw [rFun_comp_leftFunc]
    infer_instance
  have : (rFun F ⋙ Arrow.rightFunc).IsAccessible.{w} := by
    rw [rFun_comp_rightFunc]
    infer_instance
  exact (rFun F).isAccessible_of_comp_leftFunc_of_comp_rightFunc

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
