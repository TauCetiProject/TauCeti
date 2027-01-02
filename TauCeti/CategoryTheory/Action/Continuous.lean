/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Limits of objects with a continuous action

Let `V` be a category with a forgetful functor to topological spaces that preserves limits of
shape `J`. A limit of shape `J` of objects of `V` with a continuous action of a topological monoid
`G`, formed in `Action V G`, has a continuous action. So `ContAction V G` has the limits of shape
`J` that `V` has, and the inclusion into `Action V G` creates them.

## Main results

* `Action.isClosedUnderLimitsOfShape_isContinuous`: if `V` has limits of shape `J` and
  `forget₂ V TopCat` preserves them, the objects of `Action V G` with a continuous action are
  closed under limits of shape `J`.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace Action

/-- If `V` has limits of shape `J` and `forget₂ V TopCat` preserves them, then the objects of
`Action V G` with a continuous action are closed under limits of shape `J`. -/
instance isClosedUnderLimitsOfShape_isContinuous (V : Type*) [Category* V] {FV : V → V → Type*}
    {CV : V → Type*} [∀ X Y, FunLike (FV X Y) (CV X) (CV Y)] [ConcreteCategory V FV]
    [HasForget₂ V TopCat] (G : Type*) [Monoid G] [TopologicalSpace G] (J : Type*) [Category* J]
    [HasLimitsOfShape J V] [PreservesLimitsOfShape J (forget₂ V TopCat)] :
    (isContinuous V G).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    have ht := TopCat.induced_of_isLimit _
      (isLimitOfPreserves (Action.forget V G ⋙ forget₂ V TopCat) h.isLimit)
    refine ⟨continuous_iff_coinduced_le.2 (le_of_le_of_eq (le_iInf fun j ↦ ?_) ht.symm)⟩
    refine continuous_iff_coinduced_le.1 (continuous_induced_rng.2 ?_)
    have := h.prop_diag_obj j
    let p := (forget₂ (Action V G) TopCat).map (h.π.app j)
    have hp (a : G × (forget₂ (Action V G) TopCat).obj X) : p (a.1 • a.2) = a.1 • p a.2 := by
      have := congrArg (forget₂ V TopCat).map ((h.π.app j).comm a.1)
      rw [Functor.map_comp, Functor.map_comp] at this
      exact ConcreteCategory.congr_hom this a.2
    have hc : Continuous fun a : G × (forget₂ (Action V G) TopCat).obj X ↦ a.1 • p a.2 :=
      continuous_fst.smul (p.hom.continuous.comp continuous_snd)
    exact hc.congr fun a ↦ (hp a).symm

end Action
