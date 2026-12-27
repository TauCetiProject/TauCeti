/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import TauCeti.CategoryTheory.Action.Smooth.Basic
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Limits and colimits of smooth `G`-sets

The smooth `G`-sets `Action.SmoothSet G` are closed in `Action (Type u) G` under finite limits and,
when left and right multiplications of `G` are continuous, under all colimits that exist there. So
these limits and colimits are computed on underlying sets with the induced actions. An infinite
product of smooth `G`-sets is in general not smooth: its stabilizers are infinite intersections of
open subgroups.
-/

public section

universe u

open CategoryTheory Limits

namespace Action

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A limit of smooth `G`-sets over a finite category is smooth. -/
instance (J : Type*) [Category* J] [Finite J] : (isSmooth G).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p, hp⟩
    refine (isSmooth_iff X).2 fun x ↦ ?_
    have hlim := isLimitOfPreserves (forget (Type u) G) p.isLimit
    have h : (MulAction.stabilizer G x : Set G) =
        ⋂ j, (MulAction.stabilizer G ((p.π.app j).toMulActionHom x) : Set G) := by
      ext g
      simp only [Set.mem_iInter, SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← map_smul]
      exact ⟨fun hg j ↦ by rw [hg], fun hg ↦
        Concrete.isLimit_ext _ hlim _ _ fun j ↦ by
        have := hg j
        simp only [Hom.toMulActionHom_apply] at this
        exact this⟩
    rw [h]
    exact isOpen_iInter_of_finite fun j ↦ (isSmooth_iff _).1 (hp j) _

/-- Smooth `G`-sets are closed under finite limits. -/
instance : (isSmooth G).IsClosedUnderFiniteLimits where

/-- A colimit of smooth `G`-sets is smooth. -/
instance [SeparatelyContinuousMul G] (J : Type*) [Category* J] :
    (isSmooth G).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p, hp⟩
    have : (Action.forget (Type u) G).IsLeftAdjoint :=
      Functor.isLeftAdjoint_of_iso (functorCategoryEquivalenceCompEvaluation (Type u) G)
    refine (isSmooth_iff X).2 fun x ↦ ?_
    -- Every point of `X` is the image of a point `y` of some `p.diag.obj j`.
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (Action.forget (Type u) G) p.isColimit) x
    have hle := (p.ι.app j).toMulActionHom.stabilizer_le_of_apply_eq (x := y) rfl
    rw [Hom.toMulActionHom_apply] at hle
    exact Subgroup.isOpen_mono hle ((isSmooth_iff _).1 (hp j) y)

/-- Smooth `G`-sets are closed under finite colimits. -/
instance [SeparatelyContinuousMul G] : (isSmooth G).IsClosedUnderFiniteColimits where

end Action
