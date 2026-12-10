/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import TauCeti.Analysis.Holder.OpenSet.Closure
public import TauCeti.Analysis.Holder.OpenSet.Frontier

/-!
# The boundary trace as the continuous extension to the frontier

On a convex open set, two bounded `C^{k+1,α}` functions with Banach values have the same
class modulo functions vanishing on the frontier precisely when their continuous extensions
agree pointwise on the frontier.
-/

public section

open Filter Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ} {α : ℝ≥0} {Ω : Opens E} (hΩ : Convex ℝ (Ω : Set E))

include hΩ in
/-- The subspace of functions vanishing on the frontier is the kernel of restricting the
continuous closure extension to the frontier. -/
theorem mem_vanishingOnFrontierSubmodule_iff_closureExtend_eq_zero
    {f : CkHolderSpaceOn (k + 1) α Ω F} :
    f ∈ vanishingOnFrontierSubmodule (k + 1) α Ω F ↔
      ∀ x ∈ frontier (Ω : Set E), f.closureExtend x = 0 := by
  rw [mem_vanishingOnFrontierSubmodule_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hxc := frontier_subset_closure hx
  have := mem_closure_iff_nhdsWithin_neBot.mp hxc
  have h := f.tendsto_closureExtend hΩ hxc
  exact ⟨tendsto_nhds_unique h, fun he ↦ he ▸ h⟩

include hΩ in
/-- Equality in the quotient trace space agrees with pointwise equality of the continuous
extensions on the boundary of the domain. -/
theorem mkQL_eq_iff_eqOn_closureExtend_frontier (f g : CkHolderSpaceOn (k + 1) α Ω F) :
    (vanishingOnFrontierSubmodule (k + 1) α Ω F).mkQL f =
      (vanishingOnFrontierSubmodule (k + 1) α Ω F).mkQL g ↔
        EqOn f.closureExtend g.closureExtend (frontier (Ω : Set E)) := by
  refine (Submodule.Quotient.eq (vanishingOnFrontierSubmodule (k + 1) α Ω F)).trans ?_
  rw [mem_vanishingOnFrontierSubmodule_iff_closureExtend_eq_zero hΩ]
  exact forall₂_congr fun x hx ↦ by
    have h := map_sub (closureEvalL (k := k) (α := α) (F := F) hΩ (frontier_subset_closure hx)) f g
    simp only [closureEvalL_apply] at h
    rw [h, sub_eq_zero]

end TauCeti.CkHolderSpaceOn
