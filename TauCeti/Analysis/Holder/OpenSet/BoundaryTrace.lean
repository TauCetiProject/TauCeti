/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import TauCeti.Analysis.Holder.OpenSet.Closure
public import TauCeti.Analysis.Holder.OpenSet.Frontier

/-!
# The boundary trace as the continuous extension to the frontier

When two bounded `C^{k,α}` functions converge to their closure extensions on the frontier,
they have the same class modulo functions vanishing on the frontier precisely when those
extensions agree there. In particular, this holds on convex open sets in positive derivative
order with Banach values.
-/

public section

open Filter Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α : ℝ≥0} {Ω : Opens E}

/-- If an element converges to its closure extension at every frontier point, it vanishes on
the frontier exactly when that extension is zero there. -/
theorem mem_vanishingOnFrontierSubmodule_iff_closureExtend_eq_zero_on_frontier_of_tendsto
    {f : CkHolderSpaceOn k α Ω F}
    (hf : ∀ x ∈ frontier (Ω : Set E), Tendsto f.extend (𝓝[Ω] x) (𝓝 (f.closureExtend x))) :
    f ∈ vanishingOnFrontierSubmodule k α Ω F ↔
      ∀ x ∈ frontier (Ω : Set E), f.closureExtend x = 0 := by
  rw [mem_vanishingOnFrontierSubmodule_iff]
  refine forall₂_congr fun x hx ↦ ?_
  constructor
  · intro ht
    simpa only [closureExtend_def] using extendFrom_eq (frontier_subset_closure hx) ht
  · intro he
    exact he ▸ hf x hx

/-- For representatives converging to their closure extensions on the frontier, equality of
quotient traces is pointwise equality of those extensions on the frontier. -/
@[simp]
theorem mk_eq_iff_eqOn_closureExtend_frontier_of_tendsto (f g : CkHolderSpaceOn k α Ω F)
    (hf : ∀ x ∈ frontier (Ω : Set E), Tendsto f.extend (𝓝[Ω] x) (𝓝 (f.closureExtend x)))
    (hg : ∀ x ∈ frontier (Ω : Set E), Tendsto g.extend (𝓝[Ω] x) (𝓝 (g.closureExtend x))) :
    (Submodule.Quotient.mk f : CkHolderSpaceOn k α Ω F ⧸ vanishingOnFrontierSubmodule k α Ω F) =
      Submodule.Quotient.mk g ↔ EqOn f.closureExtend g.closureExtend (frontier (Ω : Set E)) := by
  rw [Submodule.Quotient.eq, mem_vanishingOnFrontierSubmodule_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have := mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hx)
  have hsub : Tendsto (f - g).extend (𝓝[Ω] x)
      (𝓝 (f.closureExtend x - g.closureExtend x)) := by
    simpa only [extend_sub, Pi.sub_def] using (hf x hx).sub (hg x hx)
  exact ⟨fun h ↦ sub_eq_zero.mp (tendsto_nhds_unique hsub h),
    fun h ↦ by simpa only [h, sub_self] using hsub⟩

variable [CompleteSpace F] (hΩ : Convex ℝ (Ω : Set E))

include hΩ in
/-- On a convex open set, the frontier-vanishing submodule in positive derivative order is the
kernel of restricting the continuous closure extension to the frontier. -/
theorem mem_vanishingOnFrontierSubmodule_iff_closureExtend_eq_zero_on_frontier
    {f : CkHolderSpaceOn (k + 1) α Ω F} :
    f ∈ vanishingOnFrontierSubmodule (k + 1) α Ω F ↔
      ∀ x ∈ frontier (Ω : Set E), f.closureExtend x = 0 :=
  mem_vanishingOnFrontierSubmodule_iff_closureExtend_eq_zero_on_frontier_of_tendsto
    fun _ hx ↦ f.tendsto_closureExtend hΩ (frontier_subset_closure hx)

include hΩ in
/-- On a convex open set, equality of quotient traces in positive derivative order agrees with
pointwise equality of the continuous extensions on the frontier. -/
@[simp]
theorem mk_eq_iff_eqOn_closureExtend_frontier (f g : CkHolderSpaceOn (k + 1) α Ω F) :
    (Submodule.Quotient.mk f :
      CkHolderSpaceOn (k + 1) α Ω F ⧸ vanishingOnFrontierSubmodule (k + 1) α Ω F) =
      Submodule.Quotient.mk g ↔ EqOn f.closureExtend g.closureExtend (frontier (Ω : Set E)) :=
  mk_eq_iff_eqOn_closureExtend_frontier_of_tendsto f g
    (fun _ hx ↦ f.tendsto_closureExtend hΩ (frontier_subset_closure hx))
    (fun _ hx ↦ g.tendsto_closureExtend hΩ (frontier_subset_closure hx))

end TauCeti.CkHolderSpaceOn
