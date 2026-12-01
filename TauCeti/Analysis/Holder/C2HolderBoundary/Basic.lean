/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.InnerProductSpace.GraphPatch
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sets with `C^{2,α}` boundary

A set `Ω` in a real inner product space has `C^{2,α}` boundary (`Set.HasC2HolderBoundary Ω α`) if
near every point of `frontier Ω`, in some ball, `Ω` is the region `{x | γ x < ⟪x, ν⟫}` above the
graph of a `C^{2,α}` function `γ` over the hyperplane `ν^⊥`. These are the domains of the global
Schauder theory (Gilbarg–Trudinger, Section 6.2). Such a set is open
(`Set.HasC2HolderBoundary.isOpen`), and it has Lipschitz graph boundary
(`Set.HasC2HolderBoundary.hasLipschitzGraphBoundary`) and `C¹` graph boundary
(`Set.HasC2HolderBoundary.hasC1GraphBoundary`), indeed `C^{1,1}` graph boundary
(`Set.HasC2HolderBoundary.hasC11GraphBoundary`). The geometry of the region above a graph
near the boundary is in `TauCeti/Analysis/InnerProductSpace/GraphPatch.lean`, and the global
Schauder estimate on such a domain is in
`TauCeti/Analysis/PDE/Regularity/Hessian/Schauder/BoundedDomain.lean`.
-/

public section

open Metric
open scoped InnerProductSpace NNReal

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set `Ω` has **`C^{2,α}` boundary** if near every point `z` of its frontier, in some ball
`B(z, r)`, it is the region `{x | γ x < ⟪x, ν⟫}` above the graph of a `C^{2,α}` function over the
hyperplane `ν^⊥`: `ν` is a unit vector and `γ` is a `C²` function invariant along `ν` whose first
and second derivatives are bounded by `G` and whose second derivative is `α`-Hölder with
constant `G`. -/
def HasC2HolderBoundary (Ω : Set E) (α : ℝ≥0) : Prop :=
  ∀ z ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G : ℝ≥0) (r : ℝ), ‖ν‖ = 1 ∧
    ContDiff ℝ 2 γ ∧ (∀ x (t : ℝ), γ (x + t • ν) = γ x) ∧ (∀ x, ‖fderiv ℝ γ x‖ ≤ G) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ G) ∧ HolderWith G α (fderiv ℝ (fderiv ℝ γ)) ∧ 0 < r ∧
    Ω ∩ ball z r = {x | γ x < ⟪x, ν⟫_ℝ} ∩ ball z r

/-- A set has `C^{2,α}` boundary exactly when every frontier point has a ball in which the set is
the region above the graph of a `C^{2,α}` function. -/
theorem hasC2HolderBoundary_iff {Ω : Set E} {α : ℝ≥0} :
    Ω.HasC2HolderBoundary α ↔ ∀ z ∈ frontier Ω, ∃ (ν : E) (γ : E → ℝ) (G : ℝ≥0) (r : ℝ),
      ‖ν‖ = 1 ∧ ContDiff ℝ 2 γ ∧ (∀ x (t : ℝ), γ (x + t • ν) = γ x) ∧
      (∀ x, ‖fderiv ℝ γ x‖ ≤ G) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ G) ∧
      HolderWith G α (fderiv ℝ (fderiv ℝ γ)) ∧ 0 < r ∧
      Ω ∩ ball z r = {x | γ x < ⟪x, ν⟫_ℝ} ∩ ball z r :=
  Iff.rfl

/-- A set with `C^{2,α}` boundary is open: near each frontier point it agrees with the open region
above the graph of a continuous function, so none of its frontier points belongs to it. -/
theorem HasC2HolderBoundary.isOpen {Ω : Set E} {α : ℝ≥0} (h : Ω.HasC2HolderBoundary α) :
    IsOpen Ω := by
  refine disjoint_frontier_iff_isOpen.1 (disjoint_left.2 fun z hz hzΩ => hz.2 ?_)
  obtain ⟨ν, γ, -, r, -, hγ, -, -, -, -, hr, hΩr⟩ := h z hz
  have hopen : IsOpen (Ω ∩ ball z r) := by
    rw [hΩr]
    exact (isOpen_lt hγ.continuous (continuous_id.inner continuous_const)).inter isOpen_ball
  exact interior_maximal inter_subset_left hopen ⟨hzΩ, mem_ball_self hr⟩

/-- A set with `C^{2,α}` boundary has Lipschitz graph boundary: near each frontier point the set is
the region above the graph of a `G`-Lipschitz function, since `‖Dγ‖ ≤ G`. -/
theorem HasC2HolderBoundary.hasLipschitzGraphBoundary {Ω : Set E} {α : ℝ≥0}
    (h : Ω.HasC2HolderBoundary α) : Ω.HasLipschitzGraphBoundary := by
  refine hasLipschitzGraphBoundary_iff.2 fun z hz => ?_
  obtain ⟨ν, γ, G, r, hν, hγ, hγν, hG1, -, -, hr, hpatch⟩ := h z hz
  exact ⟨ν, γ, G, r, hν, lipschitzWith_of_nnNorm_fderiv_le (hγ.differentiable (by norm_num))
    fun x => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hG1 x, hγν, hr,
    by rw [inter_comm, hpatch, inter_comm]⟩

/-- A set with `C^{2,α}` boundary has `C¹` graph boundary: near each frontier point the set is the
region above the graph of a `C²`, hence `C¹`, function with `‖Dγ‖ ≤ G`. -/
theorem HasC2HolderBoundary.hasC1GraphBoundary {Ω : Set E} {α : ℝ≥0}
    (h : Ω.HasC2HolderBoundary α) : Ω.HasC1GraphBoundary := by
  refine hasC1GraphBoundary_iff.2 fun z hz => ?_
  obtain ⟨ν, γ, G, r, hν, hγ, hγν, hG1, -, -, hr, hpatch⟩ := h z hz
  exact ⟨ν, γ, G, r, hν, hγ.of_le (by norm_num), hγν, hG1, hr,
    by rw [inter_comm, hpatch, inter_comm]⟩

/-- A set with `C^{2,α}` boundary has `C^{1,1}` graph boundary: near each frontier point the set is
the region above the graph of a `C²` function with `‖Dγ‖ ≤ G` and `‖D²γ‖ ≤ G`, so `Dγ` is
`G`-Lipschitz. -/
theorem HasC2HolderBoundary.hasC11GraphBoundary {Ω : Set E} {α : ℝ≥0}
    (h : Ω.HasC2HolderBoundary α) : Ω.HasC11GraphBoundary := by
  refine hasC11GraphBoundary_iff.2 fun z hz => ?_
  obtain ⟨ν, γ, G, r, hν, hγ, hγν, hG1, hG2, -, hr, hpatch⟩ := h z hz
  exact ⟨ν, γ, G, r, hν, hγ.differentiable (by norm_num), hγν, hG1,
    lipschitzWith_of_nnNorm_fderiv_le
      ((contDiff_succ_iff_fderiv.1 (by rwa [one_add_one_eq_two])).2.2.differentiable
        one_ne_zero)
      fun x => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hG2 x, hr,
    by rw [inter_comm, hpatch, inter_comm]⟩

end Set
