/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import TauCeti.Topology.Connected.Basic

/-!
# Containment in a Hilbert space graph chart

An open graph chart contains a preconnected set meeting it whenever the image of that set lies
in the ambient ball of the horizontal coordinate radius.
-/

public noncomputable section

open Metric Set
open scoped InnerProductSpace

/-- Suppose an open image of a parametrization `σ` is mapped by `f` to the graph over a horizontal
ball of radius `ρ`. A preconnected set meeting the chart is contained in the chart if `f` is
continuous on that set and maps it into the ambient ball of radius `ρ` about `c`. -/
theorem IsPreconnected.subset_image_of_isometry_graph
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U : Set X} (hU : IsPreconnected U) {f : X → F} {c : F} {ρ : ℝ}
    (hf : ContinuousOn f U) (hfball : MapsTo f U (ball c ρ))
    {σ : V → X} (hσ : ContinuousOn σ (ball 0 ρ)) (hopen : IsOpen (σ '' ball 0 ρ))
    (hmeets : (U ∩ σ '' ball 0 ρ).Nonempty)
    {L : V →ₗᵢ[ℝ] F} {w : V → F}
    (horth : ∀ y ∈ ball 0 ρ, w y ∈ (LinearMap.range L.toLinearMap)ᗮ)
    (hgraph : ∀ y ∈ ball 0 ρ, f (σ y) = c + L y + w y) :
    U ⊆ σ '' ball 0 ρ := by
  let a (x : X) := L.leftInverseProj (f x - c)
  have haD : MapsTo a U (ball 0 ρ) := by
    intro x hx
    exact mem_ball_zero_iff.2 ((L.norm_leftInverseProj_apply_le _).trans_lt
      (by simpa only [mem_ball, dist_eq_norm] using hfball hx))
  have hleft : LeftInvOn a σ (ball 0 ρ) := by
    intro y hy
    dsimp only [a]
    rw [hgraph y hy, add_assoc, add_sub_cancel_left, map_add, L.leftInverseProj_apply_self,
      L.leftInverseProj_apply_of_mem_orthogonal (horth y hy), add_zero]
  exact hU.subset_image_of_leftInvOn hσ
    (L.leftInverseProj.continuous.comp_continuousOn (hf.sub continuousOn_const))
    haD hleft hopen hmeets
