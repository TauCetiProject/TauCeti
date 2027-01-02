/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.UnitInterval
public import TauCeti.Dynamics.Flow.BowenProperty
public import TauCeti.Topology.Instances.AddCircle.Flow
import TauCeti.Dynamics.Flow.Orbit.Integral

/-!
# Checks: the Bowen property of potentials for flows

* Every continuous potential on a circle has the Bowen property for the translation flow
  (`hasFlowBowenProperty_translationFlow`), although this flow is neither expanding nor contracting
  in any direction.
* The coordinate of the unit interval does not have the Bowen property for the identity flow
  (`not_hasFlowBowenProperty_id_coe`): the orbit integrals of points at distance `η` differ by
  `T * η`.
* The derivative of a bounded function along any flow has the Bowen property, if it is continuous
  (`hasFlowBowenProperty_of_hasDerivAt`); no hyperbolicity is involved.
-/

public section

open Set

namespace TauCeti.Examples.FlowBowenProperty

open AddCircle

/-- Every continuous potential on the circle `AddCircle p` has the Bowen property for the
translation flow. -/
theorem hasFlowBowenProperty_translationFlow {p : ℝ} (hp : 0 < p) {F : AddCircle p → ℝ}
    (hF : Continuous F) : HasFlowBowenProperty (translationFlow p) F := by
  have := Fact.mk hp
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  -- any two points of the circle differ by a translation of length at most `p`
  refine hasFlowBowenProperty_of_exists_apply_eq hF (fun x ↦ hM x (mem_univ x)) one_pos (L := p)
    fun x y _ ↦ ?_
  obtain ⟨v, hv, hvy⟩ := (coe_image_Icc_eq p 0).ge (mem_univ (y - x))
  rw [zero_add] at hv
  exact ⟨v, by rw [abs_of_nonneg hv.1]; exact hv.2, by simp [hvy]⟩

/-- For the identity flow of the unit interval, the coordinate does not have the Bowen property. -/
theorem not_hasFlowBowenProperty_id_coe :
    ¬ HasFlowBowenProperty (Flow.id ℝ unitInterval) ((↑) : unitInterval → ℝ) := by
  rw [hasFlowBowenProperty_id_iff]
  rintro ⟨ε, hε, h⟩
  have hη : 0 < min ε 1 := lt_min hε one_pos
  refine hη.ne' (h ⟨min ε 1, hη.le, min_le_right _ _⟩ 0 ?_)
  rw [Subtype.dist_eq, Set.Icc.coe_zero, dist_zero_right, Real.norm_of_nonneg hη.le]
  exact min_le_left _ _

/-- If a continuous function `G` is the derivative along a flow of a bounded function `u`, then `G`
has the Bowen property. -/
theorem hasFlowBowenProperty_of_hasDerivAt {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}
    {u G : X → ℝ} {M : ℝ} (hG : Continuous G)
    (hu : ∀ x, HasDerivAt (fun t ↦ u (g t x)) (G x) 0) (hM : ∀ x, |u x| ≤ M) :
    HasFlowBowenProperty g G :=
  hasFlowBowenProperty_of_sub_eq_intervalIntegral (g.sub_eq_intervalIntegral_of_hasDerivAt hG hu) hM

end TauCeti.Examples.FlowBowenProperty
