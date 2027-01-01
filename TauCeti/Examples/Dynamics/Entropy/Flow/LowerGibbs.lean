/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.LowerGibbs
public import TauCeti.Examples.Dynamics.Entropy.Flow.Basic
public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Worked examples: the lower Gibbs property for flows

* **Periodic orbit.** The unit-speed flow on the circle of length `p` is the flow on a periodic
  orbit of period `p`, and Haar probability is its time measure. The pressure of a potential `F` is
  its orbit average `p⁻¹ * ∫ F`, and the time measure has the lower Gibbs property for every
  continuous `F` at every scale.
* **A measure without full support.** For the trivial flow, the point mass at `y` does not have the
  lower Gibbs property for any potential at a scale `ε` if some point has distance at least `ε`
  from `y`.
* **Only the lower bound passes to large scales.** At a scale above the diameter, Bowen balls are
  the whole space, and for the zero potential the Gibbs product at time `t` is `exp (t * P)`, where
  `P` is the entropy as a real number, with the value `0` for infinite entropy. It is unbounded in
  `t ≥ 0` when the entropy is positive and finite.
-/

public section

open Dynamics Flow MeasureTheory Set TauCeti TauCeti.FlowEntropyExamples

namespace TauCeti.FlowLowerGibbsExamples

section Circle

variable {p : ℝ} [Fact (0 < p)]

/-- The time measure of the periodic orbit: Haar probability on the circle of length `p`. -/
noncomputable def timeMeasure (p : ℝ) [Fact (0 < p)] : ProbabilityMeasure (AddCircle p) :=
  ⟨AddCircle.haarAddCircle, inferInstance⟩

@[simp]
theorem coe_timeMeasure : (timeMeasure p : Measure (AddCircle p)) = AddCircle.haarAddCircle :=
  (rfl)

/-- The time measure of the periodic orbit is invariant under the unit-speed translation flow. -/
theorem timeMeasure_mem_flowInvariantProbabilities :
    timeMeasure p ∈ flowInvariantProbabilities (AddCircle.translationFlow p) :=
  mem_flowInvariantProbabilities.2 fun t ↦ by
    rw [coe_timeMeasure]
    exact AddCircle.measurePreserving_translationFlow _ t

/-- **Check.** The time measure of a periodic orbit of period `p` has the lower Gibbs property for
every continuous potential at every scale `ε > 0`. The Bowen balls are arcs of mass at least
`min p ε / p`. -/
theorem hasLowerGibbsProperty_translationFlow (F : C(AddCircle p, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasLowerGibbsProperty (AddCircle.translationFlow p) F (timeMeasure p) ε
      (p / min p ε * Real.exp (2 * p * ‖F‖)) where
  mem_flowInvariantProbabilities := timeMeasure_mem_flowInvariantProbabilities
  pressure_ne_top := by
    rw [flowTopologicalPressure_translationFlow]
    exact EReal.coe_ne_top _
  one_le := by
    have hp : 0 < p := Fact.out
    refine one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_exp (by positivity))
    exact (one_le_div (lt_min hp hε)).2 (min_le_left _ _)
  inv_le x t _ := by
    have hball : min p ε / p ≤ (timeMeasure p : Measure (AddCircle p)).real
        (SetRel.ball (flowBowenEntourage (AddCircle.translationFlow p)
          {q | dist q.1 q.2 < ε} t) x) := by
      have hsub : Metric.closedBall x (ε / 2) ⊆
          SetRel.ball (flowBowenEntourage (AddCircle.translationFlow p)
            {q | dist q.1 q.2 < ε} t) x := fun y hy ↦
        mem_ball_flowBowenEntourage_dist_lt.2 fun s _ ↦ by
          rw [AddCircle.translationFlow_apply, AddCircle.translationFlow_apply, dist_add_right]
          exact (Metric.mem_closedBall.1 hy).trans_lt (half_lt_self hε)
      refine le_trans (le_of_eq ?_) (measureReal_mono hsub)
      rw [coe_timeMeasure, AddCircle.measureReal_haarAddCircle_closedBall x (by positivity),
        mul_div_cancel₀ ε two_ne_zero]
    have hexp := (Real.le_norm_self _).trans
      (AddCircle.norm_intervalIntegral_translationFlow_sub_le F x t)
    simp only [smul_eq_mul] at hexp
    rw [flowTopologicalPressure_translationFlow, EReal.toReal_coe, mul_inv, inv_div,
      ← Real.exp_neg]
    gcongr
    linarith

end Circle

/-- **Check.** For the trivial flow, the point mass at `y` does not have the lower Gibbs property at
scale `ε` when some point `x` has distance at least `ε` from `y`: the ball around `x` has mass
`0`. -/
example {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (F : C(X, ℝ)) {x y : X} {ε K : ℝ} (hxy : ε ≤ dist y x) :
    ¬ HasLowerGibbsProperty (Flow.id ℝ X) F ⟨Measure.dirac y, inferInstance⟩ ε K := by
  intro h
  have hpos := h.measureReal_ball_pos x
  have : y ∉ Metric.ball x ε := by simpa using hxy
  simp [measureReal_def, Measure.dirac_apply' y Metric.isOpen_ball.measurableSet, this] at hpos

/-- **Check.** At a scale above the diameter, the Gibbs product of a probability for the zero
potential at time `t` is `exp (t * P)`. Here `P` is the real number `EReal.toReal` of the pressure
of the zero potential, which is the entropy of the time-one map; it is `0` when the pressure is
infinite. When the pressure is positive and finite, the product is unbounded in `t ≥ 0`, so an upper
bound does not pass to large scales. -/
example {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (ϕ : Flow ℝ X)
    (μ : ProbabilityMeasure X) {ε : ℝ} (hε : ∀ x y : X, dist x y < ε) (x : X) (t : ℝ) :
    (μ : Measure X).real (SetRel.ball (flowBowenEntourage ϕ {q | dist q.1 q.2 < ε} t) x) *
        Real.exp (t * (flowTopologicalPressure ϕ 0).toReal -
          ∫ s in (0 : ℝ)..t, (0 : C(X, ℝ)) (ϕ s x)) =
      Real.exp (t * (coverEntropy (ϕ 1) univ).toReal) := by
  have : SetRel.ball (flowBowenEntourage ϕ {q | dist q.1 q.2 < ε} t) x = univ :=
    eq_univ_of_forall fun y ↦
      mem_ball_flowBowenEntourage_dist_lt.2 fun s _ ↦ hε (ϕ s y) (ϕ s x)
  simp [this]

end TauCeti.FlowLowerGibbsExamples
