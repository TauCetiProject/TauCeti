/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.LowerGibbs
public import TauCeti.Topology.Instances.AddCircle.Flow
public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Dynamics.Entropy.Equicontinuous
import TauCeti.Dynamics.Entropy.Pressure.Flow.TimeChange
import Mathlib.MeasureTheory.Group.Integral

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
  the whole space, and for the zero potential the Gibbs product at time `t` is `exp (t * P)`, which
  is unbounded when the entropy `P` is positive.
-/

public section

open Dynamics Flow MeasureTheory Set TauCeti

namespace TauCeti.FlowLowerGibbsExamples

section Circle

variable {p : ℝ} [Fact (0 < p)]

/-- The pressure of the unit-speed flow on the circle of length `p` is the orbit average of the
potential. -/
theorem flowTopologicalPressure_translationFlow (F : C(AddCircle p, ℝ)) :
    flowTopologicalPressure (AddCircle.translationFlow p) F = ((p⁻¹ * ∫ y, F y : ℝ) : EReal) := by
  have hp : 0 < p := Fact.out
  have h := topologicalPressure_flow_of_pos (AddCircle.translationFlow p) F hp
  have hid : AddCircle.translationFlow p p = id :=
    (AddCircle.translationFlow_eq_id_iff p).2 (AddSubgroup.mem_zmultiples p)
  have hF : (fun x ↦ ∫ s in (0 : ℝ)..p, F (AddCircle.translationFlow p s x)) =
      fun _ ↦ ∫ y, F y := by
    funext x
    simp only [AddCircle.translationFlow_apply]
    have := AddCircle.intervalIntegral_preimage p 0 fun b ↦ F (x + b)
    rw [zero_add] at this
    rw [this]
    exact integral_add_left_eq_self (fun y ↦ F y) x
  rw [hid, hF, topologicalPressure_const,
    coverEntropy_id_eq_zero isCompact_univ.totallyBounded univ_nonempty, zero_add] at h
  rw [EReal.coe_mul, h, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hp.ne', EReal.coe_one,
    one_mul]

/-- The time measure of the periodic orbit: Haar probability on the circle of length `p`. -/
noncomputable def timeMeasure (p : ℝ) [Fact (0 < p)] : ProbabilityMeasure (AddCircle p) :=
  ⟨AddCircle.haarAddCircle, inferInstance⟩

/-- Along the circle, orbit integrals differ from `t` times the orbit average by at most
`2 * p * ‖F‖`. -/
theorem intervalIntegral_translationFlow_sub_le (F : C(AddCircle p, ℝ)) (x : AddCircle p) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, F (AddCircle.translationFlow p s x)) - t * (p⁻¹ * ∫ y, F y) ≤
      2 * p * ‖F‖ := by
  have hp : 0 < p := Fact.out
  set f : ℝ → ℝ := fun s ↦ F (AddCircle.translationFlow p s x)
  have hint (a b : ℝ) : IntervalIntegrable f volume a b := intervalIntegrable_comp_flow _ F x a b
  have hper : Function.Periodic f p := fun s ↦ by
    simp only [f, AddCircle.translationFlow_add_period]
  have hA : ∫ s in (0 : ℝ)..0 + p, f s = ∫ y, F y := by
    simp only [f, AddCircle.translationFlow_apply]
    rw [AddCircle.intervalIntegral_preimage p 0 fun b ↦ F (x + b)]
    exact integral_add_left_eq_self (fun y ↦ F y) x
  have hbound (a b : ℝ) : |∫ s in a..b, f s| ≤ ‖F‖ * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ F.norm_coe_le_norm _
  set A := ∫ y, F y
  set n : ℤ := ⌊t / p⌋
  have hn₀ : 0 ≤ t / p - n := sub_nonneg.2 (Int.floor_le _)
  have hn₁ : t / p - n ≤ 1 := (sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)).le
  have htp : t = t / p * p := (div_mul_cancel₀ t hp.ne').symm
  -- Split off the full periods.
  have hsplit : ∫ s in (0 : ℝ)..t, f s = n * A + ∫ s in (n * p)..t, f s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (n * p)) (hint _ t)]
    have := hper.intervalIntegral_add_zsmul_eq n 0 hint
    rw [hA, zero_add, zsmul_eq_mul, zsmul_eq_mul] at this
    rw [this]
  have hA' : |A| ≤ ‖F‖ * p := by
    have := hbound 0 (0 + p)
    rwa [hA, zero_add, sub_zero, abs_of_pos hp] at this
  have hrest : |∫ s in (n * p)..t, f s| ≤ ‖F‖ * p := by
    refine (hbound _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have : t - n * p = (t / p - n) * p := by rw [sub_mul, ← htp]
    rw [this, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left hp.le hn₁
  have hfrac : -((t / p - n) * A) ≤ ‖F‖ * p :=
    (neg_le_abs _).trans <| by
      rw [abs_mul, abs_of_nonneg hn₀]
      exact (mul_le_of_le_one_left (abs_nonneg A) hn₁).trans hA'
  have : t * (p⁻¹ * A) = t / p * A := by rw [← mul_assoc, div_eq_mul_inv]
  rw [hsplit, this]
  linarith [(abs_le.1 hrest).2]

/-- **Check.** The time measure of a periodic orbit of period `p` has the lower Gibbs property for
every continuous potential at every scale `ε > 0`. The Bowen balls are arcs of mass at least
`min p ε / p`. -/
theorem hasLowerGibbsProperty_translationFlow (F : C(AddCircle p, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasLowerGibbsProperty (AddCircle.translationFlow p) F (timeMeasure p) ε
      (p / min p ε * Real.exp (2 * p * ‖F‖)) where
  mem_flowInvariantProbabilities := by
    refine mem_flowInvariantProbabilities.2 fun t ↦ ?_
    rw [AddCircle.translationFlow_eq_add_right]
    exact measurePreserving_add_right AddCircle.haarAddCircle _
  pressure_ne_top := by
    rw [flowTopologicalPressure_translationFlow]
    exact EReal.coe_ne_top _
  one_le := by
    have hp : 0 < p := Fact.out
    refine one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_exp (by positivity))
    exact (one_le_div (lt_min hp hε)).2 (min_le_left _ _)
  inv_le x t _ := by
    have hp : 0 < p := Fact.out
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
      have hvol := AddCircle.volume_closedBall p (x := x) (ε / 2)
      rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
        mul_div_cancel₀ ε two_ne_zero] at hvol
      have hreal := congrArg ENNReal.toReal hvol
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
        ENNReal.toReal_ofReal (lt_min hp hε).le] at hreal
      rw [div_eq_iff hp.ne', ← hreal, mul_comm]
      rfl
    have hexp := intervalIntegral_translationFlow_sub_le F x t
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
  have hpos := h.measureReal_ball_pos x le_rfl
  rw [ball_flowBowenEntourage_dist_lt_zero] at hpos
  have : y ∉ Metric.ball x ε := by simpa using hxy
  simp [Measure.real, Measure.dirac_apply' y Metric.isOpen_ball.measurableSet, this] at hpos

/-- **Check.** At a scale above the diameter, the Gibbs product of a probability for the zero
potential at time `t` is `exp (t * P)`, with `P` the pressure. When `P > 0` it is unbounded, so an
upper bound does not pass to large scales. -/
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
