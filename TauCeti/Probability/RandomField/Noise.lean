/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.Probability.RandomField.Stationary
import Mathlib.Probability.Moments.Covariance

/-!
# I.i.d. noise

Independent identically distributed noise is weakly stationary, with autocovariance supported
at lag zero. We specify the moments at the origin and transport them by equality in law.

See Brockwell and Davis, *Time Series: Theory and Methods*, Definition 1.3.2.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {G : Type*} [AddCommGroup G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : G → Ω → ℝ} {v : ℝ}

section Moments

variable {I : Type*} [Zero I] {Y : I → Ω → ℝ}

/-- I.i.d. noise of variance `v` has mean zero and positive second moment `v`.
The common law is the law at the origin. -/
def IsIIDNoise (μ : Measure Ω) (Y : I → Ω → ℝ) (v : ℝ) : Prop :=
  IsIndependentIdenticallyDistributed μ Y (μ.map (Y 0)) ∧
    0 < v ∧ μ[Y 0] = 0 ∧ (∫ ω, Y 0 ω ^ 2 ∂μ) = v

theorem isIIDNoise_iff :
    IsIIDNoise μ Y v ↔ IsIndependentIdenticallyDistributed μ Y (μ.map (Y 0)) ∧
      0 < v ∧ μ[Y 0] = 0 ∧ (∫ ω, Y 0 ω ^ 2 ∂μ) = v :=
  Iff.rfl

namespace IsIIDNoise

theorem iid (h : IsIIDNoise μ Y v) :
    IsIndependentIdenticallyDistributed μ Y (μ.map (Y 0)) := h.1

theorem pos (h : IsIIDNoise μ Y v) : 0 < v := h.2.1

theorem integral_eq_zero (h : IsIIDNoise μ Y v) (t : I) : μ[Y t] = 0 :=
  (h.iid.identDistrib t 0).integral_eq.trans h.2.2.1

theorem integral_sq (h : IsIIDNoise μ Y v) (t : I) : (∫ ω, Y t ω ^ 2 ∂μ) = v :=
  (h.iid.identDistrib t 0).sq.integral_eq.trans h.2.2.2

/-- Every coordinate of i.i.d. noise is square-integrable. -/
theorem isSecondOrderField (h : IsIIDNoise μ Y v) : IsSecondOrderField Y μ := by
  rw [isSecondOrderField_iff]
  intro t
  exact (memLp_two_iff_integrable_sq (h.iid.measurable t).aestronglyMeasurable).2
    (.of_integral_ne_zero ((h.integral_sq t).trans_ne h.pos.ne'))

theorem integrable (h : IsIIDNoise μ Y v) (t : I) : Integrable (Y t) μ := by
  have := h.iid.iIndepFun.isProbabilityMeasure
  exact (h.isSecondOrderField.memLp t).integrable (by norm_num)

/-- The covariance of i.i.d. noise is diagonal with constant diagonal `v`. -/
theorem covariance_eq (h : IsIIDNoise μ Y v) (s t : I) [Decidable (s = t)] :
    cov[Y s, Y t; μ] = if s = t then v else 0 := by
  split_ifs with hst
  · subst t
    simpa only [covariance, h.integral_eq_zero, sub_zero, sq] using h.integral_sq s
  · exact (h.iid.indepFun hst).covariance_eq_zero (h.isSecondOrderField.memLp s)
      (h.isSecondOrderField.memLp t)

end IsIIDNoise

end Moments

namespace IsIIDNoise

/-- I.i.d. noise is weakly stationary. -/
theorem isSecondOrderStationary (h : IsIIDNoise μ X v) : IsSecondOrderStationary X μ := by
  classical
  refine isSecondOrderStationary_iff.mpr
    ⟨h.isSecondOrderField, fun s t ↦ by simp [h.integral_eq_zero], fun s t u ↦ ?_⟩
  simp only [h.covariance_eq, add_left_inj]

/-- The L² classes of i.i.d. noise have stationary inner products. -/
theorem isInnerStationary (h : IsIIDNoise μ X v) :
    IsInnerStationary ℝ (fun t ↦ (h.isSecondOrderField.memLp t).toLp (X t)) :=
  (h.isSecondOrderField.isInnerStationary_iff h.integral_eq_zero).2 h.isSecondOrderStationary

/-- The autocovariance of i.i.d. noise vanishes away from the origin. -/
theorem stationaryCov_eq (h : IsIIDNoise μ X v) (t : G) [Decidable (t = 0)] :
    stationaryCov X μ t = if t = 0 then v else 0 := by
  rw [stationaryCov_def, h.covariance_eq]

end IsIIDNoise

end TauCeti
