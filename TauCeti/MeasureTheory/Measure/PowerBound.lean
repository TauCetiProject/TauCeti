/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Measures with a power bound on closed balls

Let `μ` be a measure on a pseudometric space with `μ (closedBall y r) ≤ C * r ^ α` for every
center `y` and radius `r`, as for an additive Haar measure (with `α` the dimension) or a Frostman
measure. Then the closure of every set of diameter `d` has measure at most `C * d ^ α`, since it
lies in a closed ball of radius `d` (`MeasureTheory.measure_closure_le_mul_ediam_rpow`). Combined
with the diameter bound for Lipschitz images, this bounds the measure of the closure of the image
of a set under a `K`-Lipschitz map by `C * K ^ α * ediam A ^ α`
(`LipschitzOnWith.measure_closure_image_le_mul_ediam_rpow`). This is the estimate converting
coverings by sets of small diameter into measure bounds.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y} {C α : ℝ≥0}

/-- If `μ (closedBall y r) ≤ C * r ^ α` for every center `y` and radius `r`, then
`μ (closure s) ≤ C * ediam s ^ α` for every set `s`, bounded or not. -/
theorem MeasureTheory.measure_closure_le_mul_ediam_rpow
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ)) (s : Set Y) :
    μ (closure s) ≤ C * ediam s ^ (α : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  rcases eq_or_ne (ediam s) ∞ with hs | hs
  · -- The whole space is the increasing union of the closed balls of radius `n` about `y`.
    have huniv : μ univ ≤ ⨆ n : ℕ, (C : ℝ≥0∞) * ENNReal.ofReal n ^ (α : ℝ) := by
      rw [← iUnion_closedBall_nat y, Monotone.measure_iUnion fun m n hmn ↦
        closedBall_subset_closedBall (by exact_mod_cast hmn)]
      exact iSup_mono fun n ↦ hμ y n
    rw [hs]
    rcases eq_or_ne α 0 with rfl | hα
    · simpa using (measure_mono (subset_univ _)).trans huniv
    rcases eq_or_ne C 0 with rfl | hC
    · simpa using (measure_mono (subset_univ _)).trans huniv
    rw [ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (by simpa using hC)]
    exact le_top
  calc μ (closure s) ≤ μ (closedBall y (ediam s).toReal) :=
        measure_mono <| closure_minimal (fun z hz ↦ by
          rw [mem_closedBall, dist_edist]
          exact ENNReal.toReal_mono hs (edist_le_ediam_of_mem hz hy)) isClosed_closedBall
    _ ≤ C * ENNReal.ofReal (ediam s).toReal ^ (α : ℝ) := hμ _ _
    _ = C * ediam s ^ (α : ℝ) := by rw [ENNReal.ofReal_toReal hs]

/-- If `μ (closedBall y r) ≤ C * r ^ α` for every center `y` and radius `r`, then the closure of
the image of a set `A` under a `K`-Lipschitz map into `Y` has measure at most
`C * K ^ α * ediam A ^ α`. -/
theorem LipschitzOnWith.measure_closure_image_le_mul_ediam_rpow {X : Type*}
    [PseudoEMetricSpace X] {K : ℝ≥0} {f : X → Y} {A : Set X}
    (hμ : ∀ y r, μ (closedBall y r) ≤ C * ENNReal.ofReal r ^ (α : ℝ))
    (hf : LipschitzOnWith K f A) :
    μ (closure (f '' A)) ≤ C * K ^ (α : ℝ) * ediam A ^ (α : ℝ) := by
  calc μ (closure (f '' A)) ≤ C * ediam (f '' A) ^ (α : ℝ) :=
        measure_closure_le_mul_ediam_rpow hμ _
    _ ≤ C * (K * ediam A) ^ (α : ℝ) := by gcongr; simpa using hf.holderOnWith.ediam_image_le
    _ = C * K ^ (α : ℝ) * ediam A ^ (α : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ α.coe_nonneg, mul_assoc]
