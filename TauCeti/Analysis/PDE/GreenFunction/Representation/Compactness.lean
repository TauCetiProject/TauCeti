/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.Analysis.PDE.GreenFunction.Representation.L1
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak compactness of Green potentials on the unit ball

Let `B` be the unit ball of `ℝⁿ` and `G = TauCeti.ballGreenKernel n` its Dirichlet Green kernel.
For a measure `ν` on `ℝⁿ`, finite on `B`, its Green potential on `B` is the `L¹(B)`-valued integral
`∫ 1_B(y) G(y, ·) dν(y)` of `TauCeti.ballGreenKernelL1 n`, the function `x ↦ ∫_B G(x, y) dν(y)`.

This file proves that Green potentials depend continuously on the measure for weak convergence
of finite measures (`TauCeti.continuous_integral_ballGreenKernelL1`), and that the Green potentials
of a sequence of measures with uniformly bounded mass on `B` have a subsequence converging in
`L¹(B)` (`TauCeti.exists_subseq_tendsto_integral_ballGreenKernelL1`). The limit is the Green
potential of a weak limit of the restrictions of the measures to `B`, a finite measure carried by
the closed ball.

This is the compactness behind Hartogs' lemma for subharmonic functions. A sequence of
subharmonic functions bounded in `L¹_loc` has Riesz measures of locally bounded mass, and by the
Riesz representation each function is a harmonic Poisson part minus the Green potential of its
Riesz measure on a ball. The Green potentials of a subsequence then converge in `L¹` on that ball.

Both results rest on the continuity of `TauCeti.ballGreenKernelL1 n` as a map of `ℝⁿ` into `L¹(B)`,
which vanishes outside `B`. A bounded continuous map into a Banach space integrates continuously
against weakly convergent finite measures, and Prokhorov's theorem makes finite measures of bounded
mass carried by the compact closed ball sequentially compact. As for `TauCeti.ballGreenKernelL1`,
dimension two is degenerate: `TauCeti.ballGreenKernel 2` vanishes identically, and the Green kernel
of the disk is `TauCeti.planarGreenKernelDisk`.

## Main declarations

* `TauCeti.continuous_integral_ballGreenKernelL1`: the Green potential of a finite measure is
  continuous in the measure, for the topology of weak convergence.
* `TauCeti.exists_subseq_tendsto_integral_ballGreenKernelL1`: Green potentials of measures with
  uniformly bounded mass on the unit ball have a subsequence converging in `L¹(B)`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.21,
  compactness of families of subharmonic functions in `L¹_loc`).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped NNReal BoundedContinuousFunction

variable {n : ℕ}

/-- **Green potentials are continuous in the measure.** The Green potential on the unit ball `B`
of a finite measure `μ` on `ℝⁿ`, the `L¹(B)`-valued integral `∫ 1_B(y) G(y, ·) dμ(y)`, depends
continuously on `μ` for the topology of weak convergence of finite measures. -/
theorem continuous_integral_ballGreenKernelL1 (n : ℕ) :
    Continuous fun μ : FiniteMeasure (EuclideanSpace ℝ (Fin n)) =>
      ∫ y, ballGreenKernelL1 n y ∂μ := by
  -- The kernel is continuous and vanishes outside the compact closed ball, so it is bounded.
  obtain ⟨C, hC⟩ := (continuous_ballGreenKernelL1 n).bounded_above_of_compact_support
    (.intro (isCompact_closedBall 0 1) fun x hx =>
      ballGreenKernelL1_of_notMem_ball fun h => hx (ball_subset_closedBall h))
  exact FiniteMeasure.continuous_integral
    (BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_ballGreenKernelL1 n) C hC)

/-- **Weak compactness of Green potentials.** Let `ν k` be measures on `ℝⁿ` whose masses on the unit
ball `B` are bounded by a common constant `C`. Then along a subsequence `ν (φ k)`, the Green
potentials `∫ 1_B(y) G(y, ·) dν (φ k)(y)` converge in `L¹(B)` to the Green potential of a finite
measure `μ` carried by the closed ball, with mass at most `C`. The measure `μ` is the weak limit of
the restrictions of the `ν (φ k)` to `B`. -/
theorem exists_subseq_tendsto_integral_ballGreenKernelL1
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin n))} {C : ℝ≥0} (hν : ∀ k, ν k (ball 0 1) ≤ C) :
    ∃ (μ : FiniteMeasure (EuclideanSpace ℝ (Fin n))) (φ : ℕ → ℕ), StrictMono φ ∧
      μ.mass ≤ C ∧ (μ : Measure (EuclideanSpace ℝ (Fin n))) (closedBall 0 1)ᶜ = 0 ∧
      (∀ g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ,
        Tendsto (fun k => ∫ y in ball 0 1, g y ∂ν (φ k)) atTop (𝓝 (∫ y, g y ∂μ))) ∧
      Tendsto (fun k => ∫ y, ballGreenKernelL1 n y ∂ν (φ k)) atTop
        (𝓝 (∫ y, ballGreenKernelL1 n y ∂μ)) := by
  -- The restrictions of the `ν k` to the ball are finite measures carried by the closed ball,
  -- with mass at most `C`.
  have hfin (k : ℕ) : IsFiniteMeasure ((ν k).restrict (ball 0 1)) :=
    isFiniteMeasure_restrict.2 ((hν k).trans_lt ENNReal.coe_lt_top).ne
  let ρ : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin n)) := fun k => ⟨_, hfin k⟩
  have hρν (k : ℕ) : (ρ k : Measure (EuclideanSpace ℝ (Fin n))) = (ν k).restrict (ball 0 1) :=
    FiniteMeasure.toMeasure_mk _ _
  have hρ (k : ℕ) : ρ k ∈ {μ : FiniteMeasure (EuclideanSpace ℝ (Fin n)) |
      μ.mass ≤ C ∧ μ (closedBall 0 1)ᶜ = 0} := by
    refine ⟨?_, (FiniteMeasure.null_iff_toMeasure_null _ _).2 ?_⟩
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, hρν, Measure.restrict_apply_univ]
      exact hν k
    · rw [hρν, Measure.restrict_apply' measurableSet_ball,
        (disjoint_compl_left_iff_subset.2 ball_subset_closedBall).inter_eq, measure_empty]
  -- Prokhorov's theorem on the compact closed ball gives a weakly convergent subsequence.
  obtain ⟨μ, ⟨hμC, hμK⟩, φ, hφ, hlim⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_isCompact C (isCompact_closedBall 0 1)).tendsto_subseq
      hρ
  refine ⟨μ, φ, hφ, hμC, (FiniteMeasure.null_iff_toMeasure_null _ _).1 hμK, fun g => ?_, ?_⟩
  · simpa only [Function.comp_apply, hρν] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hlim g
  -- The Green kernel vanishes off the ball, so it sees only the restrictions.
  refine (((continuous_integral_ballGreenKernelL1 n).tendsto μ).comp hlim).congr fun k => ?_
  rw [Function.comp_apply, Function.comp_apply, hρν]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    ballGreenKernelL1_of_notMem_ball hy

end TauCeti
