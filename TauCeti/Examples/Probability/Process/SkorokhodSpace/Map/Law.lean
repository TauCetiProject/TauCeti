/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Continuous
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Map.Law
import TauCeti.Topology.Compactification.OnePoint.Nhds
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Checks: càdlàg paths in the one-point compactification

These examples apply `TauCeti.Probability.Process.SkorokhodSpace.Map.Law` to the inclusion of a
locally compact second countable metric space `E` in its one-point compactification `OnePoint E`,
with the metric `metrizableSpaceMetric (OnePoint E)`:

* the càdlàg paths in `E` embed into those in `OnePoint E`, and form a Borel set there;
* random paths in `E` whose laws are tight as laws of paths in `OnePoint E`, and whose
  finite-dimensional laws converge to those of a random path in `E`, converge in law in `E`.

The constant real paths `n` show what can fail. Their compositions with any bounded continuous
function have tight laws, but their own laws are not tight: a tightness criterion through test
functions needs compact containment. In the one-point compactification they converge to the constant
path at `∞`, which is not the image of a real path, so the limit in the second item must be assumed
to have its paths in `E`.
-/

open Filter MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction NNReal OnePoint

namespace TauCeti.Examples.SkorokhodMap

section OnePoint

variable {E : Type*} [MetricSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]

-- The càdlàg paths in `E` embed into those in the one-point compactification.
example : letI := metrizableSpaceMetric (OnePoint E)
    IsEmbedding (Cadlag.map ((↑) : E → OnePoint E)) :=
  letI := metrizableSpaceMetric (OnePoint E)
  OnePoint.isOpenEmbedding_coe.isEmbedding.cadlagMap

-- They form a Borel set of paths there.
example : letI := metrizableSpaceMetric (OnePoint E)
    MeasurableSet (range (Cadlag.map ((↑) : E → OnePoint E))) := by
  let := metrizableSpaceMetric (OnePoint E)
  have : PolishSpace E := polishSpace_of_weaklyLocallyCompactSpace E
  exact (OnePoint.continuous_coe.measurableEmbedding_cadlagMap
    OnePoint.coe_injective).measurableSet_range

-- Tightness in the one-point compactification and convergence of the finite-dimensional laws to
-- those of a random path in `E` give convergence in law in `E`.
example [MeasurableSpace E] [BorelSpace E] {Ω : ℕ → Type*} {_ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*}
    {_ : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ∀ n, Ω n → Cadlag E} {Z : Ω' → Cadlag E}
    (htight : letI := metrizableSpaceMetric (OnePoint E)
      IsTightMeasureSet (range fun n ↦ (μ n).map fun ω ↦ Cadlag.map ((↑) : E → OnePoint E) (X n ω)))
    {S : Set ℝ≥0} (hS : Dense S)
    (hfdd : ∀ J : Finset ℝ≥0, ↑J ⊆ S →
      TendstoInDistribution (fun n ω (t : J) ↦ X n ω t) atTop (fun ω (t : J) ↦ Z ω t) μ μ') :
    TendstoInDistribution X atTop Z μ μ' :=
  letI := metrizableSpaceMetric (OnePoint E)
  OnePoint.isOpenEmbedding_coe.isInducing.tendstoInDistribution_of_isTight_cadlagMap
    htight hS hfdd

end OnePoint

-- For every bounded continuous `f`, the images under `f` of the constant paths `n` have tight laws.
example (f : ℝ →ᵇ ℝ) : IsTightMeasureSet
    (range fun n : ℕ ↦ (Measure.dirac (Cadlag.const (n : ℝ))).map (Cadlag.map f)) := by
  -- The constant paths with values in the ball of radius `‖f‖` form a compact set.
  have hK := (isCompact_closedBall (0 : ℝ) ‖f‖).image
    (Cadlag.isClosedEmbedding_ofContinuous.continuous.comp
      (ContinuousMap.continuous_const' (X := ℝ≥0)))
  simp only [Measure.map_dirac' f.continuous.cadlagMap.measurable, Cadlag.map_const]
  refine isTightMeasureSet_range_dirac_iff.2 ⟨_, hK, fun n ↦ ⟨f n, ?_, ?_⟩⟩
  · simpa using f.norm_coe_le_norm n
  · simp

-- The laws of the constant paths `n` themselves are not tight.
example : ¬IsTightMeasureSet
    (range fun n : ℕ ↦ Measure.dirac (Cadlag.const (n : ℝ))) := by
  intro h
  obtain ⟨K, hK, hmem⟩ := isTightMeasureSet_range_dirac_iff.1 h
  obtain ⟨C, hC⟩ := (hK.image Cadlag.continuous_eval_zero).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact (hC _ (mem_image_of_mem _ (hmem n))).not_gt (by simpa using hn)

-- In the one-point compactification, the constant paths `n` converge to the constant path at `∞`,
-- which is not the image of a path in `ℝ`.
example : letI := metrizableSpaceMetric (OnePoint ℝ)
    Tendsto (fun n : ℕ ↦ Cadlag.map ((↑) : ℝ → OnePoint ℝ) (Cadlag.const n)) atTop
      (𝓝 (Cadlag.const ∞)) ∧
    Cadlag.const ∞ ∉ range (Cadlag.map ((↑) : ℝ → OnePoint ℝ)) := by
  let := metrizableSpaceMetric (OnePoint ℝ)
  constructor
  · simp only [Cadlag.map_const]
    simp only [← Cadlag.ofContinuous_const]
    exact ((Cadlag.isClosedEmbedding_ofContinuous.continuous.comp
      ContinuousMap.continuous_const').tendsto _).comp
        (tendsto_coe_infty_of_tendsto_cobounded tendsto_natCast_atTop_cobounded)
  · rintro ⟨x, hx⟩
    have h0 := DFunLike.congr_fun hx 0
    rw [Cadlag.map_apply x OnePoint.continuous_coe, Cadlag.const_apply] at h0
    exact OnePoint.coe_ne_infty _ h0

end TauCeti.Examples.SkorokhodMap
