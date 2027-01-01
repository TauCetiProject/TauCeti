/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.Probability.ConditionalProbability

/-!
# The uniform law on a box

The coordinates of a uniform random point of the box `∏ i, [a i, b i]` of `EuclideanSpace ℝ ι` are
independent, and the `i`-th one is uniform on `[a i, b i]`
(`TauCeti.Probability.cond_euclideanSpace_forall_mem_Icc`). This reduces the moments of the uniform
law on a box, for instance on a cube, to those of the one-dimensional uniform law.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- Conditioning Lebesgue measure on a closed interval or on the half-open one gives the same
measure. -/
theorem cond_volume_Icc (a b : ℝ) : volume[|Icc a b] = uniformMeasure a b := by
  rw [uniformMeasure_def, ProbabilityTheory.cond, ProbabilityTheory.cond,
    restrict_Ioc_eq_restrict_Icc, Real.volume_Icc, Real.volume_Ioc]

/-- **The uniform law on a box is a product.** Lebesgue measure of `EuclideanSpace ℝ ι` conditioned
on the box of the points `x` with `x i ∈ [a i, b i]` for all `i` is the product of the uniform laws
of the intervals. If some interval is degenerate, both measures are zero. -/
theorem cond_euclideanSpace_forall_mem_Icc {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    volume[|{x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Icc (a i) (b i)}] =
      (Measure.pi fun i ↦ uniformMeasure (a i) (b i)).map (WithLp.toLp 2) := by
  have hbox : MeasurableSet (univ.pi fun i ↦ Icc (a i) (b i)) := .univ_pi fun _ ↦ measurableSet_Icc
  have hpre : WithLp.toLp 2 ⁻¹' {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Icc (a i) (b i)} =
      univ.pi fun i ↦ Icc (a i) (b i) := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi]
  have hvol := PiLp.volume_preserving_toLp ι
  -- Restrict the factors to the intervals, to make them finite measures.
  have hpi : (volume : Measure (ι → ℝ))[|univ.pi fun i ↦ Icc (a i) (b i)] =
      Measure.pi fun i ↦ uniformMeasure (a i) (b i) := by
    have h := cond_pi_univ_pi (fun i ↦ volume.restrict (Icc (a i) (b i)))
      fun i ↦ measurableSet_Icc (a := a i) (b := b i)
    simpa only [← Measure.restrict_pi_pi, ← volume_pi, ProbabilityTheory.cond,
      Measure.restrict_apply_self, Measure.restrict_restrict hbox,
      Measure.restrict_restrict measurableSet_Icc, inter_self, ← cond_volume_Icc] using h
  rw [← hpi, ← hpre, ← hvol.map_eq]
  exact ((MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding.map_cond_preimage _).symm

end TauCeti.Probability
