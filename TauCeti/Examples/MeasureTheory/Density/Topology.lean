/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.Density.Topology.Baire
import TauCeti.MeasureTheory.Density.Topology.Normal

/-!
# Regression examples: the density topology of the real line

These examples instantiate the density topology for Lebesgue measure on `ℝ` and exercise it on
concrete sets:

* the density topology of `ℝ` is strictly finer than the usual topology, is a Hausdorff Baire
  space, and is neither separable nor normal;
* every set of rational numbers is closed in the density topology, and the irrational numbers
  together with `0` form a neighbourhood of `0`, although they are not one in the usual topology;
* the half-line `[0, ∞)` is not density-open: it fills half of every ball about `0`, so `0` is
  not a density point of it. With one-sided balls in place of centred ones, it would be.
-/

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal

example : densityTopology < (inferInstance : TopologicalSpace ℝ) := densityTopology_lt

example : @T2Space ℝ densityTopology := t2Space_densityTopology

example : @BaireSpace ℝ densityTopology := baireSpace_densityTopology

example : ¬ @TopologicalSpace.SeparableSpace ℝ densityTopology := not_separableSpace_densityTopology

example : ¬ @NormalSpace ℝ densityTopology := not_normalSpace_densityTopology

-- Every set of rational numbers is closed in the density topology.
example (s : Set ℚ) : IsClosed[densityTopology] ((↑) '' s : Set ℝ) :=
  isClosed_densityTopology_of_measure_eq_zero ((s.to_countable.image _).measure_zero volume)

-- The irrational numbers together with `0` form a neighbourhood of `0` for the density topology ...
example : insert 0 {x | Irrational x} ∈ @nhds ℝ densityTopology 0 := by
  refine mem_nhds_densityTopology_iff.2 ⟨mem_insert _ _, isDensityPoint_iff.2 ?_⟩
  refine hasDensityZeroAt_of_measure_eq_zero (measure_mono_null ?_
    ((countable_range ((↑) : ℚ → ℝ)).measure_zero volume)) 0
  intro x hx
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational fun hirr =>
    hx (mem_insert_of_mem 0 (mem_ofPred.2 hirr))
  exact mem_range_self q

-- ... but not for the usual topology.
example : insert 0 {x | Irrational x} ∉ 𝓝 (0 : ℝ) := by
  intro h
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hq : (q : ℝ) ∈ insert 0 {x : ℝ | Irrational x} :=
    hsub (by rwa [mem_ball, dist_zero_right, Real.norm_of_nonneg hq0.le])
  rcases mem_insert_iff.1 hq with hq | hirr
  · exact hq0.ne' hq
  · exact q.not_irrational (mem_ofPred.1 hirr)

-- The half-line `[0, ∞)` is not density-open: its complement has density `1 / 2` at `0`.
example : ¬ IsDensityOpen (Ici (0 : ℝ)) := by
  intro h
  have h0 : HasDensityAt volume (Ici (0 : ℝ))ᶜ 0 0 :=
    isDensityPoint_iff.1 (h.isDensityPoint self_mem_Ici)
  have hhalf : HasDensityAt volume (Ici (0 : ℝ))ᶜ 0 (1 / 2) := by
    refine hasDensityAt_iff.2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hinter : (Ici (0 : ℝ))ᶜ ∩ closedBall 0 r = Ico (-r) 0 := by
      ext y
      simp only [compl_Ici, Real.closedBall_eq_Icc, mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_, ?_⟩ <;> linarith
    rw [hinter, Real.volume_Ico, Real.volume_closedBall,
      ← ENNReal.ofReal_div_of_pos (by positivity),
      show (0 - -r) / (2 * r) = 1 / 2 by field_simp; ring,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  exact (ENNReal.half_pos one_ne_zero).ne (h0.unique hhalf)
