/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.MeasureTheory.Measure.RieszCapacity
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.Probability.BrownianMotion.GraphDimension

/-!
# Examples for the dimension of the graph of Brownian motion

Over `[0, 1]` the graph of a real Brownian motion has Hausdorff dimension and both box-counting
dimensions `3 / 2`. The graph over the whole half-line still has Hausdorff dimension `3 / 2`, but
its box-counting dimensions are infinite, so boundedness of the set of times is needed for them.
Over a countable set of times, for instance a single time, the graph has Hausdorff dimension `0`, so
the nonempty interior is needed too.

The expected energy of Lebesgue measure on `[0, 1]`, lifted to the graph, is finite at the exponent
`1.49` and infinite at `3 / 2`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Over `[0, 1]`, all three dimensions of the graph are `3 / 2`. -/
example (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' Icc 0 1) = 3 / 2 ∧
      lowerBoxDim ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' Icc 0 1) = 3 / 2 ∧
      upperBoxDim ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' Icc 0 1) = 3 / 2 := by
  filter_upwards [hB.ae_dimH_graph_eq] with ω hω
  have h := hω (Icc 0 1) ((nonempty_Ioo.2 zero_lt_one).mono
    (interior_maximal Ioo_subset_Icc_self isOpen_Ioo))
  exact ⟨h.1, h.2 (Metric.isBounded_Icc 0 1)⟩

/-- The graph over the whole half-line has Hausdorff dimension `3 / 2` and infinite box-counting
dimensions, so the sets of times must be bounded in the box-counting statement. -/
example (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH (range fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) = 3 / 2 ∧
      lowerBoxDim (range fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) = ∞ ∧
      upperBoxDim (range fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) = ∞ := by
  filter_upwards [hB.ae_dimH_graph_eq] with ω hω
  have hunb : ¬TotallyBounded (range fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) := fun h ↦ by
    obtain ⟨T, hT⟩ := h.isBounded.image_fst.bddAbove
    have := hT (mem_image_of_mem _ (mem_range_self (T.toNNReal + 1)))
    have := Real.le_coe_toNNReal T
    push_cast at *
    linarith
  exact ⟨image_univ ▸ (hω univ (by simp)).1, lowerBoxDim_eq_top_of_not_totallyBounded hunb,
    upperBoxDim_eq_top_of_not_totallyBounded hunb⟩

/-- Over a countable set of times, for instance a single time or the rational times, the graph of
every path has Hausdorff dimension `0`. -/
example {A : Set ℝ≥0} (hA : A.Countable) (ω : Ω) :
    dimH ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' A) = 0 :=
  dimH_countable (hA.image _)

/-- Over a single time, the box-counting dimensions of the graph are `0` too. -/
example (t : ℝ≥0) (ω : Ω) :
    lowerBoxDim ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' {t}) = 0 ∧
      upperBoxDim ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' {t}) = 0 := by
  simp

/-- At the exponent `1.49`, the expected energy of Lebesgue measure on `[0, 1]`, lifted to the
graph, is finite. -/
example (hB : IsBrownianReal B P) :
    ∫⁻ ω, energy 1.49 ((nnvolume.restrict (Icc 0 1)).map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) ∂P < ∞ :=
  (hB.lintegral_energy_map_graph_nnvolume_Icc_lt_top_iff zero_lt_one (by norm_num)).2 (by norm_num)

/-- At the exponent `3 / 2` it is infinite: the energy method reaches exactly the exponents below
the dimension of the graph. -/
example (hB : IsBrownianReal B P) :
    ∫⁻ ω, energy (3 / 2) ((nnvolume.restrict (Icc 0 1)).map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) ∂P =
      ∞ := by
  by_contra h
  simpa using (hB.lintegral_energy_map_graph_nnvolume_Icc_lt_top_iff zero_lt_one
    (by norm_num)).1 (lt_top_iff_ne_top.2 h)
