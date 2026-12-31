/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.OrderInclusion

/-!
# The inclusions `W^{m,p}(V) → W^{k,p}(V)` for `k ≤ m`

Let `V → M` be a real vector bundle with finite-dimensional model fibre and a finite bundle atlas
`A`. For `k ≤ m` the bounded operator `TauCeti.SectionChartData.orderInclusionL` of the chart data
of `A` regards a Sobolev section of `V` of order `m` as one of order `k`. This file describes it
through the sections of `V` which represent an element.

## Main results

* `TauCeti.SobolevSection.represents_orderInclusionL_iff`: an element and its image are represented
  by the same sections.
-/

public section

open Bundle MeasureTheory
open scoped ENNReal

universe u

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k m : ℕ}

/-- A Sobolev section and its image under the inclusion into a space of lower order are represented
by the same sections. -/
@[simp]
theorem represents_orderInclusionL_iff (h : k ≤ m) {w : SobolevSection A μ p m} {s : ∀ x, V x} :
    Represents (A.sectionChartData.orderInclusionL μ p h w) s ↔ w.Represents s :=
  forall_congr' fun i ↦ by rw [SectionChartData.chartValueL_orderInclusionL]

end TauCeti.SobolevSection
