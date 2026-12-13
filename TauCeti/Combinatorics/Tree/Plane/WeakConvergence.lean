/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.LocalTopology
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence of locally finite plane-tree laws

This module characterizes weak convergence of probability measures on locally finite plane trees by
convergence on truncation cylinders. The local topology is developed separately in
`TauCeti.Combinatorics.Tree.Plane.LocalTopology`; this module adds the measure-theoretic interface.

## Main statement

* `TauCeti.tendsto_integral_iff_truncate`: for probability measures indexed by a countably
  generated filter, convergence of integrals of all bounded continuous real functions is
  equivalent to convergence of every truncation-cylinder probability. Specializing to `atTop`
  gives the sequence statement.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé-Galton-Watson trees and their local
  limits*, arXiv:1506.05571v3, §3.1.1, equations (21)–(22), p. 15.
-/

public section

namespace TauCeti

open Filter Topology MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LocallyFiniteTree

/-- Cylinder convergence with values in `ProbabilityMeasure` implies weak convergence. -/
private theorem tendsto_probabilityMeasure_of_tendsto_truncate
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ProbabilityMeasure LocallyFiniteTree) (μ₀ : ProbabilityMeasure LocallyFiniteTree)
    (h : ∀ (h : ℕ) (t : PlaneTree Unit),
      Tendsto (fun i : ι ↦ μ i {T : LocallyFiniteTree | T.truncate h = t}) l
        (𝓝 (μ₀ {T : LocallyFiniteTree | T.truncate h = t}))) :
    Tendsto μ l (𝓝 μ₀) := by
  apply isPiSystem_range_setOf_truncate_eq.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨⟨h, t⟩, rfl⟩
    exact (isClopen_setOf_truncate_eq h t).2.measurableSet
  · intro u hu T hT
    have hb := countable_and_isTopologicalBasis_range_setOf_truncate_eq.2
    obtain ⟨s, hs, hTs, hsu⟩ := hb.isOpen_iff.1 hu T hT
    exact ⟨s, hs, (hb.isOpen hs).mem_nhds hTs, hsu⟩
  · rintro _ ⟨⟨height, t⟩, rfl⟩
    exact h height t

end LocallyFiniteTree

/-- Integral convergence of raw probability laws is weak convergence of their bundled
`ProbabilityMeasure` counterparts. -/
private theorem tendsto_integral_toProbabilityMeasure_iff
    {ι : Type*} {l : Filter ι} (μ : ι → Measure LocallyFiniteTree)
    (μ₀ : Measure LocallyFiniteTree) [∀ i : ι, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure μ₀] :
    (∀ g : LocallyFiniteTree →ᵇ ℝ,
        Tendsto (fun i : ι ↦ ∫ T, g T ∂(μ i)) l (𝓝 (∫ T, g T ∂μ₀))) ↔
      Tendsto (fun i ↦ (μ i).toProbabilityMeasure) l (𝓝 μ₀.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [Measure.coe_toProbabilityMeasure]

/-- Convergence of `ℝ≥0∞`-valued cylinder probabilities for raw laws is convergence of the
corresponding `ProbabilityMeasure` cylinder probabilities. -/
private theorem tendsto_truncate_toProbabilityMeasure_iff
    {ι : Type*} {l : Filter ι} (μ : ι → Measure LocallyFiniteTree)
    (μ₀ : Measure LocallyFiniteTree) [∀ i : ι, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure μ₀] :
    (∀ (h : ℕ) (t : PlaneTree Unit),
        Tendsto (fun i : ι ↦ μ i {T : LocallyFiniteTree | T.truncate h = t}) l
          (𝓝 (μ₀ {T : LocallyFiniteTree | T.truncate h = t}))) ↔
      ∀ (h : ℕ) (t : PlaneTree Unit),
        Tendsto (fun i : ι ↦ (μ i).toProbabilityMeasure
          {T : LocallyFiniteTree | T.truncate h = t}) l
          (𝓝 (μ₀.toProbabilityMeasure {T : LocallyFiniteTree | T.truncate h = t})) := by
  constructor
  · intro h height t
    have he : Tendsto (fun i : ι ↦ ((μ i).toProbabilityMeasure : Measure LocallyFiniteTree)
        {T : LocallyFiniteTree | T.truncate height = t}) l
        (𝓝 ((μ₀.toProbabilityMeasure : Measure LocallyFiniteTree)
          {T : LocallyFiniteTree | T.truncate height = t})) := by
      simpa only [Measure.coe_toProbabilityMeasure] using h height t
    simpa only [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.tendsto_coe] using he
  · intro h height t
    have he := ENNReal.tendsto_coe.2 (h height t)
    simpa only [Measure.coe_toProbabilityMeasure,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using he

/-- **Convergence in distribution through truncations** (Abraham–Delmas, (21)–(22)): probability
measures on locally finite plane trees converge in distribution exactly when the probabilities of
every truncation cylinder `{T | T.truncate h = t}` converge along a countably generated filter.
The filter `atTop` recovers the sequence formulation. -/
theorem tendsto_integral_iff_truncate {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → Measure LocallyFiniteTree) (μ₀ : Measure LocallyFiniteTree)
    [∀ i : ι, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure μ₀] :
    (∀ g : LocallyFiniteTree →ᵇ ℝ,
        Tendsto (fun i : ι ↦ ∫ T, g T ∂(μ i)) l (𝓝 (∫ T, g T ∂μ₀))) ↔
      ∀ (h : ℕ) (t : PlaneTree Unit),
        Tendsto (fun i : ι ↦ μ i {T : LocallyFiniteTree | T.truncate h = t}) l
          (𝓝 (μ₀ {T : LocallyFiniteTree | T.truncate h = t})) := by
  rw [tendsto_integral_toProbabilityMeasure_iff, tendsto_truncate_toProbabilityMeasure_iff]
  constructor
  · intro h height t
    exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h
      (LocallyFiniteTree.isClopen_setOf_truncate_eq height t)
  · exact LocallyFiniteTree.tendsto_probabilityMeasure_of_tendsto_truncate _ _

end TauCeti
