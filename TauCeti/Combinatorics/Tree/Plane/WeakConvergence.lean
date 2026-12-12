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

* `TauCeti.tendsto_integral_iff_truncate`: for a sequence of probability measures, convergence of
  integrals of all bounded continuous real functions is equivalent to convergence of every
  truncation-cylinder probability.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé-Galton-Watson trees and their local
  limits*, arXiv:1506.05571v3, §3.1.1, equations (21)–(22), p. 15.
-/

public section

namespace TauCeti

open Filter Topology MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LocallyFiniteTree

/-- Nonempty intersections of truncation cylinders are truncation cylinders at the larger cutoff.
A tree in the intersection supplies the label at that cutoff. -/
private theorem isPiSystem_range_setOf_truncate_eq :
    IsPiSystem (Set.range fun p : ℕ × PlaneTree Unit ↦
      {T : LocallyFiniteTree | T.truncate p.1 = p.2}) := by
  rintro _ ⟨⟨h, t⟩, rfl⟩ _ ⟨⟨k, s⟩, rfl⟩ ⟨T, hTt, hTs⟩
  refine ⟨⟨max h k, T.truncate (max h k)⟩, ?_⟩
  apply Set.ext
  intro U
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  symm
  constructor
  · rintro ⟨hUt, hUs⟩
    rcases le_total h k with hk | hk
    · simpa [max_eq_right hk] using hUs.trans hTs.symm
    · simpa [max_eq_left hk] using hUt.trans hTt.symm
  · intro hU
    exact ⟨(truncate_eq_truncate_of_le (le_max_left h k) hU).trans hTt,
      (truncate_eq_truncate_of_le (le_max_right h k) hU).trans hTs⟩

/-- Cylinder convergence with values in `ProbabilityMeasure` implies weak convergence. -/
private theorem tendsto_probabilityMeasure_of_tendsto_truncate
    (μ : ℕ → ProbabilityMeasure LocallyFiniteTree) (μ₀ : ProbabilityMeasure LocallyFiniteTree)
    (h : ∀ (h : ℕ) (t : PlaneTree Unit),
      Tendsto (fun n : ℕ ↦ μ n {T : LocallyFiniteTree | T.truncate h = t}) atTop
        (𝓝 (μ₀ {T : LocallyFiniteTree | T.truncate h = t}))) :
    Tendsto μ atTop (𝓝 μ₀) := by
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

/-- **Convergence in distribution through truncations** (Abraham–Delmas, (21)–(22)): probability
measures on locally finite plane trees converge in distribution exactly when the probabilities of
every truncation cylinder `{T | T.truncate h = t}` converge. -/
theorem tendsto_integral_iff_truncate (μ : ℕ → Measure LocallyFiniteTree)
    (μ₀ : Measure LocallyFiniteTree) [∀ n : ℕ, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure μ₀] :
    (∀ g : LocallyFiniteTree →ᵇ ℝ,
        Tendsto (fun n : ℕ ↦ ∫ T, g T ∂(μ n)) atTop (𝓝 (∫ T, g T ∂μ₀))) ↔
      ∀ (h : ℕ) (t : PlaneTree Unit),
        Tendsto (fun n : ℕ ↦ μ n {T : LocallyFiniteTree | T.truncate h = t}) atTop
          (𝓝 (μ₀ {T : LocallyFiniteTree | T.truncate h = t})) := by
  constructor
  · intro h height t
    have hweak : Tendsto (fun n ↦ (μ n).toProbabilityMeasure) atTop
        (𝓝 μ₀.toProbabilityMeasure) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro g
      simpa only [Measure.coe_toProbabilityMeasure] using h g
    have hnn := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak
      (LocallyFiniteTree.isClopen_setOf_truncate_eq height t)
    have he := ENNReal.tendsto_coe.2 hnn
    simpa only [Measure.coe_toProbabilityMeasure,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using he
  · intro h
    have hcyl : ∀ (height : ℕ) (t : PlaneTree Unit),
        Tendsto (fun n : ℕ ↦ (μ n).toProbabilityMeasure
          {T : LocallyFiniteTree | T.truncate height = t}) atTop
          (𝓝 (μ₀.toProbabilityMeasure {T : LocallyFiniteTree | T.truncate height = t})) := by
      intro height t
      have he : Tendsto (fun n : ℕ ↦ ((μ n).toProbabilityMeasure : Measure LocallyFiniteTree)
          {T : LocallyFiniteTree | T.truncate height = t}) atTop
          (𝓝 ((μ₀.toProbabilityMeasure : Measure LocallyFiniteTree)
            {T : LocallyFiniteTree | T.truncate height = t})) := by
        simpa only [Measure.coe_toProbabilityMeasure] using h height t
      simpa only [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ENNReal.tendsto_coe] using he
    have hweak := LocallyFiniteTree.tendsto_probabilityMeasure_of_tendsto_truncate
      (fun n ↦ (μ n).toProbabilityMeasure) μ₀.toProbabilityMeasure hcyl
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hweak
    intro g
    simpa only [Measure.coe_toProbabilityMeasure] using hweak g

end TauCeti
