/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.Sard.EqualDimension

/-!
# Simultaneous regular levels for countably many arcs

The equal-dimensional case of Sard's theorem gives values that are regular for every
member of a countable family of maps differentiable at the points of their given domains.
A null set of forbidden levels can be excluded at the same time, allowing
boundary levels to avoid edge endpoints.

This is a prerequisite for the boundary subdivision in Lee, *Introduction to
Riemannian Manifolds*, second edition, Problem 9-5, p. 281.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`):
`exists_simultaneous_finite_regular_fibers`.
-/

public section


open Set MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace TauCeti

/-- Countably many functions continuous on compact intervals and differentiable
on their interiors admit simultaneous regular levels with finite fibers in
every set of positive Lebesgue measure. -/
theorem exists_simultaneous_finite_regular_fibers
    {ι : Type*} [Countable ι] (f : ι → ℝ → ℝ) (l r : ι → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc (l i) (r i)))
    (hd : ∀ i, DifferentiableOn ℝ (f i) (Ioo (l i) (r i)))
    {s T : Set ℝ} (hs : volume s = 0) (hT : volume T ≠ 0) :
    ∃ c ∈ T, c ∉ s ∧ ∀ i,
      f i (l i) ≠ c ∧ f i (r i) ≠ c ∧
      (Icc (l i) (r i) ∩ f i ⁻¹' {c}).Finite ∧
      ∀ t ∈ Ioo (l i) (r i), f i t = c → deriv (f i) t ≠ 0 := by
  classical
  let forbidden := s ∪ (range (fun i => f i (l i)) ∪ range (fun i => f i (r i)))
  have hforbidden : volume forbidden = 0 :=
    measure_union_null hs (measure_union_null ((countable_range _).measure_zero volume)
      ((countable_range _).measure_zero volume))
  obtain ⟨c, hc, havoid, hregular⟩ := volume.exists_simultaneous_regular_value_avoiding_null
    rfl f (fun i ↦ Ioo (l i) (r i)) (fun i ↦ fderiv ℝ (f i))
    (fun i x hx ↦ ((hd i x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt) hforbidden hT
  have hregular' (i : ι) (x : ℝ) (hx : x ∈ Ioo (l i) (r i)) (hfx : f i x = c) :
      deriv (f i) x ≠ 0 := by
    intro hzero
    obtain ⟨y, hy⟩ := hregular i x hx hfx 1
    simp [hzero] at hy
  have hleft (i : ι) : f i (l i) ≠ c := by
    intro h
    apply havoid
    have hmem : f i (l i) ∈ forbidden := Or.inr (Or.inl (mem_range_self i))
    exact h ▸ hmem
  have hright (i : ι) : f i (r i) ≠ c := by
    intro h
    apply havoid
    have hmem : f i (r i) ∈ forbidden := Or.inr (Or.inr (mem_range_self i))
    exact h ▸ hmem
  refine ⟨c, hc, fun hcs => havoid (Or.inl hcs), fun i =>
    ⟨hleft i, hright i, ?_, hregular' i⟩⟩
  apply isCompact_Icc.finite_inter_preimage_of_deriv_ne_zero (hf i)
  intro t ht
  have hft : f i t = c := mem_singleton_iff.mp (mem_preimage.mp ht.2)
  exact hregular' i t ⟨lt_of_le_of_ne ht.1.1 (fun h => hleft i (h ▸ hft)),
    lt_of_le_of_ne ht.1.2 (fun h => hright i (h ▸ hft))⟩ hft

end TauCeti
