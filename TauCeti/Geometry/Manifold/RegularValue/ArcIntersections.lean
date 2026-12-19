/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Sard.RegularFibers

/-!
# Regular levels on compact differentiable arcs

Simultaneous regular levels of a scalar function along countably many compact
arcs meet each arc in finitely many points, avoiding the endpoints.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`):
`exists_finite_smoothEdge_level_intersections`.
-/

public section

open Set MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A continuously differentiable scalar function has simultaneous regular levels on compact
arcs, avoiding their endpoints and a prescribed set of Lebesgue measure zero. -/
theorem exists_finite_arc_level_intersections {ι : Type*} [Countable ι]
    (e : ι → ℝ → M) (l r : ι → ℝ) (g : M → ℝ)
    (he : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (e i) (Icc (l i) (r i)))
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 1 g)
    {s : Set ℝ} (hs : volume s = 0) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, c ∉ s ∧ ∀ i,
      g (e i (l i)) ≠ c ∧ g (e i (r i)) ≠ c ∧
      (e i '' Icc (l i) (r i) ∩ g ⁻¹' {c}).Finite ∧
      ∀ t ∈ Ioo (l i) (r i), g (e i t) = c →
        deriv (fun u => g (e i u)) t ≠ 0 := by
  have hcomp (i : ι) : ContDiffOn ℝ 1 (fun t => g (e i t)) (Icc (l i) (r i)) :=
    (hg.comp_contMDiffOn (he i)).contDiffOn
  obtain ⟨c, hc, havoid, hreg⟩ := exists_simultaneous_finite_regular_fibers
    (fun i t => g (e i t)) l r (fun i => (hcomp i).continuousOn)
    (fun i => ((hcomp i).differentiableOn (by simp)).mono Ioo_subset_Icc_self) hs hab
  refine ⟨c, hc, havoid, fun i => ⟨(hreg i).1, (hreg i).2.1, ?_, (hreg i).2.2.2⟩⟩
  apply ((hreg i).2.2.1.image (e i)).subset
  rintro x ⟨⟨t, ht, rfl⟩, hx⟩
  exact ⟨t, ⟨ht, hx⟩, rfl⟩

end TauCeti
