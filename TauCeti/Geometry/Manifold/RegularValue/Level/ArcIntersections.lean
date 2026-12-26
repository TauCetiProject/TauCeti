/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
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
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A scalar function differentiable along compact arcs has simultaneous regular levels
avoiding their endpoints and a prescribed set of Lebesgue measure zero. Each arc need only
be continuous on its closed interval and differentiable in its interior. -/
theorem exists_simultaneous_regular_level_along_arcs_finite_inter {ι : Type*} [Countable ι]
    (e : ι → ℝ → M) (l r : ι → ℝ) (g : M → ℝ)
    (he : ∀ i, ContinuousOn (e i) (Icc (l i) (r i)))
    (hed : ∀ i, MDifferentiableOn 𝓘(ℝ, ℝ) I (e i) (Ioo (l i) (r i)))
    (hg : ∀ i, ContinuousOn g (e i '' Icc (l i) (r i)))
    (hgd : ∀ i, MDifferentiableOn I 𝓘(ℝ, ℝ) g (e i '' Ioo (l i) (r i)))
    {s T : Set ℝ} (hs : volume s = 0) (hT : volume T ≠ 0) :
    ∃ c ∈ T, c ∉ s ∧ ∀ i,
      g (e i (l i)) ≠ c ∧ g (e i (r i)) ≠ c ∧
      (e i '' Icc (l i) (r i) ∩ g ⁻¹' {c}).Finite ∧
      ∀ t ∈ Ioo (l i) (r i), g (e i t) = c →
        deriv (fun u => g (e i u)) t ≠ 0 := by
  have hcomp (i : ι) : DifferentiableOn ℝ (fun t => g (e i t)) (Ioo (l i) (r i)) :=
    mdifferentiableOn_iff_differentiableOn.mp
      ((hgd i).comp (hed i) (fun t ht => mem_image_of_mem (e i) ht))
  obtain ⟨c, hc, havoid, hreg⟩ := exists_simultaneous_finite_regular_fibers
    (fun i t => g (e i t)) l r (fun i => (hg i).comp (he i) fun t ht => mem_image_of_mem (e i) ht)
    hcomp hs hT
  refine ⟨c, hc, havoid, fun i => ⟨(hreg i).1, (hreg i).2.1, ?_, (hreg i).2.2.2⟩⟩
  rw [← image_inter_preimage, ← preimage_comp]
  exact (hreg i).2.2.1.image (e i)

end TauCeti
