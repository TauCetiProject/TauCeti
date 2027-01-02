/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth cutoffs about separated points

On a σ-compact finite-dimensional manifold with a metric, finitely many points at pairwise distance
at least `2 R` have smooth (or `C^n`) cutoffs with values in `[0, 1]`, equal to `1` on the closed
balls of radius `r < R` and vanishing off the open balls of radius `R`. These balls are disjoint, so
the cutoffs add up to at most one
(`TauCeti.exists_contMDiffMap_cutoffs_sum_le_one_of_pairwise_le_dist`).
-/

public section

open Metric Set
open scoped ContDiff Manifold

namespace TauCeti

/-- **Smooth cutoffs about separated points.** Let `z a`, for `a` in a finite set `t`, be points at
pairwise distance at least `2 R` of a σ-compact finite-dimensional manifold with a metric, and let
`r < R`. For every order `n` there are `C^n` functions `f a` with values in `[0, 1]`, equal to `1`
on the closed ball of radius `r` about `z a` and to `0` off the open ball of radius `R`, with
`∑ a ∈ t, f a ≤ 1`. The smooth case is `n = ∞`. -/
theorem exists_contMDiffMap_cutoffs_sum_le_one_of_pairwise_le_dist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [SigmaCompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ∞} {r R : ℝ} (hrR : r < R) {κ : Type*} (t : Finset κ) {z : κ → M}
    (hz : (t : Set κ).Pairwise fun a b ↦ 2 * R ≤ dist (z a) (z b)) :
    ∃ f : κ → C^n⟮I, M; ℝ⟯, (∀ a x, f a x ∈ Icc (0 : ℝ) 1) ∧
      (∀ a, EqOn (f a) 1 (closedBall (z a) r)) ∧ (∀ a, EqOn (f a) 0 (ball (z a) R)ᶜ) ∧
      ∀ x, ∑ a ∈ t, f a x ≤ 1 := by
  choose f hf₀ hf₁ hf using fun a ↦ exists_contMDiffMap_zero_one_of_isClosed I (n := n)
    (s := (ball (z a) R)ᶜ) (t := closedBall (z a) r) isOpen_ball.isClosed_compl
    isClosed_closedBall (disjoint_compl_left_iff_subset.2 (closedBall_subset_ball hrR))
  refine ⟨f, hf, hf₁, hf₀, fun x ↦ ?_⟩
  by_cases hx : ∃ a ∈ t, x ∈ ball (z a) R
  · obtain ⟨a, ha, hxa⟩ := hx
    rw [Finset.sum_eq_single_of_mem a ha fun b hb hba ↦ hf₀ b fun hxb ↦ ?_]
    · exact (hf a x).2
    · linarith [hz ha hb hba.symm, dist_triangle_left (z a) (z b) x, mem_ball.1 hxa,
        mem_ball.1 hxb]
  · push Not at hx
    exact (Finset.sum_eq_zero fun a ha ↦ hf₀ a (hx a ha)).trans_le zero_le_one

end TauCeti
