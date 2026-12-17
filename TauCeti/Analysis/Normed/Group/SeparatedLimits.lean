/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Completeness
public import Mathlib.Order.Filter.Prod

/-!
# Limits of sums with independent indices

In a complete seminormed additive commutative group, convergence of `u a + v b` as the
indices tend independently to nontrivial filters forces both summands to converge.
This separates the two ends of an ordered series indexed by the integers.
-/

public section

open Filter Topology

/-- If a sum with independent indices converges in a complete seminormed additive commutative
group, both summands converge and their limits add to the given limit. -/
theorem Filter.Tendsto.exists_tendsto_add_prod {α β G : Type*} [SeminormedAddCommGroup G]
    [CompleteSpace G] {l : Filter α} {k : Filter β} [NeBot l] [NeBot k]
    {u : α → G} {v : β → G} {w : G}
    (h : Tendsto (fun p : α × β ↦ u p.1 + v p.2) (l ×ˢ k) (𝓝 w)) :
    ∃ x y, Tendsto u l (𝓝 x) ∧ Tendsto v k (𝓝 y) ∧ x + y = w := by
  have hu : Cauchy (map u l) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
      ((Metric.tendsto_nhds.1 h) (ε / 2) (half_pos hε))
    obtain ⟨b, hb⟩ := hQ.exists
    refine ⟨u '' {a | P a}, image_mem_map hP, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    calc
      dist (u a) (u a') = dist (u a + v b) (u a' + v b) := (dist_add_right _ _ _).symm
      _ ≤ dist (u a + v b) w + dist (u a' + v b) w := dist_triangle_right _ _ _
      _ < ε := by linarith [hPQ ha hb, hPQ ha' hb]
  obtain ⟨x, hx⟩ := cauchy_map_iff_exists_tendsto.1 hu
  have hv : Tendsto v k (𝓝 (w - x)) := by
    have hv' := h.sub (hx.comp tendsto_fst)
    simp only [Function.comp_apply, add_sub_cancel_left] at hv'
    rw [← map_snd_prod l k]
    exact tendsto_map'_iff.2 hv'
  exact ⟨x, w - x, hx, hv, by abel⟩
