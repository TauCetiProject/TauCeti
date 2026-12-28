/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QuadraticSums.Covariation
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim

/-!
# Examples: covariation of unit steps along uniform grids

Along uniform grids of `[s, t]`, the sums of the products of the increments of two càdlàg paths, one
of them of bounded variation, converge to the sum of the products of their jumps in `(s, t]`. These
examples evaluate both sides for the unit steps `1_{[c, ∞)}`. For `c > 0` such a step has a jump of
size `1` at `c` and no other jump, and for `c = 0` it is constant and has no jumps.

* The covariation of `1_{[c, ∞)}` and `1_{[d, ∞)}` over `(s, t]` is `1` if `c = d ∈ (s, t]`, and `0`
  otherwise. Only common jumps count.
* For `f = g = 1_{[c, ∞)}` and `s < c ≤ t`, every grid sum over `[s, t]` is equal to `1`, as exactly
  one cell contains the time `c`. The case `c = 1` on `[0, 2]` is spelled out.
* For `f = 1_{[1, ∞)}` and `g = 1_{[1/2, ∞)}` on `[0, 2]`, the two jumps lie in one cell of the grid
  with a single cell. The grid sum is then `1`, although the limit is `0`: the grid sums vanish only
  once the mesh separates the jumps.
* For `s = t` the grid sums and the limit are `0`.

## References

* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités,
  Lecture Notes in Mathematics 307, Springer, 1973, Chapitre I, translated by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 2.1.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace TauCeti.Examples.Covariation

/-- **Covariation of two unit steps.** The sum over `(s, t]` of the products of the jumps of
`1_{[c, ∞)}` and `1_{[d, ∞)}` is `1` if both jump at the same time `c = d` in `(s, t]`, and `0`
otherwise. -/
theorem _root_.NNReal.tsum_jump_mul_jump_indicator_Ici (c d s t : ℝ≥0) :
    ∑' u : Ioc s t, ((Ici c).indicator (1 : ℝ≥0 → ℝ) u - leftLim ((Ici c).indicator 1) (u : ℝ≥0)) *
        ((Ici d).indicator (1 : ℝ≥0 → ℝ) u - leftLim ((Ici d).indicator 1) (u : ℝ≥0)) =
      if c = d ∧ c ∈ Ioc s t then 1 else 0 := by
  have hjump (u : Ioc s t) (e : ℝ≥0) :
      (Ici e).indicator (1 : ℝ≥0 → ℝ) u - leftLim ((Ici e).indicator 1) (u : ℝ≥0) =
        if (u : ℝ≥0) = e then 1 else 0 := by
    have : (𝓝[<] (u : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, u.property.1⟩
    have hstep : (Ici e).indicator (1 : ℝ≥0 → ℝ) = fun t ↦ if e ≤ t then 1 else 0 :=
      funext fun t ↦ by simp [indicator_apply]
    rw [hstep, ite_le_sub_leftLim, sub_zero]
  simp only [hjump]
  split_ifs with h
  · obtain ⟨rfl, hc⟩ := h
    rw [tsum_eq_single ⟨c, hc⟩ fun u hu ↦ by simp [Subtype.ext_iff.not.1 hu]]
    simp
  · refine (tsum_congr fun u ↦ ?_).trans tsum_zero
    by_cases huc : (u : ℝ≥0) = c
    · have hcd : c ≠ d := fun hcd ↦ h ⟨hcd, huc ▸ u.property⟩
      simp [huc, hcd]
    · simp [huc]

/-- Along the uniform grids of `[s, t]`, the sums of the products of the increments of
`1_{[c, ∞)}` and `1_{[d, ∞)}` converge to `1` if `c = d ∈ (s, t]`, and to `0` otherwise. -/
theorem _root_.NNReal.tendsto_sum_mul_grid_indicator_Ici (c d s t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((Ici c).indicator (1 : ℝ≥0 → ℝ) (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
            (Ici c).indicator 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
          ((Ici d).indicator 1 (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
            (Ici d).indicator 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))))
      atTop (𝓝 (if c = d ∧ c ∈ Ioc s t then 1 else 0)) := by
  have hcadlag (e : ℝ≥0) : IsCadlag ((Ici e).indicator (1 : ℝ≥0 → ℝ)) := by
    convert isCadlag_ite_le e (1 : ℝ) 0 using 2 with t
    simp [indicator_apply]
  have hc : BoundedVariationOn ((Ici c).indicator (1 : ℝ≥0 → ℝ)) (Icc s t) :=
    ((ordConnected_Ici.eVariationOn_indicator_one_le_two _).trans_lt ENNReal.ofNat_lt_top).ne
  rw [← c.tsum_jump_mul_jump_indicator_Ici d s t]
  exact hc.tendsto_sum_mul_grid (hcadlag c) (hcadlag d)

/-- The square of an increment of a unit step is the increment, so along any nondecreasing times
`u 0 ≤ u 1 ≤ ⋯` the sum of the squared increments is the total increment. -/
theorem _root_.NNReal.sum_sub_mul_sub_indicator_Ici (c : ℝ≥0) {u : ℕ → ℝ≥0} (hu : Monotone u)
    (n : ℕ) :
    ∑ k ∈ Finset.range n,
        ((Ici c).indicator (1 : ℝ≥0 → ℝ) (u (k + 1)) - (Ici c).indicator 1 (u k)) *
          ((Ici c).indicator 1 (u (k + 1)) - (Ici c).indicator 1 (u k)) =
      (Ici c).indicator 1 (u n) - (Ici c).indicator 1 (u 0) := by
  rw [← Finset.sum_range_sub fun k ↦ (Ici c).indicator (1 : ℝ≥0 → ℝ) (u k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : c ≤ u k
  · simp [h, h.trans (hu k.le_succ)]
  · by_cases h' : c ≤ u (k + 1) <;> simp [h, h']

/-- **Exactly one cell contains the jump.** For `s < c ≤ t` the squared increments of `1_{[c, ∞)}`
add up to `1` over every uniform grid of `[s, t]`. -/
theorem _root_.NNReal.sum_mul_self_grid_indicator_Ici {c s t : ℝ≥0} (hs : s < c) (ht : c ≤ t)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((Ici c).indicator (1 : ℝ≥0 → ℝ) (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
            (Ici c).indicator 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
          ((Ici c).indicator 1 (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
            (Ici c).indicator 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) = 1 := by
  have hu : Monotone fun k : ℕ ↦ s + ((k : ℝ≥0) / (n + 1)) * (t - s) := fun a b hab ↦ by
    dsimp only
    gcongr
  have hn : (n + 1 : ℝ≥0) ≠ 0 := by positivity
  simpa [hn, add_tsub_cancel_of_le (hs.le.trans ht), ht, hs.not_ge] using
    NNReal.sum_sub_mul_sub_indicator_Ici c hu (n + 1)

/-- **A common jump.** For `f = g = 1_{[1, ∞)}` on `[0, 2]`, every grid sum is `1`: exactly one cell
of the grid contains the time `1`. -/
example (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((Ici 1).indicator (1 : ℝ≥0 → ℝ) (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
            (Ici 1).indicator 1 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0))) *
          ((Ici 1).indicator 1 (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
            (Ici 1).indicator 1 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0))) = 1 :=
  NNReal.sum_mul_self_grid_indicator_Ici zero_lt_one one_le_two n

/-- The limit of these grid sums, the sum of the products of the jumps in `(0, 2]`, is
`Δf_1 Δg_1 = 1` as well. -/
example : ∑' u : Ioc (0 : ℝ≥0) 2,
    ((Ici 1).indicator (1 : ℝ≥0 → ℝ) u - leftLim ((Ici 1).indicator 1) (u : ℝ≥0)) *
      ((Ici 1).indicator (1 : ℝ≥0 → ℝ) u - leftLim ((Ici 1).indicator 1) (u : ℝ≥0)) = 1 := by
  rw [NNReal.tsum_jump_mul_jump_indicator_Ici, ite_eq_left ⟨rfl, by simp⟩]

/-- **Distinct jumps, one cell.** For `f = 1_{[1, ∞)}` and `g = 1_{[1/2, ∞)}` the grid of `[0, 2]`
with the single cell `(0, 2]` does not separate the two jumps, and the product of the increments is
`1`. -/
example :
    ((Ici 1).indicator (1 : ℝ≥0 → ℝ) 2 - (Ici 1).indicator (1 : ℝ≥0 → ℝ) 0) *
      ((Ici (1 / 2)).indicator (1 : ℝ≥0 → ℝ) 2 - (Ici (1 / 2)).indicator (1 : ℝ≥0 → ℝ) 0) = 1 := by
  have h2 : (1 / 2 : ℝ≥0) ≤ 2 := (half_le_self zero_le_one).trans one_le_two
  have h0 : ¬ (1 / 2 : ℝ≥0) ≤ 0 := (half_pos one_pos).not_ge
  rw [indicator_of_mem (mem_Ici.2 h2), indicator_of_notMem (mt mem_Ici.1 h0)]
  simp

/-- **Distinct jumps, fine grids.** Along the uniform grids of `[0, 2]`, the sums of the products of
the increments of `1_{[1, ∞)}` and `1_{[1/2, ∞)}` converge to `0`. -/
example :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((Ici 1).indicator (1 : ℝ≥0 → ℝ) (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
            (Ici 1).indicator 1 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0))) *
          ((Ici (1 / 2)).indicator 1 (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
            (Ici (1 / 2)).indicator 1 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0))))
      atTop (𝓝 0) := by
  simpa using NNReal.tendsto_sum_mul_grid_indicator_Ici 1 (1 / 2) 0 2

/-- **An empty interval.** For `s = t` every cell has length `0`, so every grid sum is `0`. The
limit is `0` too, since `(s, s]` is empty. -/
example (f g : ℝ≥0 → ℝ) (s : ℝ≥0) :
    (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (s - s)) - f (s + ((k : ℝ≥0) / (n + 1)) * (s - s))) *
          (g (s + ((k + 1 : ℝ≥0) / (n + 1)) * (s - s)) -
            g (s + ((k : ℝ≥0) / (n + 1)) * (s - s))) = 0) ∧
      ∑' u : Ioc s s, (f u - leftLim f u) * (g u - leftLim g u) = 0 := by
  simp

end TauCeti.Examples.Covariation
