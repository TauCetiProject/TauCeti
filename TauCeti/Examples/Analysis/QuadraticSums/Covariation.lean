/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QuadraticSums.Covariation
import TauCeti.Data.Set.Card
import TauCeti.Topology.Order.Cadlag.Counting

/-!
# Examples: covariation of unit steps along uniform grids

Along uniform grids of `[s, t]`, the sums of the products of the increments of two càdlàg paths, one
of them of bounded variation, converge to the sum of the products of their jumps in `(s, t]`. These
examples evaluate both sides for the unit steps `1_{[c, ∞)}`, which have a jump of size `1` at `c`
and no other jump.

* The covariation of `1_{[c, ∞)}` and `1_{[d, ∞)}` over `(s, t]` is `1` if `c = d ∈ (s, t]`, and `0`
  otherwise. Only common jumps count.
* For `f = g = 1_{[1, ∞)}` on `[0, 2]`, every grid sum is equal to `1`, as exactly one cell contains
  the time `1`.
* For `f = 1_{[1, ∞)}` and `g = 1_{[1/2, ∞)}` on `[0, 2]`, the two jumps lie in one cell of the grid
  with a single cell. The grid sum is then `1`, although the limit is `0`: the grid sums vanish only
  once the mesh separates the jumps.
* For `s = t` the grid sums and the limit are `0`.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace TauCeti.Examples.Covariation

/-- The unit step `1_{[c, ∞)}` counts the points of `{c}` up to time `t`. -/
private theorem indicator_Ici_eq_ncard (c : ℝ≥0) :
    (Ici c).indicator (1 : ℝ≥0 → ℝ) = fun t ↦ (({c} ∩ Iic t).ncard : ℝ) := by
  ext t
  by_cases h : c ≤ t <;> simp [h]

/-- The unit step `1_{[c, ∞)}` is càdlàg. -/
theorem isCadlag_indicator_Ici (c : ℝ≥0) : IsCadlag ((Ici c).indicator (1 : ℝ≥0 → ℝ)) := by
  rw [indicator_Ici_eq_ncard]
  exact (isCadlag_ncard_inter_Iic fun _ ↦ toFinite _).continuous_comp
    (continuous_of_discreteTopology (f := ((↑) : ℕ → ℝ)))

/-- The unit step `1_{[c, ∞)}` has bounded variation on every set. -/
theorem boundedVariationOn_indicator_Ici (c : ℝ≥0) (A : Set ℝ≥0) :
    BoundedVariationOn ((Ici c).indicator (1 : ℝ≥0 → ℝ)) A := by
  have hmono : Monotone ((Ici c).indicator (1 : ℝ≥0 → ℝ)) := by
    rw [indicator_Ici_eq_ncard]
    exact Nat.mono_cast.comp (monotone_ncard_inter_Iic fun _ ↦ toFinite _)
  exact (hmono.monotoneOn A).boundedVariationOn (C := 1) fun t _ ↦ by
    by_cases h : c ≤ t <;> simp [h]

/-- At a positive time, the only jump of the unit step `1_{[c, ∞)}` is that of size `1` at `c`. -/
theorem indicator_Ici_sub_leftLim (c : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    (Ici c).indicator (1 : ℝ≥0 → ℝ) t - leftLim ((Ici c).indicator (1 : ℝ≥0 → ℝ)) t =
      if t = c then 1 else 0 := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hlim : leftLim ((Ici c).indicator (1 : ℝ≥0 → ℝ)) t = (Ioi c).indicator 1 t := by
    refine leftLim_eq_of_tendsto (tendsto_nhds_of_eventually_eq ?_)
    rcases lt_or_ge c t with h | h
    · filter_upwards [Ioo_mem_nhdsLT h] with u hu
      simp [h, hu.1.le]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp [h.not_gt, lt_of_lt_of_le (mem_Iio.1 hu) h]
  rw [hlim]
  rcases lt_trichotomy t c with h | rfl | h
  · simp [h.not_ge, h.not_gt, h.ne]
  · simp
  · simp [h, h.le, h.ne']

/-- **Covariation of two unit steps.** The sum over `(s, t]` of the products of the jumps of
`1_{[c, ∞)}` and `1_{[d, ∞)}` is `1` if both jump at the same time `c = d` in `(s, t]`, and `0`
otherwise. -/
theorem tsum_jump_mul_jump_indicator_Ici (c d s t : ℝ≥0) :
    ∑' u : Ioc s t, ((Ici c).indicator (1 : ℝ≥0 → ℝ) u - leftLim ((Ici c).indicator 1) (u : ℝ≥0)) *
        ((Ici d).indicator (1 : ℝ≥0 → ℝ) u - leftLim ((Ici d).indicator 1) (u : ℝ≥0)) =
      if c = d ∧ c ∈ Ioc s t then 1 else 0 := by
  have hjump (u : Ioc s t) (e : ℝ≥0) := indicator_Ici_sub_leftLim e (zero_le.trans_lt u.property.1)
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
theorem tendsto_sum_mul_grid_indicator_Ici (c d s t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((Ici c).indicator (1 : ℝ≥0 → ℝ) (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
            (Ici c).indicator 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
          ((Ici d).indicator 1 (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
            (Ici d).indicator 1 (s + ((k : ℝ≥0) / (n + 1)) * (t - s))))
      atTop (𝓝 (if c = d ∧ c ∈ Ioc s t then 1 else 0)) :=
  tsum_jump_mul_jump_indicator_Ici c d s t ▸
    (boundedVariationOn_indicator_Ici c _).tendsto_sum_mul_grid (isCadlag_indicator_Ici c)
      (isCadlag_indicator_Ici d)

/-- The square of an increment of a unit step is the increment, so along any nondecreasing times
`u 0 ≤ u 1 ≤ ⋯` the sum of the squared increments is the total increment. -/
theorem sum_mul_self_indicator_Ici (c : ℝ≥0) {u : ℕ → ℝ≥0} (hu : Monotone u) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        ((Ici c).indicator (1 : ℝ≥0 → ℝ) (u (k + 1)) - (Ici c).indicator 1 (u k)) *
          ((Ici c).indicator 1 (u (k + 1)) - (Ici c).indicator 1 (u k)) =
      (Ici c).indicator 1 (u n) - (Ici c).indicator 1 (u 0) := by
  rw [← Finset.sum_range_sub fun k ↦ (Ici c).indicator (1 : ℝ≥0 → ℝ) (u k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : c ≤ u k
  · simp [h, h.trans (hu k.le_succ)]
  · by_cases h' : c ≤ u (k + 1) <;> simp [h, h']

/-- **A common jump.** For `f = g = 1_{[1, ∞)}` on `[0, 2]`, every grid sum is `1`: exactly one cell
of the grid contains the time `1`. -/
example (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((Ici 1).indicator (1 : ℝ≥0 → ℝ) (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
            (Ici 1).indicator 1 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0))) *
          ((Ici 1).indicator 1 (0 + ((k + 1 : ℝ≥0) / (n + 1)) * (2 - 0)) -
            (Ici 1).indicator 1 (0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0))) = 1 := by
  have hu : Monotone fun k : ℕ ↦ 0 + ((k : ℝ≥0) / (n + 1)) * (2 - 0) := fun a b hab ↦ by
    dsimp only
    gcongr
  have hn : (n + 1 : ℝ≥0) ≠ 0 := by positivity
  simpa [hn] using sum_mul_self_indicator_Ici 1 hu (n + 1)

/-- The limit of these grid sums, the sum of the products of the jumps in `(0, 2]`, is
`Δf_1 Δg_1 = 1` as well. -/
example : ∑' u : Ioc (0 : ℝ≥0) 2,
    ((Ici 1).indicator (1 : ℝ≥0 → ℝ) u - leftLim ((Ici 1).indicator 1) (u : ℝ≥0)) *
      ((Ici 1).indicator (1 : ℝ≥0 → ℝ) u - leftLim ((Ici 1).indicator 1) (u : ℝ≥0)) = 1 := by
  rw [tsum_jump_mul_jump_indicator_Ici, ite_eq_left ⟨rfl, by simp⟩]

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
  simpa using tendsto_sum_mul_grid_indicator_Ici 1 (1 / 2) 0 2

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
