/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Group.Seminorm

/-!
# Dominated series with respect to a family of seminorms

A coefficient series in a complete space defined by seminorms converges when the terms
admit a summable majorant for each seminorm. If each coefficient converges and the same
majorants work eventually, the sums converge in the space's given topology.
-/

public section

open Filter Topology

namespace WithSeminorms

variable {𝕜 E κ : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  {p : SeminormFamily 𝕜 E κ}

/-- A series `∑ m, c m • v m` in a complete space is summable when each seminorm
of its terms is bounded by a summable sequence. -/
theorem summable_smul_of_le {ι : Type*} {v : ι → E} {c : ι → 𝕜} {b : κ → ι → ℝ}
    (hp : WithSeminorms p) (hb : ∀ k, Summable (b k)) (hc : ∀ k m, ‖c m‖ * p k (v m) ≤ b k m) :
    Summable fun m ↦ c m • v m :=
  hp.summable_of_summable_seminorm fun k ↦
    (hb k).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) fun m ↦ by
      rw [map_smul_eq_mul]
      exact hc k m

variable [T2Space E]

/-- If the coefficients `c x m` converge to `c₀ m` and the seminorms of the terms
`c x m • v m` and `c₀ m • v m` have a common summable majorant for each seminorm,
then the corresponding sums converge in the complete space. -/
theorem tendsto_tsum_smul_of_dominated {X ι : Type*} {l : Filter X} {v : ι → E}
    {c : X → ι → 𝕜} {c₀ : ι → 𝕜} {b : κ → ι → ℝ}
    (hp : WithSeminorms p) (hb : ∀ k, Summable (b k))
    (hc : ∀ᶠ x in l, ∀ k m, ‖c x m‖ * p k (v m) ≤ b k m)
    (hc₀ : ∀ k m, ‖c₀ m‖ * p k (v m) ≤ b k m)
    (hlim : ∀ m, Tendsto (fun x ↦ c x m) l (𝓝 (c₀ m))) :
    Tendsto (fun x ↦ ∑' m, c x m • v m) l (𝓝 (∑' m, c₀ m • v m)) := by
  rw [hp.tendsto_nhds]
  intro k ε hε
  -- Where the bounds hold, the seminorms of the differences of the terms are dominated by `2 b k`.
  have hdom {x : X} (hx : ∀ k m, ‖c x m‖ * p k (v m) ≤ b k m) (m : ι) :
      ‖c x m - c₀ m‖ * p k (v m) ≤ 2 * b k m :=
    calc ‖c x m - c₀ m‖ * p k (v m)
        ≤ (‖c x m‖ + ‖c₀ m‖) * p k (v m) := by gcongr; exact norm_sub_le _ _
      _ ≤ b k m + b k m := by rw [add_mul]; exact add_le_add (hx k m) (hc₀ k m)
      _ = 2 * b k m := by ring
  have hconv : Tendsto (fun x ↦ ∑' m, ‖c x m - c₀ m‖ * p k (v m)) l (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence
      (f := fun x m ↦ ‖c x m - c₀ m‖ * p k (v m)) (g := fun _ ↦ (0 : ℝ))
      (bound := fun m ↦ 2 * b k m) ((hb k).mul_left 2)
      (fun m ↦ by simpa using (((hlim m).sub_const (c₀ m)).norm.mul_const (p k (v m))))
      (by
        filter_upwards [hc] with x hx m
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hdom hx m)
    simpa using h
  filter_upwards [hc, hconv.eventually (gt_mem_nhds hε)] with x hx hxε
  rw [← (summable_smul_of_le hp hb hx).tsum_sub (summable_smul_of_le hp hb hc₀)]
  simp_rw [← sub_smul]
  refine (TauCeti.map_tsum_le ((hp.continuous_seminorm k).lowerSemicontinuous _) ?_).trans_lt ?_
  · refine ((hb k).mul_left 2).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) fun m ↦ ?_
    rw [map_smul_eq_mul]
    exact hdom hx m
  · simpa only [map_smul_eq_mul] using hxε

end WithSeminorms
