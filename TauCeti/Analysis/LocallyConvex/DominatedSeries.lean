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
admit a summable majorant for each seminorm. If each term converges and the same majorants
work eventually, the sums converge in the space's given topology (Tannery's theorem,
`WithSeminorms.tendsto_tsum_of_dominated_convergence`); in particular this applies to
coefficient series whose coefficients converge. Series sharing one majorant for each seminorm
have sums forming a bounded set (`WithSeminorms.isVonNBounded_range_tsum_smul_of_le`).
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

/-- **Tannery's theorem** in a complete space defined by seminorms. If each term `f x m`
tends to `g m` and, eventually along `l`, each seminorm of the terms is bounded by a summable
sequence, then `∑' m, f x m` tends to `∑' m, g m`. -/
theorem tendsto_tsum_of_dominated_convergence {X ι : Type*} {l : Filter X} {f : X → ι → E}
    {g : ι → E} {b : κ → ι → ℝ} (hp : WithSeminorms p) (hb : ∀ k, Summable (b k))
    (hlim : ∀ m, Tendsto (f · m) l (𝓝 (g m))) (hf : ∀ᶠ x in l, ∀ k m, p k (f x m) ≤ b k m) :
    Tendsto (∑' m, f · m) l (𝓝 (∑' m, g m)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  -- The limits inherit the bounds, by continuity of the seminorms.
  have hg (k : κ) (m : ι) : p k (g m) ≤ b k m :=
    le_of_tendsto (((hp.continuous_seminorm k).tendsto _).comp (hlim m)) (hf.mono fun _ h ↦ h k m)
  have hsum {u : ι → E} (hu : ∀ k m, p k (u m) ≤ b k m) : Summable u :=
    hp.summable_of_summable_seminorm fun k ↦
      (hb k).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (hu k)
  rw [hp.tendsto_nhds]
  intro k ε hε
  -- Where the bounds hold, the seminorms of the differences of the terms are dominated by `2 b k`.
  have hdom {x : X} (hx : ∀ k m, p k (f x m) ≤ b k m) (m : ι) : p k (f x m - g m) ≤ 2 * b k m := by
    linarith [map_sub_le_add (p k) (f x m) (g m), hx k m, hg k m]
  have hconv : Tendsto (fun x ↦ ∑' m, p k (f x m - g m)) l (𝓝 0) := by
    simpa using _root_.tendsto_tsum_of_dominated_convergence (g := fun _ ↦ (0 : ℝ))
      ((hb k).mul_left 2)
      (fun m ↦ by
        simpa [Function.comp_def] using
          ((hp.continuous_seminorm k).tendsto _).comp ((hlim m).sub_const (g m)))
      (by
        filter_upwards [hf] with x hx m
        rw [Real.norm_of_nonneg (apply_nonneg _ _)]
        exact hdom hx m)
  filter_upwards [hf, hconv.eventually (gt_mem_nhds hε)] with x hx hxε
  rw [← (hsum hx).tsum_sub (hsum hg)]
  exact (TauCeti.map_tsum_le ((hp.continuous_seminorm k).lowerSemicontinuous _)
    (((hb k).mul_left 2).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (hdom hx))).trans_lt hxε

/-- If the coefficients `c x m` converge to `c₀ m` and, eventually along `l`, the seminorms of
the terms `c x m • v m` have a summable majorant for each seminorm, then the corresponding sums
converge in the complete space. -/
theorem tendsto_tsum_smul_of_dominated {X ι : Type*} {l : Filter X} {v : ι → E}
    {c : X → ι → 𝕜} {c₀ : ι → 𝕜} {b : κ → ι → ℝ}
    (hp : WithSeminorms p) (hb : ∀ k, Summable (b k))
    (hc : ∀ᶠ x in l, ∀ k m, ‖c x m‖ * p k (v m) ≤ b k m)
    (hlim : ∀ m, Tendsto (fun x ↦ c x m) l (𝓝 (c₀ m))) :
    Tendsto (fun x ↦ ∑' m, c x m • v m) l (𝓝 (∑' m, c₀ m • v m)) :=
  haveI := hp.continuousSMul
  hp.tendsto_tsum_of_dominated_convergence hb (fun m ↦ (hlim m).smul_const (v m))
    (hc.mono fun _ h k m ↦ by rw [map_smul_eq_mul]; exact h k m)

end WithSeminorms

namespace WithSeminorms

variable {𝕜 E κ : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] {p : SeminormFamily 𝕜 E κ}

/-- The sums `∑' m, c x m • v m` of a family of series with one summable majorant for each
seminorm, `‖c x m‖ p_k (v m) ≤ b k m` for all `x`, form a von Neumann bounded set: each seminorm
`p_k` is bounded on it by `∑' m, b k m`. -/
theorem isVonNBounded_range_tsum_smul_of_le {X ι : Type*} {v : ι → E} {c : X → ι → 𝕜}
    {b : κ → ι → ℝ} (hp : WithSeminorms p) (hb : ∀ k, Summable (b k))
    (hc : ∀ x k m, ‖c x m‖ * p k (v m) ≤ b k m) :
    Bornology.IsVonNBounded 𝕜 (Set.range fun x ↦ ∑' m, c x m • v m) := by
  rw [hp.isVonNBounded_iff_seminorm_bddAbove]
  refine fun k ↦ ⟨∑' m, b k m, ?_⟩
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  have hterm (m : ι) : p k (c x m • v m) ≤ b k m := by
    rw [map_smul_eq_mul]
    exact hc x k m
  exact (TauCeti.map_tsum_le ((hp.continuous_seminorm k).lowerSemicontinuous _)
    ((hb k).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hterm)).trans
      ((hb k).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hterm |>.tsum_le_tsum hterm (hb k))

end WithSeminorms
