/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Subgradients and Lipschitz bounds

Subgradients of an `L`-Lipschitz real function have norm at most `L`
(`LipschitzWith.norm_le_of_forall_add_inner_le`). Conversely, a real convex function on a
finite-dimensional real inner product space agrees on any compact set `K` with a globally
Lipschitz convex minorant which keeps every subgradient at the points of `K`
(`ConvexOn.exists_convexOn_lipschitzWith_le`). These are tools for building transport plans out of
subgradients of convex functions.

## Main statements

* `LipschitzWith.norm_le_of_forall_add_inner_le` — subgradients of an `L`-Lipschitz function have
  norm at most `L`;
* `ConvexOn.exists_convexOn_lipschitzWith_le` — a Lipschitz convex minorant agreeing with a convex
  function on a compact set and keeping its subgradients there.
-/

public section

namespace TauCeti

open Set Metric
open scoped NNReal

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Subgradients of Lipschitz functions are bounded by the Lipschitz constant.** If `u` is
`L`-Lipschitz and `p` is a subgradient of `u` at `x`, then `‖p‖ ≤ L`. -/
theorem _root_.LipschitzWith.norm_le_of_forall_add_inner_le {u : E → ℝ} {L : ℝ≥0}
    (hu : LipschitzWith L u) {x p : E} (hp : ∀ y, u x + inner ℝ (y - x) p ≤ u y) : ‖p‖ ≤ L := by
  -- Test the subgradient inequality at `x + p`.
  have h := hp (x + p)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
  have hL : u (x + p) - u x ≤ L * ‖p‖ := by
    simpa [dist_eq_norm] using (abs_le.1 (hu.dist_le_mul (x + p) x)).2
  rcases (norm_nonneg p).eq_or_lt with hp0 | hp0
  · rw [← hp0]
    exact L.coe_nonneg
  · nlinarith

end Seminormed

section LipschitzMinorant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lipschitz convex minorants.** A real convex function `u` on a finite-dimensional real inner
product space agrees on a compact set `K` with a globally Lipschitz convex function `v ≤ u`.
Moreover every subgradient of `u` at a point of `K` is a subgradient of `v` at that point. -/
theorem _root_.ConvexOn.exists_convexOn_lipschitzWith_le {u : E → ℝ} (hu : ConvexOn ℝ univ u)
    {K : Set E} (hK : IsCompact K) :
    ∃ (v : E → ℝ) (L : ℝ≥0), ConvexOn ℝ univ v ∧ LipschitzWith L v ∧ (∀ x, v x ≤ u x) ∧
      EqOn v u K ∧
      ∀ x ∈ K, ∀ p, (∀ y, u x + inner ℝ (y - x) p ≤ u y) → ∀ y, v x + inner ℝ (y - x) p ≤ v y := by
  have hsub (x : E) : ∃ p : E, ∀ y, u x + inner ℝ (y - x) p ≤ u y :=
    (hu.exists_forall_add_inner_le isOpen_univ (mem_univ x)).imp fun _ hp y => hp y (mem_univ y)
  -- The affine minorants touching `u` at the points of `insert 0 K`, a nonempty compact set.
  set K' := insert 0 K
  have hK' : IsCompact K' := hK.insert 0
  let ι := {q : E × E // q.1 ∈ K' ∧ ∀ y, u q.1 + inner ℝ (y - q.1) q.2 ≤ u y}
  have : Nonempty ι := ⟨⟨(0, (hsub 0).choose), mem_insert 0 K, (hsub 0).choose_spec⟩⟩
  let a : ι → E → ℝ := fun q y => u q.val.1 + inner ℝ (y - q.val.1) q.val.2
  -- Their slopes are bounded by `2 * M`, for a bound `M` of `|u|` on a thickening of `K'`.
  obtain ⟨M, hM⟩ := (hK'.cthickening (r := 1)).exists_bound_of_continuousOn
    (continuousOn_univ.1 (hu.continuousOn isOpen_univ)).continuousOn
  have hslope (q : ι) : ‖q.val.2‖ ≤ 2 * M := by
    simpa only [one_mul] using mul_norm_le_of_forall_add_inner_le zero_le_one (subset_univ _)
      (fun z hz => by simpa using hM z (closedBall_subset_cthickening q.prop.1 1 hz))
      (fun y _ => q.prop.2 y)
  have hbdd (y : E) : BddAbove (range fun q => a q y) := ⟨u y, by
    rintro _ ⟨q, rfl⟩
    exact q.prop.2 y⟩
  let v : E → ℝ := fun y => ⨆ q, a q y
  have hle (q : ι) (y : E) : a q y ≤ v y := le_ciSup (hbdd y) q
  have hvu (y : E) : v y ≤ u y := ciSup_le fun q => q.prop.2 y
  have heq : EqOn v u K := fun x hx => le_antisymm (hvu x) (by
    simpa [a] using hle ⟨(x, (hsub x).choose), mem_insert_of_mem 0 hx, (hsub x).choose_spec⟩ x)
  refine ⟨v, (2 * M).toNNReal, ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩, ?_, hvu, heq,
    fun x hx p hp y => ?_⟩
  · -- Each affine minorant is affine, so a convex combination of values bounds it.
    refine ciSup_le fun q => ?_
    have hq : a q (s • x + t • y) = s * a q x + t * a q y := by
      have hxy : s • x + t • y - q.val.1 = s • (x - q.val.1) + t • (y - q.val.1) := by
        conv_lhs => rw [← one_smul ℝ q.val.1, ← hst, add_smul]
        rw [smul_sub, smul_sub]
        abel
      simp only [a, hxy, inner_add_left, real_inner_smul_left]
      linear_combination (-u q.val.1) * hst
    rw [hq, smul_eq_mul, smul_eq_mul]
    gcongr <;> exact hle q _
  · refine LipschitzWith.of_le_add_mul _ fun x y => ciSup_le fun q => ?_
    have hq : a q x = a q y + inner ℝ (x - y) q.val.2 := by
      simp only [a, add_assoc, ← inner_add_left, sub_add_sub_cancel']
    rw [hq, dist_eq_norm]
    have hinner := (real_inner_le_norm (x - y) q.val.2).trans
      (mul_le_mul_of_nonneg_left ((hslope q).trans (Real.le_coe_toNNReal _)) (norm_nonneg _))
    linarith [hle q y]
  · rw [heq hx]
    exact hle ⟨(x, p), mem_insert_of_mem 0 hx, hp⟩ y

end LipschitzMinorant

end TauCeti
