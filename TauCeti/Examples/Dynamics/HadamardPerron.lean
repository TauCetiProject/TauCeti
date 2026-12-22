/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HadamardPerron.InvariantFamily
import Mathlib.Tactic.Positivity

/-!
# Examples for the Hadamard–Perron theorem

* **The rate gap is needed.** For the constant sequence of the identity map of `ℝ × ℝ`, where
  `μ = λ = 1`, every line `y = c x` with `|c| ≤ γ` and `|c| ≤ 1` gives an invariant family of graphs
  (`TauCeti.Examples.isInvariantFamily_id`), so the family is not unique
  (`TauCeti.Examples.not_existsUnique_invariantGraphs_id`).
* **Injectivity of the maps is not needed.** The map `(x, y) ↦ (2 x, 0)` of `ℝ × ℝ` is a perturbed
  split map with `μ = 2`, `λ = 1 / 2` and `δ = 0`, although it maps every vertical line to a point
  (`TauCeti.Examples.isPerturbedSplit_two_mul_zero`). The graphs of the zero maps, which lie on the
  first axis, form an invariant family (`TauCeti.Examples.isInvariantFamily_two_mul_zero`).
-/

public section

open Metric Set TauCeti.HadamardPerron
open scoped NNReal

namespace TauCeti.Examples

/-- For the identity map of `ℝ × ℝ`, every line `y = c x` whose slope is at most `γ` and at most one
in absolute value gives an invariant family. -/
theorem isInvariantFamily_id {γ : ℝ≥0} {c : ℝ} (hcγ : |c| ≤ γ) (hc : |c| ≤ 1) (r : ℝ) :
    IsInvariantFamily (fun _ : ℤ ↦ (id : ℝ × ℝ → ℝ × ℝ)) γ r fun _ x ↦ c * x := by
  have hgraph {γ : ℝ≥0} (h : |c| ≤ γ) : IsGraphMap γ r fun x : ℝ ↦ c * x := by
    refine ⟨LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_, mul_zero c⟩
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  refine ⟨fun _ ↦ hgraph hcγ, fun _ ↦ ?_⟩
  rw [image_id, inter_eq_left]
  rintro _ ⟨x, hx, rfl⟩
  exact (hgraph (γ := 1) (by simpa using hc)).mk_mem_ball le_rfl hx

/-- For the identity map of `ℝ × ℝ`, the invariant family of graphs is not unique. -/
theorem not_existsUnique_invariantGraphs_id {γ : ℝ≥0} (hγ : 0 < γ) {r : ℝ} (hr : 0 < r) :
    ¬∃! W : ℤ → Set (ℝ × ℝ), ∃ φ, IsInvariantFamily (fun _ : ℤ ↦ id) γ r φ ∧
      ∀ n, W n = (ball 0 r).graphOn (φ n) := by
  intro h
  have hc : (0 : ℝ) < min γ 1 := lt_min (by exact_mod_cast hγ) one_pos
  have hc' : |min (γ : ℝ) 1| = min (γ : ℝ) 1 := abs_of_pos hc
  have heq := h.unique
    ⟨_, isInvariantFamily_id (c := 0) (by simp) (by simp) r, fun _ ↦ rfl⟩
    ⟨_, isInvariantFamily_id (c := min γ 1) (hc'.trans_le (min_le_left ..))
      (hc'.trans_le (min_le_right ..)) r, fun _ ↦ rfl⟩
  have hx : r / 2 ∈ ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hr
  have h0 : (0 : ℝ) * (r / 2) = min γ 1 * (r / 2) := graphOn_inj.1 (congrFun heq 0) hx
  rw [zero_mul] at h0
  exact (mul_pos hc (half_pos hr)).ne h0

/-- The non-injective map `(x, y) ↦ (2 x, 0)` satisfies the hypotheses of the Hadamard–Perron
theorem with `μ = 2`, `λ = 1 / 2` and no perturbation. -/
theorem isPerturbedSplit_two_mul_zero (r : ℝ) :
    IsPerturbedSplit ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ →L[ℝ] ℝ) 2 (1 / 2) 0 r
      fun z : ℝ × ℝ ↦ (2 * z.1, 0) where
  map_zero := by simp
  le_norm_apply u := by simp
  opNorm_le := by simp
  norm_fst_sub_le z _ z' _ := by simp
  norm_snd_sub_le z _ z' _ := by simp

/-- The graphs of the zero maps are invariant under the non-injective map
`(x, y) ↦ (2 x, 0)`. -/
theorem isInvariantFamily_two_mul_zero (γ : ℝ≥0) (r : ℝ) :
    IsInvariantFamily (fun (_ : ℤ) (z : ℝ × ℝ) ↦ (2 * z.1, (0 : ℝ))) γ r fun _ ↦ 0 := by
  have hA (u : ℝ) : ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) u = 2 * u := by simp
  refine isInvariantFamily_zero (A := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (B := 0)
    (fun _ u ↦ ?_) fun _ u ↦ ⟨u / 2, by rw [hA, mul_div_cancel₀ _ two_ne_zero]⟩
  rw [hA, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg u) (by norm_num)

end TauCeti.Examples
