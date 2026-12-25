/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Analysis.Normed.Group.Cover

/-!
# Seminorms controlled on a net of the unit sphere

Let `p` be a seminorm on a real seminormed space `E`, bounded by a multiple of the norm, and let
`N` be a `δ`-net of the unit sphere of `E` with `δ < 1`. If `p ≤ a` on `N`, then
`p x ≤ a / (1 - δ) * ‖x‖` for every `x`; if moreover `b ≤ p` on `N`, then
`(b - δ a / (1 - δ)) ‖x‖ ≤ p x`. Thus two-sided bounds on finitely many points of a net give
two-sided bounds on the whole space, losing only a factor depending on `δ`.

This is the step that turns concentration of measure at single points of the sphere into
uniform estimates on a whole subspace, as in the proof of Dvoretzky's theorem on almost Euclidean
sections of finite-dimensional normed spaces.

The bound by a multiple of the norm cannot be dropped: a discontinuous linear functional `f` on
an infinite-dimensional space takes every value near every point, so the points of the sphere
where `|f|` lies in a given interval of positive length form a `δ`-net for every `δ > 0`, while
`|f|` is unbounded on the sphere.

## Main results

* `Seminorm.apply_le_div_mul_norm_of_isCover_sphere`: the upper bound `p x ≤ a / (1 - δ) * ‖x‖`.
* `Seminorm.mul_norm_le_apply_of_isCover_sphere`: the lower bound
  `(b - δ * (a / (1 - δ))) * ‖x‖ ≤ p x`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §13.3.
* R. Vershynin, *High-Dimensional Probability*, Lemma 4.4.1.
-/

public section

open Metric
open scoped NNReal

namespace Seminorm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E)
  {C a b : ℝ} {δ : ℝ≥0} {N : Set E}

/-- A seminorm is homogeneous along rays: `p x = ‖x‖ * p (‖x‖⁻¹ • x)` when `‖x‖ ≠ 0`. -/
private theorem apply_eq_norm_mul_apply_inv_norm_smul {x : E} (hx : ‖x‖ ≠ 0) :
    p x = ‖x‖ * p (‖x‖⁻¹ • x) := by
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_norm, mul_inv_cancel_left₀ hx]

private theorem inv_norm_smul_mem_sphere {x : E} (hx : ‖x‖ ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ hx]

/-- **Upper bound from a net of the sphere.** Let `p` be a seminorm bounded by a multiple of the
norm, and `N` a `δ`-net of the unit sphere with `δ < 1`. If `p ≤ a` on `N`, then
`p x ≤ a / (1 - δ) * ‖x‖` for every `x`. -/
theorem apply_le_div_mul_norm_of_isCover_sphere (hC : ∀ x, p x ≤ C * ‖x‖)
    (hN : IsCover δ (sphere (0 : E) 1) N) (hδ : δ < 1) (ha : ∀ z ∈ N, p z ≤ a) (x : E) :
    p x ≤ a / (1 - δ) * ‖x‖ := by
  have hδ' : (δ : ℝ) < 1 := mod_cast hδ
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with hS | ⟨y₀, hy₀⟩
  · -- If the sphere is empty, every vector has norm zero, and so `p` vanishes.
    have hx : ‖x‖ = 0 := by
      by_contra hx
      simpa [hS] using inv_norm_smul_mem_sphere hx
    simpa [hx] using hC x
  -- `M` is the supremum of `p` on the sphere.
  have hbdd : BddAbove (p '' sphere (0 : E) 1) :=
    ⟨C, by
      rintro _ ⟨y, hy, rfl⟩
      simpa [mem_sphere_zero_iff_norm.1 hy] using hC y⟩
  set M := sSup (p '' sphere (0 : E) 1)
  have hM0 : 0 ≤ M := (apply_nonneg p y₀).trans (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
  have hM (y : E) : p y ≤ M * ‖y‖ := by
    by_cases hy : ‖y‖ = 0
    · simpa [hy] using hC y
    rw [apply_eq_norm_mul_apply_inv_norm_smul p hy, mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (le_csSup hbdd ⟨_, inv_norm_smul_mem_sphere hy, rfl⟩) (norm_nonneg y)
  -- Every point of the sphere is within `δ` of the net, so `M ≤ a + M δ`.
  have hMa : M ≤ a + M * δ := by
    refine csSup_le ⟨_, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hyz⟩ := hN.exists_norm_sub_le hy
    calc p y = p (z + (y - z)) := by rw [add_sub_cancel]
      _ ≤ p z + p (y - z) := map_add_le_add p z (y - z)
      _ ≤ a + M * δ := add_le_add (ha z hz)
        ((hM _).trans (mul_le_mul_of_nonneg_left hyz hM0))
  have hMle : M ≤ a / (1 - δ) := by
    rw [le_div_iff₀ (sub_pos.2 hδ')]
    linarith
  exact (hM x).trans (mul_le_mul_of_nonneg_right hMle (norm_nonneg x))

/-- **Lower bound from a net of the sphere.** Let `p` be a seminorm bounded by a multiple of the
norm, and `N` a `δ`-net of the unit sphere with `δ < 1`. If `b ≤ p ≤ a` on `N`, then
`(b - δ * (a / (1 - δ))) * ‖x‖ ≤ p x` for every `x`. -/
theorem mul_norm_le_apply_of_isCover_sphere (hC : ∀ x, p x ≤ C * ‖x‖)
    (hN : IsCover δ (sphere (0 : E) 1) N) (hδ : δ < 1) (ha : ∀ z ∈ N, p z ≤ a)
    (hb : ∀ z ∈ N, b ≤ p z) (x : E) :
    (b - δ * (a / (1 - δ))) * ‖x‖ ≤ p x := by
  have hδ' : (δ : ℝ) < 1 := mod_cast hδ
  have hup := p.apply_le_div_mul_norm_of_isCover_sphere hC hN hδ ha
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  set y := ‖x‖⁻¹ • x
  obtain ⟨z, hz, hyz⟩ := hN.exists_norm_sub_le (inv_norm_smul_mem_sphere hx)
  have hK : 0 ≤ a / (1 - δ) :=
    div_nonneg ((apply_nonneg p z).trans (ha z hz)) (sub_pos.2 hδ').le
  -- On the sphere, `p y ≥ p z - p (z - y) ≥ b - δ a / (1 - δ)`.
  have hy : b - δ * (a / (1 - δ)) ≤ p y := by
    have hzy : p (z - y) ≤ a / (1 - δ) * δ := by
      refine (hup _).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rwa [norm_sub_rev]
    calc b - δ * (a / (1 - δ)) ≤ p z - p (z - y) := by linarith [hb z hz]
      _ ≤ p y := by
        have := map_add_le_add p y (z - y)
        rw [add_sub_cancel] at this
        linarith
  rw [apply_eq_norm_mul_apply_inv_norm_smul p hx, mul_comm]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg x)

end Seminorm
