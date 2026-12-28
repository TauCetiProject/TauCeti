/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.Seminorm.Basic

/-!
# Seminorms controlled on a net of the unit sphere

Let `p` be a seminorm on a seminormed space `E` over `𝕜 = ℝ` or `ℂ`, bounded by a multiple of the
norm, and let `N` be a `δ`-net of the unit sphere of `E` with `δ < 1`. If `p ≤ a` on `N`, then
`p x ≤ a / (1 - δ) * ‖x‖` for every `x`; if moreover `b ≤ p` on `N`, then
`(b - δ a / (1 - δ)) ‖x‖ ≤ p x`. Thus two-sided bounds on finitely many points of a net give
two-sided bounds on the whole space, losing only a factor depending on `δ`. For a net of radius
at most `η / 4` with `η ≤ 2`, bounds `|p z - θ| ≤ η θ / 4` on the net give
`|p x - θ ‖x‖| ≤ η θ ‖x‖`.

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
* `Seminorm.abs_sub_mul_norm_le_of_isCover_sphere`: the two-sided bound
  `|p x - θ * ‖x‖| ≤ η * θ * ‖x‖` from `|p z - θ| ≤ η * θ / 4` on a net of radius at most `η / 4`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §13.3.
* R. Vershynin, *High-Dimensional Probability*, Lemma 4.4.1.
-/

public section

open Metric
open scoped NNReal

namespace Seminorm

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (p : Seminorm 𝕜 E)
  {C a b : ℝ} {δ : ℝ≥0} {N : Set E}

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
      have hx' : (‖x‖⁻¹ : 𝕜) • x ∈ sphere (0 : E) 1 := by simp [norm_smul, hx]
      simp [hS] at hx'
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
    have hy' : (‖y‖⁻¹ : 𝕜) • y ∈ sphere (0 : E) 1 := by simp [norm_smul, hy]
    rw [p.apply_eq_norm_mul_apply_inv_norm_smul hy, mul_comm M]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨_, hy', rfl⟩) (norm_nonneg y)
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
  set y := (‖x‖⁻¹ : 𝕜) • x
  obtain ⟨z, hz, hyz⟩ := hN.exists_norm_sub_le (x := y) (by simp [y, norm_smul, hx])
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
  rw [p.apply_eq_norm_mul_apply_inv_norm_smul hx, mul_comm]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg x)

/-- The constants of the two-sided net bound: with `t = η θ / 4` and a net of radius `δ = η / 4`,
`η ≤ 2`, the bounds `(θ + t) / (1 - δ)` and `θ - t - δ (θ + t) / (1 - δ)` lie within `η θ` of `θ`.
-/
private theorem net_constants {θ η : ℝ} (hθ : 0 ≤ θ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 2) :
    (θ + η * θ / 4) / (1 - η / 4) ≤ (1 + η) * θ ∧
      (1 - η) * θ ≤ θ - η * θ / 4 - η / 4 * ((θ + η * θ / 4) / (1 - η / 4)) := by
  have h : 0 < 1 - η / 4 := by linarith
  have hθη : 0 ≤ θ * η := mul_nonneg hθ hη₀
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ h]
    nlinarith [mul_nonneg hθη (by linarith : (0 : ℝ) ≤ 2 - η)]
  · have h3 : (θ + η * θ / 4) / (1 - η / 4) ≤ 3 * θ := by
      rw [div_le_iff₀ h]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ η / 4)]

/-- **Two-sided bound from a net of the sphere.** Let `p` be a seminorm bounded by a multiple of
the norm, and `N` a `δ`-net of the unit sphere with `δ ≤ η / 4` and `η ≤ 2`. If `p` is within
`η θ / 4` of `θ` on `N`, then `|p x - θ ‖x‖| ≤ η θ ‖x‖` for every `x`. -/
theorem abs_sub_mul_norm_le_of_isCover_sphere {θ η : ℝ} (hC : ∀ x, p x ≤ C * ‖x‖) (hη : η ≤ 2)
    (hδ : (δ : ℝ) ≤ η / 4) (hN : IsCover δ (sphere (0 : E) 1) N)
    (hp : ∀ z ∈ N, |p z - θ| ≤ η * θ / 4) (x : E) :
    |p x - θ * ‖x‖| ≤ η * θ * ‖x‖ := by
  have hη₀ : 0 ≤ η := by linarith [δ.coe_nonneg]
  by_cases hx : ‖x‖ = 0
  · have hpx : p x = 0 := le_antisymm (by simpa [hx] using hC x) (apply_nonneg p x)
    simp [hx, hpx]
  -- Some point of the net is near `‖x‖⁻¹ • x`, and the bound there forces `0 ≤ θ`.
  obtain ⟨z, hz, -⟩ := hN.exists_norm_sub_le (x := (‖x‖⁻¹ : 𝕜) • x) (by simp [norm_smul, hx])
  have hθ : 0 ≤ θ := by nlinarith [apply_nonneg p z, (abs_le.1 (hp z hz)).2]
  -- Enlarge the radius of the net to `ε = η / 4`.
  set ε : ℝ≥0 := ⟨η / 4, by positivity⟩
  have hε : (ε : ℝ) = η / 4 := NNReal.coe_mk _ _
  have hNε : IsCover ε (sphere (0 : E) 1) N := hN.mono_radius (by rwa [← NNReal.coe_le_coe, hε])
  have hε1 : ε < 1 := by
    rw [← NNReal.coe_lt_coe, hε, NNReal.coe_one]
    linarith
  have ha : ∀ z ∈ N, p z ≤ θ + η * θ / 4 := fun z hz ↦ by linarith [(abs_le.1 (hp z hz)).2]
  have hb : ∀ z ∈ N, θ - η * θ / 4 ≤ p z := fun z hz ↦ by linarith [(abs_le.1 (hp z hz)).1]
  have hup := p.apply_le_div_mul_norm_of_isCover_sphere hC hNε hε1 ha x
  have hlow := p.mul_norm_le_apply_of_isCover_sphere hC hNε hε1 ha hb x
  rw [hε] at hup hlow
  obtain ⟨hc₁, hc₂⟩ := net_constants hθ hη₀ hη
  have h₁ := hup.trans (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg x))
  have h₂ := (mul_le_mul_of_nonneg_right hc₂ (norm_nonneg x)).trans hlow
  rw [abs_le]
  constructor <;> linarith

end Seminorm
