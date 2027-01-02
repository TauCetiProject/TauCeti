/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Order.Interval.Set.Infinite

/-!
# The interior cone condition

In a real inner product space `E`, the truncated cone `cone x ξ θ r` with
apex `x`, axis `ξ`, angle `θ` and radius `r` is the set of the points `x + t • y` with
`t ∈ [0, r]`, `‖y‖ = 1` and `Real.cos θ ≤ ⟪y, ξ⟫_ℝ`. A set `Ω` satisfies the interior cone
condition `InteriorConeCondition Ω θ r` if `θ ∈ (0, π / 2)`, `0 < r`, and each point of `Ω` is
the apex of such a cone with a unit axis that lies in `Ω`. The interior cone condition is the
domain hypothesis for local polynomial reproduction and the fill-distance error estimates
(Wendland, Ch. 3 and 11).

## Main definitions

* `TauCeti.cone`: the truncated cone `C(x, ξ, θ, r)`.
* `TauCeti.InteriorConeCondition`: the interior cone condition with angle `θ` and radius `r`.

## Main statements

* `TauCeti.closedBall_subset_cone`: a cone with a unit axis contains the ball of radius `δ` around
  the axis point at distance `t` if `δ ≤ t * sin θ` and `t + δ` is at most its radius.
* `TauCeti.interiorConeCondition_closedBall`: in a nontrivial space, a closed ball of radius
  `δ > 0` satisfies the interior cone condition with angle `π / 3` and radius `δ`.
* `TauCeti.not_interiorConeCondition_ball`: an open ball of radius `δ` does not satisfy the
  interior cone condition with radius `δ`.
* `TauCeti.interiorConeCondition_ball`: in a nontrivial space, an open ball of radius `δ`
  satisfies the interior cone condition with angle `π / 3` and each radius `r ∈ (0, δ)`.
* `TauCeti.InteriorConeCondition.infinite`: a nonempty set that satisfies an interior cone
  condition is infinite.
* `TauCeti.interiorConeCondition_empty`: the empty set satisfies the interior cone condition
  exactly for admissible parameters `θ ∈ (0, π / 2)`, `0 < r`.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and
  Computational Mathematics 17, Cambridge University Press, 2004. Definition 3.6, p. 28, and
  Lemma 3.10, p. 31.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The truncated cone `C(x, ξ, θ, r) = {x + t • y : ‖y‖ = 1, cos θ ≤ ⟪y, ξ⟫, t ∈ [0, r]}` with
apex `x`, axis `ξ`, angle `θ` and radius `r` (Wendland, Definition 3.6). -/
def cone (x ξ : E) (θ r : ℝ) : Set E :=
  {z | ∃ t ∈ Icc 0 r, ∃ y : E, ‖y‖ = 1 ∧ Real.cos θ ≤ ⟪y, ξ⟫ ∧ z = x + t • y}

/-- Membership in a cone, unfolded. -/
@[simp]
theorem mem_cone {x ξ z : E} {θ r : ℝ} :
    z ∈ cone x ξ θ r ↔
      ∃ t ∈ Icc 0 r, ∃ y : E, ‖y‖ = 1 ∧ Real.cos θ ≤ ⟪y, ξ⟫ ∧ z = x + t • y :=
  Iff.rfl

/-- The point at distance `t ∈ [0, r]` from the apex along a unit axis lies in the cone. -/
theorem add_smul_mem_cone {x ξ : E} (hξ : ‖ξ‖ = 1) {θ r t : ℝ} (ht : t ∈ Icc 0 r) :
    x + t • ξ ∈ cone x ξ θ r := by
  refine mem_cone.2 ⟨t, ht, ξ, hξ, ?_, rfl⟩
  rw [real_inner_self_eq_norm_sq, hξ, one_pow]
  exact Real.cos_le_one θ

/-- The apex of a cone with a unit axis and a nonnegative radius lies in the cone. -/
theorem self_mem_cone {x ξ : E} (hξ : ‖ξ‖ = 1) {θ r : ℝ} (hr : 0 ≤ r) : x ∈ cone x ξ θ r := by
  simpa only [zero_smul, add_zero] using add_smul_mem_cone (x := x) (θ := θ) hξ (left_mem_Icc.2 hr)

/-- The cone grows with the radius and with the angle, measured by its cosine. -/
theorem cone_subset_cone {x ξ : E} {θ θ' r r' : ℝ} (hθ : Real.cos θ' ≤ Real.cos θ)
    (hr : r ≤ r') : cone x ξ θ r ⊆ cone x ξ θ' r' := by
  intro z hz
  obtain ⟨t, ⟨ht₀, htr⟩, y, hy, hcos, rfl⟩ := mem_cone.1 hz
  exact mem_cone.2 ⟨t, ⟨ht₀, htr.trans hr⟩, y, hy, hθ.trans hcos, rfl⟩

/-- A cone of radius `r` lies in the closed ball of radius `r` around its apex. -/
theorem cone_subset_closedBall (x ξ : E) (θ r : ℝ) : cone x ξ θ r ⊆ Metric.closedBall x r := by
  intro z hz
  obtain ⟨t, ⟨ht₀, htr⟩, y, hy, -, rfl⟩ := mem_cone.1 hz
  rwa [Metric.mem_closedBall, dist_self_add_left, norm_smul, hy, mul_one, Real.norm_of_nonneg ht₀]

/-- A cone with a unit axis contains the closed ball of radius `δ` around the point at distance `t`
along the axis if `δ ≤ t * sin θ` and `t + δ` is at most the radius of the cone. -/
theorem closedBall_subset_cone {x ξ : E} (hξ : ‖ξ‖ = 1) {θ r t δ : ℝ} (ht : 0 ≤ t)
    (hδ : δ ≤ t * Real.sin θ) (hr : t + δ ≤ r) :
    Metric.closedBall (x + t • ξ) δ ⊆ cone x ξ θ r := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm, ← sub_sub] at hz
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hz
  rcases eq_or_ne z x with rfl | hzx
  · exact self_mem_cone hξ (by linarith)
  have hpos : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
  refine mem_cone.2 ⟨‖z - x‖, ⟨hpos.le, ?_⟩, ‖z - x‖⁻¹ • (z - x),
    norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.2 hzx), ?_, by
      rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]⟩
  · have htξ : ‖t • ξ‖ = t := by rw [norm_smul, hξ, mul_one, Real.norm_of_nonneg ht]
    linarith [norm_le_norm_add_norm_sub' (z - x) (t • ξ)]
  · rw [real_inner_smul_left, ← div_eq_inv_mul, le_div_iff₀ hpos]
    have hsq : ‖z - x - t • ξ‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * (t * ⟪z - x, ξ⟫) + t ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hξ, mul_one, Real.norm_of_nonneg ht]
    have hle : ‖z - x - t • ξ‖ ^ 2 ≤ (t * Real.sin θ) ^ 2 := by gcongr; exact hz.trans hδ
    have ht' : 0 < t := by
      refine ht.lt_of_ne' fun h ↦ hpos.ne' ?_
      rw [h, zero_smul, sub_zero] at hz
      exact le_antisymm (hz.trans (hδ.trans_eq (by rw [h, zero_mul]))) hpos.le
    -- The arithmetic-geometric mean inequality for `‖z - x‖` and `t cos θ`.
    refine le_of_mul_le_mul_left ?_ ht'
    nlinarith [sq_nonneg (‖z - x‖ - t * Real.cos θ), Real.sin_sq_add_cos_sq θ]

/-- The set `Ω` satisfies an interior cone condition with angle `θ ∈ (0, π / 2)` and radius
`r > 0`: each point of `Ω` is the apex of a cone with a unit axis, angle `θ` and radius `r` that
lies in `Ω` (Wendland, Definition 3.6). -/
def InteriorConeCondition (Ω : Set E) (θ r : ℝ) : Prop :=
  0 < θ ∧ θ < Real.pi / 2 ∧ 0 < r ∧ ∀ x ∈ Ω, ∃ ξ : E, ‖ξ‖ = 1 ∧ cone x ξ θ r ⊆ Ω

/-- The interior cone condition, unfolded. -/
theorem interiorConeCondition_iff {Ω : Set E} {θ r : ℝ} :
    InteriorConeCondition Ω θ r ↔
      0 < θ ∧ θ < Real.pi / 2 ∧ 0 < r ∧ ∀ x ∈ Ω, ∃ ξ : E, ‖ξ‖ = 1 ∧ cone x ξ θ r ⊆ Ω :=
  Iff.rfl

/-- The empty set satisfies each interior cone condition with admissible parameters. -/
@[simp]
theorem interiorConeCondition_empty {θ r : ℝ} :
    InteriorConeCondition (∅ : Set E) θ r ↔ 0 < θ ∧ θ < Real.pi / 2 ∧ 0 < r := by
  simp [interiorConeCondition_iff]

/-- An interior cone condition stays true for a smaller angle and a smaller radius. -/
theorem InteriorConeCondition.mono {Ω : Set E} {θ θ' r r' : ℝ}
    (h : InteriorConeCondition Ω θ r) (hθ' : 0 < θ') (hθ : θ' ≤ θ) (hr' : 0 < r')
    (hr : r' ≤ r) : InteriorConeCondition Ω θ' r' := by
  obtain ⟨-, hθπ, -, hΩ⟩ := interiorConeCondition_iff.1 h
  have hcos : Real.cos θ ≤ Real.cos θ' :=
    Real.cos_le_cos_of_nonneg_of_le_pi hθ'.le (by linarith [Real.pi_pos]) hθ
  refine interiorConeCondition_iff.2 ⟨hθ', hθ.trans_lt hθπ, hr', fun x hx => ?_⟩
  obtain ⟨ξ, hξ, hsub⟩ := hΩ x hx
  exact ⟨ξ, hξ, (cone_subset_cone hcos hr).trans hsub⟩

/-- A nonempty set that satisfies an interior cone condition is infinite. -/
theorem InteriorConeCondition.infinite {Ω : Set E} {θ r : ℝ} (h : InteriorConeCondition Ω θ r)
    (hΩ : Ω.Nonempty) : Ω.Infinite := by
  obtain ⟨-, -, hr, hcone⟩ := interiorConeCondition_iff.1 h
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨ξ, hξ, hsub⟩ := hcone x hx
  have hinj : Function.Injective fun t : ℝ => x + t • ξ :=
    (add_right_injective x).comp (smul_left_injective ℝ (norm_ne_zero_iff.1 (by simp [hξ])))
  refine ((Icc_infinite hr).image hinj.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hsub (add_smul_mem_cone hξ ht)

/-- An open ball of radius `δ` does not satisfy an interior cone condition with radius `δ`:
at the centre, each cone of radius `δ` reaches the boundary sphere. -/
theorem not_interiorConeCondition_ball (c : E) (θ δ : ℝ) :
    ¬ InteriorConeCondition (Metric.ball c δ) θ δ := by
  intro h
  obtain ⟨-, -, hδ, hcone⟩ := interiorConeCondition_iff.1 h
  obtain ⟨ξ, hξ, hsub⟩ := hcone c (Metric.mem_ball_self hδ)
  have hmem := hsub (add_smul_mem_cone (θ := θ) hξ (right_mem_Icc.2 hδ.le))
  rw [Metric.mem_ball, dist_self_add_left, norm_smul, hξ, mul_one, Real.norm_of_nonneg hδ.le]
    at hmem
  exact lt_irrefl δ hmem

/-- A closed ball of radius `δ > 0` in a nontrivial real inner product space satisfies the
interior cone condition with angle `π / 3` and radius `δ` (Wendland, Lemma 3.10). -/
theorem interiorConeCondition_closedBall [Nontrivial E] (c : E) {δ : ℝ} (hδ : 0 < δ) :
    InteriorConeCondition (Metric.closedBall c δ) (Real.pi / 3) δ := by
  refine interiorConeCondition_iff.2 ⟨by positivity, by linarith [Real.pi_pos], hδ, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  -- The axis points from `x` to the centre; at the centre any unit vector is an axis.
  obtain ⟨ξ, hξ, hxξ⟩ : ∃ ξ : E, ‖ξ‖ = 1 ∧ ‖x - c‖ • ξ = -(x - c) := by
    rcases eq_or_ne (x - c) 0 with h | h
    · obtain ⟨ξ, hξ⟩ := exists_norm_eq E zero_le_one
      exact ⟨ξ, hξ, by simp [h]⟩
    · exact ⟨-(‖x - c‖⁻¹ • (x - c)), by rw [norm_neg]; exact norm_smul_inv_norm (𝕜 := ℝ) h,
        by rw [smul_neg, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]⟩
  refine ⟨ξ, hξ, fun z hz => ?_⟩
  obtain ⟨t, ⟨ht₀, htδ⟩, y, hy, hcos, rfl⟩ := mem_cone.1 hz
  rw [Real.cos_pi_div_three] at hcos
  have hinner : ⟪x - c, y⟫ = -(‖x - c‖ * ⟪y, ξ⟫) := by
    rw [← real_inner_smul_right, hxξ, inner_neg_right, neg_neg, real_inner_comm]
  have hsq : ‖x - c + t • y‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * t * (‖x - c‖ * ⟪y, ξ⟫) + t ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hinner, norm_smul, hy, mul_one,
      Real.norm_of_nonneg ht₀]
    ring
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero, hsq]
  -- `δ² - (a² - a t + t²) = (δ - a) (δ - t) + a (δ - a) + t (δ - t)` with `a = ‖x - c‖`.
  have ha := norm_nonneg (x - c)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 htδ), mul_nonneg ha (sub_nonneg.2 hx),
    mul_nonneg ht₀ (sub_nonneg.2 htδ), mul_nonneg (mul_nonneg ha ht₀) (sub_nonneg.2 hcos)]

/-- An open ball of radius `δ` in a nontrivial real inner product space satisfies the
interior cone condition with angle `π / 3` and each radius `r` with `0 < r < δ`. -/
theorem interiorConeCondition_ball [Nontrivial E] (c : E) {δ r : ℝ} (hr : 0 < r) (hrδ : r < δ) :
    InteriorConeCondition (Metric.ball c δ) (Real.pi / 3) r := by
  refine interiorConeCondition_iff.2
    ⟨by positivity, by linarith [Real.pi_pos], hr, fun x hx => ?_⟩
  rw [Metric.mem_ball] at hx
  -- The cone of the closed ball of radius `max (dist x c) r < δ` through `x`.
  have hρ : 0 < max (dist x c) r := lt_max_of_lt_right hr
  obtain ⟨-, -, -, hcone⟩ := interiorConeCondition_iff.1 (interiorConeCondition_closedBall c hρ)
  obtain ⟨ξ, hξ, hsub⟩ := hcone x (Metric.mem_closedBall.2 (le_max_left _ _))
  exact ⟨ξ, hξ, (cone_subset_cone le_rfl (le_max_right _ _)).trans
    (hsub.trans (Metric.closedBall_subset_ball (max_lt hx hrδ)))⟩

end TauCeti
