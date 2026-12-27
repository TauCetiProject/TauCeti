/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The closed-form distance on the unit ball

For `w` and `w'` in `EuclideanSpace 𝕜 q`, with `𝕜` equal to `ℝ` or `ℂ`, this file defines the
closed-form expression
`ballDist w w' = √2 * arcosh (‖1 - ⟪w, w'⟫‖ / √((1 - ‖w‖²) (1 - ‖w'‖²)))`.
Over `ℂ` it is the closed form of the distance of the invariant Kähler metric with potential
`-log (1 - ‖w‖²)` on the unit ball, the bounded model of complex hyperbolic space. This file uses
only the expression: it does not prove the identification with a Riemannian distance.

The formula is a total function on `EuclideanSpace 𝕜 q × EuclideanSpace 𝕜 q`. Off the open unit
ball the square root and the division give junk values: for instance `ballDist w w' = 0` when
`(1 - ‖w‖²)(1 - ‖w'‖²) ≤ 0`.

## Main definitions

* `TauCeti.ballDist`: the closed-form distance on the unit ball.

## Main statements

* `TauCeti.ballDist_comm` and `TauCeti.ballDist_self`: symmetry and `ballDist w w = 0`, for all
  `w` and `w'`.
* `TauCeti.one_le_norm_one_sub_inner_div_sqrt`: on the open ball the argument of `arcosh` is at
  least `1`.
* `TauCeti.ballDist_nonneg`: `0 ≤ ballDist w w'` for `‖w‖ ≤ 1`.
* `TauCeti.ballDist_eq_zero_of_mul_nonpos`: the junk value `0` when
  `(1 - ‖w‖²)(1 - ‖w'‖²) ≤ 0`, in particular (`TauCeti.ballDist_eq_zero_of_not_lt`) when `w` lies
  in the closed ball and `w`, `w'` do not both lie in the open ball.
* `TauCeti.ballDist_zero_left`: the distance from the origin, `ballDist 0 w = √2 * artanh ‖w‖`.
  This holds for every `w`: for `‖w‖ ≥ 1` both sides are `0`.
* `TauCeti.cosh_ballDist_div_sq`:
  `cosh² (d(w, w') / √2) = ‖1 - ⟪w, w'⟫‖² / ((1 - ‖w‖²) (1 - ‖w'‖²))` on the open ball.
* `TauCeti.ballDist_triangle_zero`: the triangle inequality with the origin as middle point, from
  `‖1 - ⟪x, z⟫‖ ≤ 1 + ‖x‖ ‖z‖` and the addition formula for `cosh`.
* `TauCeti.setOf_ballDist_zero_le`: the metric balls about the origin are Euclidean balls.
* `TauCeti.ballDist_tanh_smul`: for a unit vector `v` the curve `s ↦ tanh (s / √2) • v` is a
  geodesic line through the origin: the points of parameters `s` and `t` have distance `|s - t|`.
* `TauCeti.ballDist_smul_smul_lt`: scalars of norm less than `1` strictly decrease the distance.
* `TauCeti.continuousOn_ballDist`: the distance is jointly continuous on the open ball.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Real

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

/-- The **distance on the unit ball** in closed form:
`ballDist w w' = √2 * arcosh (‖1 - ⟪w, w'⟫‖ / √((1 - ‖w‖²) (1 - ‖w'‖²)))`.
The expression is defined on all of `EuclideanSpace 𝕜 q × EuclideanSpace 𝕜 q`; its values off
the open unit ball are junk values. -/
noncomputable def ballDist (w w' : EuclideanSpace 𝕜 q) : ℝ :=
  √2 * arcosh (‖1 - inner 𝕜 w w'‖ / √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)))

/-- The unfolding lemma of `ballDist`. -/
theorem ballDist_def (w w' : EuclideanSpace 𝕜 q) :
    ballDist w w' = √2 * arcosh (‖1 - inner 𝕜 w w'‖ / √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2))) :=
  (rfl)

/-- **The junk value off the ball**: `ballDist w w' = 0` when `(1 - ‖w‖²)(1 - ‖w'‖²) ≤ 0`, for
instance when `w` or `w'` lies on the unit sphere. -/
theorem ballDist_eq_zero_of_mul_nonpos {w w' : EuclideanSpace 𝕜 q}
    (h : (1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2) ≤ 0) : ballDist w w' = 0 := by
  rw [ballDist_def, sqrt_eq_zero_of_nonpos h, div_zero]
  -- The argument of `arcosh` is `0`, and `arcosh 0 = log (0 + √(0 ^ 2 - 1)) = log 0 = 0`.
  norm_num [arcosh, sqrt_eq_zero_of_nonpos]

/-- **The junk value off the open ball**: `ballDist w w' = 0` when `w` lies in the closed unit
ball and `w` and `w'` do not both lie in the open unit ball. -/
theorem ballDist_eq_zero_of_not_lt {w w' : EuclideanSpace 𝕜 q} (hw : ‖w‖ ≤ 1)
    (h : ¬(‖w‖ < 1 ∧ ‖w'‖ < 1)) : ballDist w w' = 0 := by
  refine ballDist_eq_zero_of_mul_nonpos ?_
  rcases not_and_or.1 h with h | h <;> rw [not_lt] at h
  · simp [le_antisymm hw h]
  · exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith [norm_nonneg w]) (by nlinarith)

/-- **Symmetry**: `ballDist w w' = ballDist w' w`, since `1 - ⟪w', w⟫` is the conjugate of
`1 - ⟪w, w'⟫`. This holds for all `w` and `w'`, also off the ball. -/
theorem ballDist_comm (w w' : EuclideanSpace 𝕜 q) : ballDist w w' = ballDist w' w := by
  have h : ‖1 - inner 𝕜 w w'‖ = ‖1 - inner 𝕜 w' w‖ := by
    have hc : ‖starRingEnd 𝕜 (1 - inner 𝕜 w' w)‖ = ‖1 - inner 𝕜 w' w‖ := RCLike.norm_conj _
    simpa only [map_sub, map_one, inner_conj_symm] using hc
  rw [ballDist_def, ballDist_def, h, mul_comm (1 - ‖w‖ ^ 2)]

/-- **The distance from a point to itself**: `ballDist w w = 0`. On the open ball the argument of
`arcosh` is `1`; this also holds for every `w` off the ball. -/
@[simp]
theorem ballDist_self (w : EuclideanSpace 𝕜 q) : ballDist w w = 0 := by
  rcases eq_or_ne (1 - ‖w‖ ^ 2) 0 with h | h
  · exact ballDist_eq_zero_of_mul_nonpos (by rw [h, zero_mul])
  · rw [ballDist_def, inner_self_eq_norm_sq_to_K]
    norm_cast
    simp [sqrt_mul_self_eq_abs, h]

/-- **The argument of `arcosh` in `TauCeti.ballDist` is at least `1`** for `w` and `w'` in the
open unit ball, since `√((1 - ‖w‖²)(1 - ‖w'‖²)) ≤ 1 - ‖w‖ ‖w'‖ ≤ ‖1 - ⟪w, w'⟫‖`. This is the
hypothesis of `Real.cosh_arcosh` and `Real.arcosh_nonneg` for this argument. -/
theorem one_le_norm_one_sub_inner_div_sqrt {w w' : EuclideanSpace 𝕜 q} (hw : ‖w‖ < 1)
    (hw' : ‖w'‖ < 1) : 1 ≤ ‖1 - inner 𝕜 w w'‖ / √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) := by
  have h0 := norm_nonneg w
  have h0' := norm_nonneg w'
  refine (one_le_div (sqrt_pos.mpr (mul_pos (by nlinarith) (by nlinarith)))).mpr ?_
  calc √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) ≤ 1 - ‖w‖ * ‖w'‖ :=
        sqrt_le_iff.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (‖w‖ - ‖w'‖)]⟩
    _ ≤ 1 - ‖inner 𝕜 w w'‖ := sub_le_sub_left (norm_inner_le_norm w w') 1
    _ ≤ ‖1 - inner 𝕜 w w'‖ := by simpa using norm_sub_norm_le (1 : 𝕜) (inner 𝕜 w w')

/-- **Nonnegativity**: `0 ≤ ballDist w w'` for `‖w‖ ≤ 1` and every `w'`. On the open ball the
argument of `arcosh` is at least `1`, since
`√((1 - ‖w‖²)(1 - ‖w'‖²)) ≤ 1 - ‖w‖ ‖w'‖ ≤ ‖1 - ⟪w, w'⟫‖`; otherwise the value is the junk value
`0`. Both points off the closed ball can give a negative value. -/
theorem ballDist_nonneg {w : EuclideanSpace 𝕜 q} (hw : ‖w‖ ≤ 1) (w' : EuclideanSpace 𝕜 q) :
    0 ≤ ballDist w w' := by
  have h0 := norm_nonneg w
  have h0' := norm_nonneg w'
  by_cases hpos : 0 < (1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)
  swap
  · exact (ballDist_eq_zero_of_mul_nonpos (not_lt.mp hpos)).ge
  have hw' : ‖w'‖ < 1 := by
    have := pos_of_mul_pos_right hpos (by nlinarith)
    nlinarith
  have hw1 : ‖w‖ < 1 := by
    have := pos_of_mul_pos_left hpos (by nlinarith)
    nlinarith
  rw [ballDist_def]
  exact mul_nonneg (sqrt_nonneg 2) (arcosh_nonneg (one_le_norm_one_sub_inner_div_sqrt hw1 hw'))

/-- **The distance from the origin**: `ballDist 0 w = √2 * artanh ‖w‖`. For `‖w‖ ≥ 1` both sides
are `0` (`TauCeti.ballDist_eq_zero_of_mul_nonpos` and `Real.artanh_eq_zero_iff`). -/
theorem ballDist_zero_left (w : EuclideanSpace 𝕜 q) : ballDist 0 w = √2 * artanh ‖w‖ := by
  rcases lt_or_ge ‖w‖ 1 with hw | hw
  · have h0 : ballDist 0 w = √2 * arcosh (1 / √(1 - ‖w‖ ^ 2)) := by
      simp [ballDist_def, inner_zero_left]
    rw [h0, ← cosh_artanh ⟨by linarith [norm_nonneg w], hw⟩,
      arcosh_cosh (artanh_nonneg (norm_nonneg w))]
  · rw [ballDist_eq_zero_of_mul_nonpos (by rw [norm_zero]; nlinarith),
      artanh_eq_zero_iff.mpr (Or.inr (Or.inr hw)), mul_zero]

variable {x z w w' : EuclideanSpace 𝕜 q}

/-- **The distance on the ball in terms of the Hermitian form**:
`cosh² (d(w, w') / √2) = ‖1 - ⟪w, w'⟫‖² / ((1 - ‖w‖²) (1 - ‖w'‖²))` for `w` and `w'` in the open
unit ball. -/
theorem cosh_ballDist_div_sq (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    cosh (ballDist w w' / √2) ^ 2 =
      ‖1 - inner 𝕜 w w'‖ ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) := by
  have h : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg w'])
  rw [ballDist_def, mul_div_cancel_left₀ _ (by positivity),
    cosh_arcosh (one_le_norm_one_sub_inner_div_sqrt hw hw'), div_pow, sq_sqrt h]

/-- **The triangle inequality with the origin as middle point**:
`ballDist x z ≤ ballDist x 0 + ballDist 0 z` for `x` in the closed unit ball. If `x` lies on the
unit sphere or `z` outside the open ball, then `ballDist x z` is the junk value `0`. -/
theorem ballDist_triangle_zero (hx : ‖x‖ ≤ 1) (z : EuclideanSpace 𝕜 q) :
    ballDist x z ≤ ballDist x 0 + ballDist 0 z := by
  by_cases hxz : ‖x‖ < 1 ∧ ‖z‖ < 1
  swap
  · rw [ballDist_eq_zero_of_not_lt hx hxz]
    exact add_nonneg (ballDist_nonneg hx 0) (ballDist_nonneg (by simp) z)
  obtain ⟨hx, hz⟩ := hxz
  have hx' : ‖x‖ ∈ Set.Ioo (-1) 1 := ⟨by linarith [norm_nonneg x], hx⟩
  have hz' : ‖z‖ ∈ Set.Ioo (-1) 1 := ⟨by linarith [norm_nonneg z], hz⟩
  have h1 := one_le_norm_one_sub_inner_div_sqrt hx hz
  have hxp : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hzp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hs : 0 ≤ artanh ‖x‖ + artanh ‖z‖ :=
    add_nonneg (artanh_nonneg (norm_nonneg x)) (artanh_nonneg (norm_nonneg z))
  have hc : cosh (artanh ‖x‖ + artanh ‖z‖) =
      (1 + ‖x‖ * ‖z‖) / √((1 - ‖x‖ ^ 2) * (1 - ‖z‖ ^ 2)) := by
    rw [cosh_add, cosh_artanh hx', cosh_artanh hz', sinh_artanh hx', sinh_artanh hz',
      sqrt_mul hxp.le]
    have := sqrt_pos.2 hxp
    have := sqrt_pos.2 hzp
    field_simp
  rw [ballDist_comm x 0, ballDist_zero_left, ballDist_zero_left, ← mul_add, ballDist_def]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg 2)
  rw [← arcosh_cosh hs]
  refine (arcosh_le_arcosh (zero_lt_one.trans_le h1) (cosh_pos _)).2 ?_
  rw [hc]
  gcongr
  calc ‖1 - inner 𝕜 x z‖ ≤ ‖(1 : 𝕜)‖ + ‖inner 𝕜 x z‖ := norm_sub_le _ _
    _ ≤ 1 + ‖x‖ * ‖z‖ := by rw [norm_one]; gcongr; exact norm_inner_le_norm x z

/-- **The metric balls about the origin** are Euclidean balls: the points of the open unit ball at
distance at most `r` from the origin form the closed ball of radius `tanh (r / √2)`. In particular
they form a compact set. -/
theorem setOf_ballDist_zero_le (r : ℝ) :
    {w : EuclideanSpace 𝕜 q | ‖w‖ < 1 ∧ ballDist 0 w ≤ r} =
      Metric.closedBall 0 (tanh (r / √2)) := by
  have h2 : 0 < √2 := by positivity
  have ht := tanh_bijOn.mapsTo (Set.mem_univ (r / √2))
  ext w
  have h : ‖w‖ < 1 → (ballDist 0 w ≤ r ↔ ‖w‖ ≤ tanh (r / √2)) := fun hw ↦ by
    rw [ballDist_zero_left, mul_comm, ← le_div_iff₀ h2]
    -- Compare `artanh ‖w‖` with `r / √2 = artanh (tanh (r / √2))`.
    simpa only [artanh_tanh] using
      artanh_le_artanh_iff ⟨by linarith [norm_nonneg w], hw⟩ ht
  rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  exact ⟨fun ⟨hw, hr⟩ ↦ (h hw).1 hr, fun hr ↦ ⟨hr.trans_lt ht.2, (h (hr.trans_lt ht.2)).2 hr⟩⟩

/-- **Geodesic lines through the origin**: for a unit vector `v` the curve `s ↦ tanh (s / √2) • v`
is an isometric embedding of the line, `d(tanh (s / √2) • v, tanh (t / √2) • v) = |s - t|`. -/
theorem ballDist_tanh_smul {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1) (s t : ℝ) :
    ballDist ((tanh (s / √2) : 𝕜) • v) ((tanh (t / √2) : 𝕜) • v) = |s - t| := by
  have h2 : 0 < √2 := by positivity
  have h (a b : ℝ) : ‖1 - inner 𝕜 ((tanh a : 𝕜) • v) ((tanh b : 𝕜) • v)‖ /
      √((1 - ‖(tanh a : 𝕜) • v‖ ^ 2) * (1 - ‖(tanh b : 𝕜) • v‖ ^ 2)) = cosh (a - b) := by
    have hn (c : ℝ) : 1 - ‖(tanh c : 𝕜) • v‖ ^ 2 = (cosh c ^ 2)⁻¹ := by
      rw [norm_smul, hv, mul_one, RCLike.norm_ofReal, sq_abs, tanh_eq_sinh_div_cosh, div_pow]
      have := cosh_sq c
      have := cosh_pos c
      field_simp
      linarith
    have hi : 1 - inner 𝕜 ((tanh a : 𝕜) • v) ((tanh b : 𝕜) • v) =
        ((cosh (a - b) / (cosh a * cosh b) : ℝ) : 𝕜) := by
      have hr : 1 - tanh a * tanh b = cosh (a - b) / (cosh a * cosh b) := by
        have := cosh_pos a
        have := cosh_pos b
        rw [cosh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
        field_simp
      rw [← hr, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      simp
    have := cosh_pos a
    have := cosh_pos b
    have := cosh_pos (a - b)
    have hs : √((cosh a ^ 2)⁻¹ * (cosh b ^ 2)⁻¹) = (cosh a * cosh b)⁻¹ := by
      rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      field_simp
    rw [hn, hn, hi, RCLike.norm_ofReal, abs_of_pos (by positivity), hs]
    field_simp
  rw [ballDist_def, h, ← cosh_abs, arcosh_cosh (abs_nonneg _), ← sub_div, abs_div,
    abs_of_pos h2, mul_div_cancel₀ _ h2.ne']

/-- The polynomial inequality behind `TauCeti.ballDist_smul_smul_lt`, where `α` and `β` are the
norms of two points, `s` and `p` the norm and the real part of their inner product, and `t` the
squared norm of the scalar. -/
private theorem mul_lt_mul_of_scaling {α β s p t : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hβ : 0 ≤ β)
    (hβ1 : β < 1) (hs : 0 ≤ s) (hsαβ : s ≤ α * β) (hps : p ≤ s) (hne : 0 < α ^ 2 + β ^ 2 - 2 * p)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    (1 - 2 * t * p + t ^ 2 * s ^ 2) * ((1 - α ^ 2) * (1 - β ^ 2)) <
      (1 - 2 * p + s ^ 2) * ((1 - t * α ^ 2) * (1 - t * β ^ 2)) := by
  have hm : α * β < 1 := (mul_le_of_le_one_right hα hβ1.le).trans_lt hα1
  -- The difference is `(1 - t) * ((1 - t) * X + t * Y)` with `X > 0` and `Y ≥ 0`.
  have hX : 0 < α ^ 2 + β ^ 2 - 2 * p + s ^ 2 - (α * β) ^ 2 := by
    have h1 : 0 < (1 - α * β) * (α ^ 2 + β ^ 2 - 2 * p) := mul_pos (by linarith) hne
    nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (α - β)),
      mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.2 hps), sq_nonneg (α * β - s)]
  have hY : 0 ≤ (α ^ 2 + β ^ 2) * (1 - s ^ 2) - 2 * p * (1 - (α * β) ^ 2) -
      2 * ((α * β) ^ 2 - s ^ 2) := by
    have h1 : 0 ≤ (α - β) ^ 2 * (1 - s ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    have h2 : 0 ≤ (s - p) * (1 - (α * β) ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    have h3 : 0 ≤ (α * β - s) * ((1 - α * β) * (1 - s)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  have h : 0 < (1 - t) * ((1 - t) * (α ^ 2 + β ^ 2 - 2 * p + s ^ 2 - (α * β) ^ 2) +
      t * ((α ^ 2 + β ^ 2) * (1 - s ^ 2) - 2 * p * (1 - (α * β) ^ 2) -
        2 * ((α * β) ^ 2 - s ^ 2))) :=
    mul_pos (by linarith)
      (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hX) (mul_nonneg ht hY))
  linarith

/-- **Scalars of norm less than `1` strictly decrease the distance on the ball**:
`ballDist (r • w) (r • w') < ballDist w w'` for `‖r‖ < 1` and distinct points `w`, `w'` of the open
unit ball. -/
theorem ballDist_smul_smul_lt {r : 𝕜} (hr : ‖r‖ < 1) (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1)
    (hne : w ≠ w') : ballDist (r • w) (r • w') < ballDist w w' := by
  have hsmul {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ < 1) : ‖r • v‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg r) hv.le).trans_lt hr
  have hpos {v v' : EuclideanSpace 𝕜 q} (hv : ‖v‖ < 1) (hv' : ‖v'‖ < 1) :
      0 < (1 - ‖v‖ ^ 2) * (1 - ‖v'‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg v]) (by nlinarith [norm_nonneg v'])
  have hn (z : 𝕜) : ‖1 - z‖ ^ 2 = 1 - 2 * RCLike.re z + ‖z‖ ^ 2 := by
    rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def, map_sub, map_sub, RCLike.one_re,
      RCLike.one_im]
    ring
  have hi : inner 𝕜 (r • w) (r • w') = ((‖r‖ ^ 2 : ℝ) : 𝕜) * inner 𝕜 w w' := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul, RCLike.ofReal_pow]
  have hd : 0 < ‖w‖ ^ 2 + ‖w'‖ ^ 2 - 2 * RCLike.re (inner 𝕜 w w') := by
    have h := norm_sub_sq (𝕜 := 𝕜) w w'
    have := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
    linarith
  have key := mul_lt_mul_of_scaling (norm_nonneg w) hw (norm_nonneg w') hw' (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := 𝕜) w w') (RCLike.re_le_norm _) hd (sq_nonneg ‖r‖)
    (by nlinarith [norm_nonneg r])
  -- The square of the argument of `arcosh`, at `w`, `w'` and at `r • w`, `r • w'`.
  have hsq {v v' : EuclideanSpace 𝕜 q} (hv : ‖v‖ < 1) (hv' : ‖v'‖ < 1) :
      (‖1 - inner 𝕜 v v'‖ / √((1 - ‖v‖ ^ 2) * (1 - ‖v'‖ ^ 2))) ^ 2 =
        (1 - 2 * RCLike.re (inner 𝕜 v v') + ‖inner 𝕜 v v'‖ ^ 2) /
          ((1 - ‖v‖ ^ 2) * (1 - ‖v'‖ ^ 2)) := by
    rw [div_pow, sq_sqrt (hpos hv hv').le, hn]
  have hsqr : (‖1 - inner 𝕜 (r • w) (r • w')‖ /
      √((1 - ‖r • w‖ ^ 2) * (1 - ‖r • w'‖ ^ 2))) ^ 2 =
        (1 - 2 * ‖r‖ ^ 2 * RCLike.re (inner 𝕜 w w') + (‖r‖ ^ 2) ^ 2 * ‖inner 𝕜 w w'‖ ^ 2) /
          ((1 - ‖r‖ ^ 2 * ‖w‖ ^ 2) * (1 - ‖r‖ ^ 2 * ‖w'‖ ^ 2)) := by
    rw [hsq (hsmul hw) (hsmul hw')]
    simp only [hi, RCLike.re_ofReal_mul, norm_mul, RCLike.norm_ofReal, abs_pow, abs_norm,
      norm_smul, mul_pow, mul_assoc]
  have hposr : 0 < (1 - ‖r‖ ^ 2 * ‖w‖ ^ 2) * (1 - ‖r‖ ^ 2 * ‖w'‖ ^ 2) := by
    simpa only [norm_smul, mul_pow] using hpos (hsmul hw) (hsmul hw')
  have h1 := one_le_norm_one_sub_inner_div_sqrt hw hw'
  have h1' := one_le_norm_one_sub_inner_div_sqrt (hsmul hw) (hsmul hw')
  rw [ballDist_def, ballDist_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [arcosh_lt_arcosh (by linarith) (by linarith)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [hsqr, hsq hw hw', div_lt_div_iff₀ hposr (hpos hw hw')]
  exact key

/-- The distance is jointly continuous on the open unit ball. -/
theorem continuousOn_ballDist :
    ContinuousOn (fun p : EuclideanSpace 𝕜 q × EuclideanSpace 𝕜 q ↦ ballDist p.1 p.2)
      (Metric.ball 0 1 ×ˢ Metric.ball 0 1) := by
  simp only [ballDist_def]
  refine continuousOn_const.mul (continuousOn_arcosh.comp (.div (by fun_prop) (by fun_prop) ?_) ?_)
  · rintro ⟨w, w'⟩ ⟨hw, hw'⟩
    rw [mem_ball_zero_iff] at hw hw'
    exact (sqrt_pos.2 (mul_pos (by nlinarith [norm_nonneg w])
      (by nlinarith [norm_nonneg w']))).ne'
  · rintro ⟨w, w'⟩ ⟨hw, hw'⟩
    exact one_le_norm_one_sub_inner_div_sqrt (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hw')

end TauCeti
