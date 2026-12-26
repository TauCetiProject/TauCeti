/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Norm bounds and real parts of continuous linear functionals

For a continuous linear functional `f` on a seminormed space over `RCLike` scalars and a radius
`0 ≤ r`, the upper bounds of `re ∘ f` on `closedBall x r` are exactly the reals that are at least
`re (f x) + r * ‖f‖`. Hahn–Banach separation arguments use this to turn a separating real-part
bound on a ball into a bound on the norm of the separating functional. On an open ball of positive
radius the strict bound `re ∘ f < u` holds exactly when `re (f x) < u` and
`re (f x) + r * ‖f‖ ≤ u`. Similarly, for `0 ≤ r`
the real part of `f` exceeds `r * ‖x‖` at some point `x` if and only if `r < ‖f‖`; hence below
`‖f‖` the real part of `f` exceeds any given value on the closed unit ball, and vectors of the
unit ball that almost norm the terms of a family `fᵢ → f`, with errors tending to `0`, almost
norm `f`. Applying `re_apply_add_mul_norm_le_iff` on unit balls of two factors gives the `ℓ¹`
norm identity `‖Ψ ∘ inl‖ + ‖Ψ ∘ inr‖ = ‖Ψ‖` on `ℓ^∞` products `E × F`.

Rotating a vector by a unit scalar turns `f x` into the nonnegative real `‖f x‖`. So a
functional attains its norm on the closed unit ball exactly when its real part takes the value
`‖f‖` there, and exactly when its real part has a maximum there. Real parts of functionals also
commute with real-weighted series of a bounded family.

For `0 < c`, the scaled Fenchel–Young inequality `2 re (f x) ≤ ‖f‖ ^ 2 / c + c ‖x‖ ^ 2` bounds the
real part of `f` at every point, and it determines the dual norm: `‖f‖ ^ 2 / c` is the supremum of
`2 re (f x) - c ‖x‖ ^ 2` over all `x`.

A real functional with a quadratic lower bound at a vector gives the corresponding lower
bound on its dual norm (`ContinuousLinearMap.mul_norm_le_norm_of_mul_sq_le`).

The evaluation pairing `(s, φ) ↦ φ s` of a complex normed space with its dual is a continuous
real-bilinear map (`TauCeti.dualEvalL`).

## Main results

* `StrongDual.re_apply_add_mul_norm_le_iff`: for `0 ≤ r`, the real part of a functional is at
  most `u` on `closedBall x r` if and only if its value at the centre plus the radius times its
  norm is at most `u`.
* `StrongDual.re_apply_lt_and_add_mul_norm_le_iff`: for `0 < r`, the real part of a functional is
  less than `u` on `ball x r` if and only if `re (f x) < u` and `re (f x) + r * ‖f‖ ≤ u`.
* `StrongDual.exists_mul_norm_lt_re_apply_iff`: for `0 ≤ r`, the real part of `f` exceeds
  `r * ‖x‖` at some point `x` if and only if `r < ‖f‖`.
* `StrongDual.exists_norm_le_one_lt_re_apply`: below the norm of a functional, its real part
  exceeds any given value somewhere on the closed unit ball.
* `StrongDual.tendsto_re_apply_of_tendsto`: if `fᵢ → f` along a filter and unit vectors `xᵢ`
  almost norm `fᵢ` with errors tending to `0`, then `re (f xᵢ) → ‖f‖`.
* `StrongDual.norm_apply_le_of_norm_le_one`, `StrongDual.re_apply_le_norm_of_norm_le_one`: a
  functional of norm at most `1` bounds its values, and their real parts, by the norm.
* `StrongDual.norm_comp_inl_add_norm_comp_inr`: on `E × F` over `RCLike` scalars, the operator
  norm of `Ψ` equals the sum of the norms of its restrictions `Ψ.comp (.inl 𝕜 E F)` and
  `Ψ.comp (.inr 𝕜 E F)`.
* `StrongDual.exists_norm_le_one_re_apply_eq_norm_iff`,
  `StrongDual.exists_isMaxOn_re_apply_closedBall_iff`: a functional attains its norm on the
  closed unit ball exactly when its real part takes the value `‖f‖`, or has a maximum, there.
* `StrongDual.hasSum_mul_re_apply`: the real part of a functional applied to a real-weighted
  series of a bounded family.
* `StrongDual.two_mul_re_apply_le`: the scaled Fenchel–Young inequality.
* `StrongDual.sq_norm_div_le_of_forall`: an upper bound on `2 re (f x) - c ‖x‖ ^ 2` for all `x`
  bounds `‖f‖ ^ 2 / c`.
* `TauCeti.dualEvalL`: the evaluation pairing `(s, φ) ↦ φ s` of a complex normed space with its
  dual, in this order, as a continuous real-bilinear map.
-/

public section

open Filter Metric RCLike
open scoped Topology

variable {𝕜 E F : Type*}

namespace StrongDual

variable [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The real part of a continuous linear functional `f` is at most `u` on the closed ball of
radius `r ≥ 0` about `x` if and only if `re (f x) + r * ‖f‖ ≤ u`. Thus `re (f x) + r * ‖f‖` is
the least upper bound of `re ∘ f` on that ball. -/
theorem re_apply_add_mul_norm_le_iff {f : StrongDual 𝕜 E} {x : E} {r u : ℝ} (hr : 0 ≤ r) :
    re (f x) + r * ‖f‖ ≤ u ↔ ∀ y ∈ closedBall x r, re (f y) ≤ u := by
  refine ⟨fun hu y hy ↦ ?_, fun h ↦ ?_⟩
  · -- `re (f (y - x)) ≤ ‖f‖ * ‖y - x‖ ≤ ‖f‖ * r`, and `f y = f x + f (y - x)`.
    have hyx : re (f (y - x)) ≤ ‖f‖ * r :=
      (re_le_norm _).trans <| (f.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hy) (norm_nonneg f)
    rw [map_sub, map_sub] at hyx
    linarith
  have hx : re (f x) ≤ u := h x (mem_closedBall_self hr)
  rcases hr.eq_or_lt with rfl | hr
  · simpa using hx
  suffices ‖f‖ ≤ (u - re (f x)) / r by
    rw [le_div_iff₀ hr] at this
    linarith
  refine f.opNorm_le_bound' (div_nonneg (sub_nonneg.2 hx) hr.le) fun z hz ↦ ?_
  have hz : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne' hz
  -- Rotate `z` so that `f` takes a nonnegative real value on it, and rescale it to norm `r`.
  obtain ⟨a, ha, hfz⟩ := exists_norm_eq_mul_self (f z)
  have hy := h (x + ((r / ‖z‖ : ℝ) : 𝕜) • a • z) <| by
    simp [dist_eq_norm, norm_smul, ha, abs_of_pos hr, hz.ne']
  simp only [map_add, map_smul, smul_eq_mul, ← hfz, ← ofReal_mul, ofReal_re] at hy
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  field_simp at hy
  nlinarith

/-- The real part of a continuous linear functional `f` is less than `u` on the open ball of
radius `r > 0` about `x` if and only if `re (f x) < u` and `re (f x) + r * ‖f‖ ≤ u`. The first
condition is needed when `f = 0`. -/
theorem re_apply_lt_and_add_mul_norm_le_iff {f : StrongDual 𝕜 E} {x : E} {r u : ℝ} (hr : 0 < r) :
    re (f x) < u ∧ re (f x) + r * ‖f‖ ≤ u ↔ ∀ y ∈ ball x r, re (f y) < u := by
  refine ⟨fun hxu y hy ↦ ?_, fun h ↦ ⟨h x (mem_ball_self hr), ?_⟩⟩
  · -- `re (f (y - x)) ≤ ‖f‖ * ‖y - x‖`, which is `< ‖f‖ * r` unless `‖f‖ = 0`.
    have hyx : re (f (y - x)) ≤ ‖f‖ * ‖y - x‖ := (re_le_norm _).trans (f.le_opNorm _)
    rw [map_sub, map_sub] at hyx
    rcases (norm_nonneg f).eq_or_lt with hf | hf
    · rw [← hf] at hyx
      linarith [hxu.1]
    · have := mul_lt_mul_of_pos_left (mem_ball_iff_norm.1 hy) hf
      linarith [hxu.2]
  have hx : re (f x) < u := h x (mem_ball_self hr)
  by_contra! hlt
  have hf : 0 < ‖f‖ := (norm_nonneg f).lt_of_ne fun h₀ ↦ by
    rw [← h₀, mul_zero, add_zero] at hlt
    linarith
  -- The radius `(r₀ + r) / 2`, strictly between `r₀ = (u - re (f x)) / ‖f‖` and `r`, breaks the
  -- closed-ball bound.
  set r₀ := (u - re (f x)) / ‖f‖
  have hr₀ : r₀ < r := by
    rw [div_lt_iff₀ hf]
    linarith
  have hr₀' : 0 ≤ r₀ := div_nonneg (sub_nonneg.2 hx.le) hf.le
  have hle := (re_apply_add_mul_norm_le_iff (f := f) (x := x) (u := u)
    (show 0 ≤ (r₀ + r) / 2 by linarith)).2 fun y hy ↦
      (h y (closedBall_subset_ball (by linarith) hy)).le
  have hmul : r₀ * ‖f‖ = u - re (f x) := div_mul_cancel₀ _ hf.ne'
  nlinarith

/-- For `0 ≤ r`, the real part of `f` exceeds `r * ‖x‖` at some point `x` if and only if
`r < ‖f‖`. -/
theorem exists_mul_norm_lt_re_apply_iff (f : StrongDual 𝕜 E) {r : ℝ} (hr₀ : 0 ≤ r) :
    (∃ x, r * ‖x‖ < re (f x)) ↔ r < ‖f‖ := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hr ↦ ?_⟩
  · -- `r * ‖x‖ < re (f x) ≤ ‖f‖ * ‖x‖`.
    exact lt_of_mul_lt_mul_right (hx.trans_le ((re_le_norm _).trans (f.le_opNorm x)))
      (norm_nonneg x)
  obtain ⟨x, hx⟩ := f.exists_mul_lt_of_lt_opNorm hr₀ hr
  -- Rotate `x` so that `f` takes the nonnegative real value `‖f x‖` on it.
  obtain ⟨a, ha, hax⟩ := exists_norm_eq_mul_self (f x)
  refine ⟨a • x, ?_⟩
  rw [map_smul, smul_eq_mul, ← hax, ofReal_re, norm_smul, ha, one_mul]
  exact hx

/-- Below the norm of a functional, its real part exceeds any given value at a point of the
closed unit ball. -/
theorem exists_norm_le_one_lt_re_apply (f : StrongDual 𝕜 E) {r : ℝ} (hr : r < ‖f‖) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ r < re (f x) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, by simp, by simpa using hr0⟩
  obtain ⟨x, hx⟩ := (f.exists_mul_norm_lt_re_apply_iff hr0).2 hr
  have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne fun h ↦ by
    have := (re_le_norm (f x)).trans (f.le_opNorm x)
    rw [← h, mul_zero] at this hx
    linarith
  refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, ?_, ?_⟩
  · rw [norm_smul, norm_ofReal, abs_of_pos (inv_pos.2 hxpos), inv_mul_cancel₀ hxpos.ne']
  · rw [map_smul, smul_eq_mul, re_ofReal_mul, lt_inv_mul_iff₀ hxpos, mul_comm]
    exact hx

/-- A functional of norm at most `1` does not increase norms. -/
theorem norm_apply_le_of_norm_le_one {f : StrongDual 𝕜 E} (hf : ‖f‖ ≤ 1) (x : E) :
    ‖f x‖ ≤ ‖x‖ :=
  (f.le_of_opNorm_le hf x).trans_eq (one_mul _)

/-- The real part of a functional of norm at most `1` is bounded by the norm. -/
theorem re_apply_le_norm_of_norm_le_one {f : StrongDual 𝕜 E} (hf : ‖f‖ ≤ 1) (x : E) :
    re (f x) ≤ ‖x‖ :=
  (re_le_norm _).trans (norm_apply_le_of_norm_le_one hf x)

/-- On an `ℓ^∞`-normed product `E × F` over `RCLike` scalars, the operator norm of `Ψ` equals the
sum of the norms of its restrictions to the two factors. -/
theorem norm_comp_inl_add_norm_comp_inr [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (Ψ : StrongDual 𝕜 (E × F)) :
    ‖Ψ.comp (ContinuousLinearMap.inl 𝕜 E F)‖ + ‖Ψ.comp (ContinuousLinearMap.inr 𝕜 E F)‖ = ‖Ψ‖ := by
  set f₀ := Ψ.comp (.inl 𝕜 E F); set f₁ := Ψ.comp (.inr 𝕜 E F)
  refine le_antisymm ?_
    ((congrArg norm Ψ.coprod_comp_inl_inr.symm).trans_le (f₀.opNorm_coprod_le f₁))
  have hball {y₀ : E} (hy₀ : y₀ ∈ closedBall 0 1) {y₁ : F} (hy₁ : y₁ ∈ closedBall 0 1) :
      re (f₀ y₀) + re (f₁ y₁) ≤ ‖Ψ‖ := by
    have hnorm : ‖(y₀, y₁)‖ ≤ 1 := by
      simp [Prod.norm_def, mem_closedBall_zero_iff.1 hy₀, mem_closedBall_zero_iff.1 hy₁]
    rw [← map_add, Ψ.comp_inl_add_comp_inr (y₀, y₁)]
    exact (re_le_norm _).trans <|
      (Ψ.le_opNorm _).trans <| mul_le_of_le_one_right (norm_nonneg Ψ) hnorm
  have h₁ : ∀ y₁ ∈ closedBall (0 : F) 1, re (f₁ y₁) ≤ ‖Ψ‖ - ‖f₀‖ := fun y₁ hy₁ ↦ by
    have h0 := (re_apply_add_mul_norm_le_iff (f := f₀) (x := 0) (u := ‖Ψ‖ - re (f₁ y₁))
      zero_le_one).2 fun y₀ hy₀ ↦ by linarith [hball hy₀ hy₁]
    rw [map_zero, map_zero, zero_add, one_mul] at h0; linarith
  have h0 := (re_apply_add_mul_norm_le_iff (f := f₁) (x := 0) zero_le_one).2 h₁
  rw [map_zero, map_zero, zero_add, one_mul] at h0; linarith

/-- A rotation `y` of `x`, of the same norm, on which `f` takes the nonnegative real value
`‖f x‖`. -/
theorem exists_norm_eq_apply_eq_norm_apply (f : StrongDual 𝕜 E) (x : E) :
    ∃ y : E, ‖y‖ = ‖x‖ ∧ f y = ‖f x‖ := by
  obtain ⟨a, ha, hax⟩ := exists_norm_eq_mul_self (f x)
  exact ⟨a • x, by rw [norm_smul, ha, one_mul], by rw [map_smul, smul_eq_mul, hax]⟩

/-- A functional attains its norm on the closed unit ball exactly when its real part takes the
value `‖f‖` there. -/
theorem exists_norm_le_one_re_apply_eq_norm_iff {f : StrongDual 𝕜 E} :
    (∃ x : E, ‖x‖ ≤ 1 ∧ re (f x) = ‖f‖) ↔ ∃ x : E, ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖f‖ := by
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (f.unit_le_opNorm x hx).antisymm
    (h.symm.trans_le (re_le_norm _))⟩, fun ⟨x, hx, h⟩ ↦ ?_⟩
  obtain ⟨y, hy, hfy⟩ := f.exists_norm_eq_apply_eq_norm_apply x
  exact ⟨y, hy ▸ hx, by rw [hfy, ofReal_re, h]⟩

/-- A functional attains its norm on the closed unit ball exactly when its real part has a maximum
there. -/
theorem exists_isMaxOn_re_apply_closedBall_iff {f : StrongDual 𝕜 E} :
    (∃ x ∈ closedBall (0 : E) 1, IsMaxOn (fun y ↦ re (f y)) (closedBall 0 1) x) ↔
      ∃ x : E, ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖f‖ := by
  rw [← exists_norm_le_one_re_apply_eq_norm_iff]
  refine ⟨fun ⟨x, hx, hmax⟩ ↦ ⟨x, mem_closedBall_zero_iff.1 hx, ?_⟩, fun ⟨x, hx, h⟩ ↦
    ⟨x, mem_closedBall_zero_iff.2 hx, isMaxOn_iff.2 fun y hy ↦ h ▸ (re_le_norm _).trans
      (f.unit_le_opNorm y (mem_closedBall_zero_iff.1 hy))⟩⟩
  -- `re (f x)` bounds `re ∘ f` on the closed unit ball, so it is at least `‖f‖`.
  refine ((re_le_norm _).trans (f.unit_le_opNorm x (mem_closedBall_zero_iff.1 hx))).antisymm ?_
  simpa using (re_apply_add_mul_norm_le_iff (f := f) (x := 0) zero_le_one).2
    fun y hy ↦ isMaxOn_iff.1 hmax y hy

/-- The real part of a functional `L` commutes with a real-weighted series `∑' i, w i • h i` of a
bounded family `h`. -/
theorem hasSum_mul_re_apply {ι : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (L : StrongDual 𝕜 F) {w : ι → ℝ} (hw : Summable w) {h : ι → F} {C : ℝ}
    (hC : ∀ i, ‖h i‖ ≤ C) :
    HasSum (fun i ↦ w i * re (L (h i))) (re (L (∑' i, (w i : 𝕜) • h i))) := by
  have hs : Summable fun i ↦ (w i : 𝕜) • h i :=
    Summable.of_norm_bounded (hw.abs.mul_right C) fun i ↦ by
      rw [norm_smul, norm_ofReal]
      exact mul_le_mul_of_nonneg_left (hC i) (abs_nonneg _)
  simpa only [map_smul, smul_eq_mul, reCLM_apply, re_ofReal_mul] using
    reCLM.hasSum (L.hasSum hs.hasSum)

/-- The scaled Fenchel–Young inequality `2 re (f x) ≤ ‖f‖ ^ 2 / c + c ‖x‖ ^ 2` for `0 < c`. -/
theorem two_mul_re_apply_le (f : StrongDual 𝕜 E) (x : E) {c : ℝ} (hc : 0 < c) :
    2 * re (f x) ≤ ‖f‖ ^ 2 / c + c * ‖x‖ ^ 2 := by
  have h₁ : re (f x) ≤ ‖f‖ * ‖x‖ := (re_le_norm _).trans (f.le_opNorm x)
  have h₂ := two_mul_le_add_mul_sq (a := ‖x‖) (b := ‖f‖) hc
  rw [div_eq_inv_mul]
  linarith

/-- For `0 < c`, the scaled Fenchel–Young inequality determines the dual norm: if
`2 re (f x) - c ‖x‖ ^ 2 ≤ B` for every `x`, then `‖f‖ ^ 2 / c ≤ B`. For `c ≤ 0` the implication
holds because `‖f‖ ^ 2 / c ≤ 0 ≤ B`. -/
theorem sq_norm_div_le_of_forall {f : StrongDual 𝕜 E} {c B : ℝ}
    (h : ∀ x, 2 * re (f x) - c * ‖x‖ ^ 2 ≤ B) : ‖f‖ ^ 2 / c ≤ B := by
  have hB : 0 ≤ B := by simpa using h 0
  -- For `c ≤ 0` the left side is not positive.
  rcases le_or_gt c 0 with hc | hc
  · exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc).trans hB
  by_contra! hlt
  -- Otherwise `r = √(c B) < ‖f‖`, and a vector on which `re f` exceeds `r ‖x‖`, suitably
  -- rescaled, violates the bound.
  have hf : 0 < ‖f‖ := (norm_nonneg f).lt_of_ne fun h₀ ↦ by
    rw [← h₀] at hlt
    simp at hlt
    linarith
  have hr : √(c * B) < ‖f‖ := by
    rw [Real.sqrt_lt' hf]
    rwa [lt_div_iff₀ hc, mul_comm] at hlt
  obtain ⟨x, hx⟩ := (f.exists_mul_norm_lt_re_apply_iff (Real.sqrt_nonneg _)).2 hr
  have hfx : 0 < re (f x) := lt_of_le_of_lt (by positivity) hx
  have hx₀ : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne fun h₀ ↦ by
    have := (re_le_norm (f x)).trans (f.le_opNorm x)
    rw [← h₀, mul_zero] at this
    linarith
  have hcx : 0 < c * ‖x‖ ^ 2 := mul_pos hc (pow_pos hx₀ 2)
  set s : ℝ := re (f x) / (c * ‖x‖ ^ 2)
  have hs := h ((s : 𝕜) • x)
  rw [map_smul, smul_eq_mul, re_ofReal_mul, norm_smul, norm_ofReal,
    abs_of_pos (div_pos hfx hcx)] at hs
  have e : 2 * (s * re (f x)) - c * (s * ‖x‖) ^ 2 = re (f x) ^ 2 / (c * ‖x‖ ^ 2) := by
    have := hx₀.ne'
    simp only [s]
    field_simp
    ring
  rw [e, div_le_iff₀ hcx] at hs
  have h₁ : (√(c * B) * ‖x‖) ^ 2 < re (f x) ^ 2 := pow_lt_pow_left₀ hx (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h₁
  nlinarith

/-- If `fᵢ → f` along a filter `l` and each `xᵢ` lies in the closed unit ball with
`‖fᵢ‖ - εᵢ < re (fᵢ xᵢ)` for errors `εᵢ → 0`, then `re (f xᵢ) → ‖f‖`. -/
theorem tendsto_re_apply_of_tendsto {ι : Type*} {l : Filter ι} {f : StrongDual 𝕜 E}
    {fn : ι → StrongDual 𝕜 E} {xn : ι → E} {ε : ι → ℝ} (hf : Tendsto fn l (𝓝 f))
    (hε : Tendsto ε l (𝓝 0)) (hx₁ : ∀ i, ‖xn i‖ ≤ 1)
    (hx₂ : ∀ i, ‖fn i‖ - ε i < re (fn i (xn i))) :
    Tendsto (fun i ↦ re (f (xn i))) l (𝓝 ‖f‖) := by
  have hle (z : StrongDual 𝕜 E) (i : ι) : ‖z (xn i)‖ ≤ ‖z‖ :=
    z.le_of_opNorm_le_of_le le_rfl (hx₁ i) |>.trans_eq (mul_one _)
  -- Squeeze `re (f xᵢ)` between `‖f‖` and a lower bound tending to `‖f‖`.
  have hlow (i : ι) : ‖fn i‖ - ε i - ‖f - fn i‖ ≤ re (f (xn i)) := by
    have h₁ := hle (f - fn i) i
    have h₂ := abs_re_le_norm ((f - fn i) (xn i))
    rw [sub_apply] at h₁ h₂
    rw [map_sub] at h₂
    linarith [hx₂ i, neg_abs_le (re (f (xn i)) - re (fn i (xn i)))]
  have hup (i : ι) : re (f (xn i)) ≤ ‖f‖ := (re_le_norm _).trans (hle f i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
  have h₁ : Tendsto (fun i ↦ ‖f - fn i‖) l (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 hf
  simpa using (hf.norm.sub hε).sub h₁

end StrongDual

namespace ContinuousLinearMap

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A functional `f` with `α ‖v‖ ^ 2 ≤ f v` has `α ‖v‖ ≤ ‖f‖`. -/
theorem mul_norm_le_norm_of_mul_sq_le {α : ℝ} {f : StrongDual ℝ V} {v : V}
    (h : α * ‖v‖ ^ 2 ≤ f v) : α * ‖v‖ ≤ ‖f‖ := by
  rcases (norm_nonneg v).eq_or_lt' with hv | hv
  · rw [hv, mul_zero]
    exact norm_nonneg f
  · refine le_of_mul_le_mul_right ?_ hv
    calc α * ‖v‖ * ‖v‖ = α * ‖v‖ ^ 2 := by ring
      _ ≤ ‖f v‖ := h.trans (Real.le_norm_self _)
      _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v

/-- A test vector of norm at most `D * r` on which a real functional attains at least
`r ^ 2` gives a lower bound of `D⁻¹ * r` on its dual norm. -/
theorem inv_mul_le_norm_of_sq_le {D r : ℝ} {f : StrongDual ℝ V} {v : V}
    (hv : ‖v‖ ≤ D * r) (hf : r ^ 2 ≤ f v) : D⁻¹ * r ≤ ‖f‖ := by
  calc D⁻¹ * r = r ^ 2 / (D * r) := by
        by_cases hr : r = 0
        · simp [hr]
        rw [sq, mul_div_mul_right _ _ hr, div_eq_inv_mul]
    _ ≤ ‖f‖ := div_le_of_le_mul₀ ((norm_nonneg v).trans hv) (norm_nonneg f)
      (hf.trans ((Real.le_norm_self _).trans (f.le_opNorm_of_le hv)))

end ContinuousLinearMap

namespace TauCeti

section EvalPairing

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The **evaluation pairing** `(s, φ) ↦ φ s` of a complex normed space `W` with its dual `W*`, in
this order, as a continuous real-bilinear map. -/
noncomputable def dualEvalL : W →L[ℝ] StrongDual ℂ W →L[ℝ] ℂ :=
  (ContinuousLinearMap.restrictScalarsL ℂ W ℂ ℝ ℝ).flip

variable {W}

/-- The evaluation pairing evaluates as `ev(s, φ) = φ s`. -/
@[simp]
theorem dualEvalL_apply_apply (s : W) (φ : StrongDual ℂ W) : dualEvalL W s φ = φ s := by
  simp [dualEvalL]

end EvalPairing

end TauCeti
