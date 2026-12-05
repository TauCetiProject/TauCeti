/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Filter.Extr

/-!
# The Cauchy point of a trust-region subproblem

A trust-region method minimizes, at each iterate, a quadratic model
`m(p) = ⟪g, p⟫ + ⟪p, B p⟫ / 2` of the change in the objective over a ball `‖p‖ ≤ Δ`, where `g`
is the gradient and `B` is a model Hessian, then accepts or rejects the step and updates the
radius. The standard global convergence analysis of such methods, under a suitable radius update
rule and regularity hypotheses on the objective and the model Hessians, asks the subproblem solve
to decrease the model by at least a fixed fraction of the decrease achieved by the
*Cauchy point*, the minimizer of the model along the steepest descent direction `-g` inside the
ball.

This file defines

* `TauCeti.trModel`: the quadratic model `⟪g, p⟫ + ⟪p, B p⟫ / 2`, without constant term;
* `TauCeti.cauchyPoint`: the Cauchy point, which for `Δ ≥ 0` is the step along `-g` of length at
  most `Δ` that minimizes the model along that ray;
* `TauCeti.cauchyBound`: the guaranteed decrease `‖g‖ / 2 * min Δ (‖g‖ / ‖B‖)`, read as
  `‖g‖ / 2 * Δ` when `B = 0`.

The main results are

* `TauCeti.norm_cauchyPoint_le` and `TauCeti.trModel_cauchyPoint_le`: the Cauchy point lies in
  the trust region and decreases the model by at least `cauchyBound`;
* `TauCeti.trModel_le_of_isMinOn`: hence so does every exact minimizer of the model on the
  trust region;
* `TauCeti.cauchyBound_pos` and `TauCeti.le_cauchyBound_of_norm_le`: the guaranteed decrease is
  positive for a nonzero gradient and a positive radius, and bounded below uniformly in model
  Hessians of bounded norm, which is how it enters global convergence proofs.

No symmetry of `B` is needed. See Nocedal and Wright, *Numerical Optimization*, 2nd ed.,
§4.1, (4.11)–(4.12) and Lemma 4.3.
-/

public section

open Metric
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The quadratic model -/

/-- The quadratic trust-region model `m(p) = ⟪g, p⟫ + ⟪p, B p⟫ / 2` for the step `p`, given
the gradient `g` and the model Hessian `B` (Nocedal–Wright (4.2), without its constant term). -/
noncomputable def trModel (g : E) (B : E →L[ℝ] E) (p : E) : ℝ :=
  ⟪g, p⟫_ℝ + ⟪p, B p⟫_ℝ / 2

/-- Unfold the trust-region model. -/
theorem trModel_def (g : E) (B : E →L[ℝ] E) (p : E) :
    trModel g B p = ⟪g, p⟫_ℝ + ⟪p, B p⟫_ℝ / 2 := by
  rw [trModel]

/-- The model vanishes at the zero step. -/
@[simp] theorem trModel_zero_right (g : E) (B : E →L[ℝ] E) : trModel g B 0 = 0 := by
  simp [trModel_def]

/-- The model along the line through a direction `v` is a quadratic polynomial in the step
length. -/
theorem trModel_smul (g : E) (B : E →L[ℝ] E) (c : ℝ) (v : E) :
    trModel g B (c • v) = c * ⟪g, v⟫_ℝ + c ^ 2 * ⟪v, B v⟫_ℝ / 2 := by
  rw [trModel_def, map_smul, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The model along the steepest-descent direction `-g`. -/
private theorem trModel_neg_smul_self (g : E) (B : E →L[ℝ] E) (s : ℝ) :
    trModel g B (-s • g) = -(s * ‖g‖ ^ 2) + s ^ 2 * ⟪g, B g⟫_ℝ / 2 := by
  rw [trModel_smul, real_inner_self_eq_norm_sq]
  ring

/-! ### The Cauchy point -/

/-- The Cauchy point of the trust-region subproblem with gradient `g`, model Hessian `B` and
radius `Δ`, given by the closed form (4.11)–(4.12) of Nocedal–Wright, which for `Δ ≥ 0` is the
minimizer of the model along `-g` within the trust region. For `g ≠ 0` and `Δ ≥ 0`, it is the
boundary point `-(Δ / ‖g‖) • g` when the model has nonpositive curvature `⟪g, B g⟫` along `g`,
and otherwise the critical point `-(‖g‖ ^ 2 / ⟪g, B g⟫) • g` of the model along `-g`, cut off at
the boundary. It is `0` when `g = 0`. -/
noncomputable def cauchyPoint (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : E :=
  if ⟪g, B g⟫_ℝ ≤ 0 then -(Δ / ‖g‖) • g
  else -(min (‖g‖ ^ 3 / (Δ * ⟪g, B g⟫_ℝ)) 1 * (Δ / ‖g‖)) • g

/-- With nonpositive curvature along `g`, the Cauchy point is `-(Δ / ‖g‖) • g`, which lies on
the boundary of the trust region when `g ≠ 0` and `Δ ≥ 0`. -/
theorem cauchyPoint_of_inner_nonpos {g : E} {B : E →L[ℝ] E} (Δ : ℝ) (h : ⟪g, B g⟫_ℝ ≤ 0) :
    cauchyPoint g B Δ = -(Δ / ‖g‖) • g := by
  simp only [cauchyPoint, h, ↓reduceIte]

/-- With positive curvature along `g`, the Cauchy point is given by this closed form, which for
`Δ ≥ 0` is the minimizer of the model along `-g`, cut off at the boundary of the trust region. -/
theorem cauchyPoint_of_inner_pos {g : E} {B : E →L[ℝ] E} (Δ : ℝ) (h : 0 < ⟪g, B g⟫_ℝ) :
    cauchyPoint g B Δ = -(min (‖g‖ ^ 3 / (Δ * ⟪g, B g⟫_ℝ)) 1 * (Δ / ‖g‖)) • g := by
  simp only [cauchyPoint, h.not_ge, ↓reduceIte]

/-- The Cauchy point of a zero gradient is the zero step. -/
@[simp] theorem cauchyPoint_zero_left (B : E →L[ℝ] E) (Δ : ℝ) : cauchyPoint 0 B Δ = 0 := by
  simp [cauchyPoint]

/-- For a nonnegative radius `Δ`, the Cauchy point lies in the trust region. -/
theorem norm_cauchyPoint_le (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖cauchyPoint g B Δ‖ ≤ Δ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simpa using hΔ
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  rcases le_or_gt ⟪g, B g⟫_ℝ 0 with hq | hq
  · rw [cauchyPoint_of_inner_nonpos Δ hq, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ Δ hn]
  · have hτ : 0 ≤ min (‖g‖ ^ 3 / (Δ * ⟪g, B g⟫_ℝ)) 1 := le_min (by positivity) zero_le_one
    rw [cauchyPoint_of_inner_pos Δ hq, norm_smul, norm_neg,
      Real.norm_of_nonneg (mul_nonneg hτ (by positivity)), mul_assoc, div_mul_cancel₀ Δ hn]
    exact mul_le_of_le_one_left hΔ (min_le_right _ _)

/-! ### The Cauchy decrease -/

/-- The decrease of the trust-region model guaranteed by the Cauchy point,
`‖g‖ / 2 * min Δ (‖g‖ / ‖B‖)`, read as `‖g‖ / 2 * Δ` when `B = 0`. This is the right-hand side
of Nocedal–Wright (4.20) with the constant `c₁ = 1/2` of their Lemma 4.3; the case split
avoids the junk value `‖g‖ / 0 = 0`, which would make the bound vanish at `B = 0`. -/
noncomputable def cauchyBound (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : ℝ :=
  ‖g‖ / 2 * (if ‖B‖ = 0 then Δ else min Δ (‖g‖ / ‖B‖))

/-- The Cauchy decrease for the zero model Hessian. -/
theorem cauchyBound_of_norm_eq_zero (g : E) {B : E →L[ℝ] E} (Δ : ℝ) (hB : ‖B‖ = 0) :
    cauchyBound g B Δ = ‖g‖ / 2 * Δ := by
  simp only [cauchyBound, hB, ↓reduceIte]

/-- The Cauchy decrease for a nonzero model Hessian. -/
theorem cauchyBound_of_norm_ne_zero (g : E) {B : E →L[ℝ] E} (Δ : ℝ) (hB : ‖B‖ ≠ 0) :
    cauchyBound g B Δ = ‖g‖ / 2 * min Δ (‖g‖ / ‖B‖) := by
  simp only [cauchyBound, hB, ↓reduceIte]

/-- The Cauchy decrease of a zero gradient vanishes. -/
@[simp] theorem cauchyBound_zero_left (B : E →L[ℝ] E) (Δ : ℝ) : cauchyBound 0 B Δ = 0 := by
  simp [cauchyBound]

/-- The Cauchy decrease is at most `‖g‖ / 2 * Δ`, the value it takes when `B = 0`. -/
theorem cauchyBound_le (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : cauchyBound g B Δ ≤ ‖g‖ / 2 * Δ := by
  rcases eq_or_ne ‖B‖ 0 with hB | hB
  · rw [cauchyBound_of_norm_eq_zero g Δ hB]
  · rw [cauchyBound_of_norm_ne_zero g Δ hB]
    gcongr
    exact min_le_left _ _

/-- A bound `‖B‖ ≤ β` on the model Hessian bounds the Cauchy decrease below by
`‖g‖ / 2 * min Δ (‖g‖ / β)`. -/
theorem le_cauchyBound_of_norm_le (g : E) {B : E →L[ℝ] E} (Δ : ℝ) {β : ℝ} (hB : ‖B‖ ≤ β) :
    ‖g‖ / 2 * min Δ (‖g‖ / β) ≤ cauchyBound g B Δ := by
  rcases eq_or_ne ‖B‖ 0 with hB0 | hB0
  · rw [cauchyBound_of_norm_eq_zero g Δ hB0]
    gcongr
    exact min_le_left _ _
  · rw [cauchyBound_of_norm_ne_zero g Δ hB0]
    gcongr

/-- For a nonnegative radius, the Cauchy decrease is nonnegative. -/
theorem cauchyBound_nonneg (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ cauchyBound g B Δ := by
  rcases eq_or_ne ‖B‖ 0 with hB | hB
  · rw [cauchyBound_of_norm_eq_zero g Δ hB]
    positivity
  · rw [cauchyBound_of_norm_ne_zero g Δ hB]
    exact mul_nonneg (by positivity) (le_min hΔ (by positivity))

/-- For a nonzero gradient and a positive radius, the Cauchy decrease is positive. -/
theorem cauchyBound_pos {g : E} (B : E →L[ℝ] E) {Δ : ℝ} (hg : g ≠ 0) (hΔ : 0 < Δ) :
    0 < cauchyBound g B Δ := by
  rcases eq_or_ne ‖B‖ 0 with hB | hB
  · rw [cauchyBound_of_norm_eq_zero g Δ hB]
    positivity
  · rw [cauchyBound_of_norm_ne_zero g Δ hB]
    have : 0 < ‖B‖ := (norm_nonneg B).lt_of_ne' hB
    exact mul_pos (by positivity) (lt_min hΔ (by positivity))

/-- At the boundary point `-(Δ / ‖g‖) • g`, the model decreases by at least `‖g‖ / 2 * Δ`
unless the curvature along `g` is large: `Δ * ⟪g, B g⟫ ≤ ‖g‖ ^ 3`. -/
private theorem trModel_neg_div_smul_self_le {g : E} (B : E →L[ℝ] E) {Δ : ℝ} (hg : g ≠ 0)
    (hΔ : 0 ≤ Δ) (hq : Δ * ⟪g, B g⟫_ℝ ≤ ‖g‖ ^ 3) :
    trModel g B (-(Δ / ‖g‖) • g) ≤ -(‖g‖ / 2 * Δ) := by
  rw [trModel_neg_smul_self]
  have h1 : Δ / ‖g‖ * ‖g‖ ^ 2 = Δ * ‖g‖ := by field_simp
  have h2 : (Δ / ‖g‖) ^ 2 * ⟪g, B g⟫_ℝ / 2 ≤ ‖g‖ / 2 * Δ := by
    rw [div_pow, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq hΔ]
  linarith

/-- **Cauchy decrease.** For a nonnegative radius `Δ`, the Cauchy point decreases the
trust-region model by at least `cauchyBound g B Δ`.
See Nocedal and Wright, *Numerical Optimization*, 2nd ed., Lemma 4.3. -/
theorem trModel_cauchyPoint_le (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    trModel g B (cauchyPoint g B Δ) ≤ -cauchyBound g B Δ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  set q := ⟪g, B g⟫_ℝ
  rcases le_or_gt q 0 with hq | hq
  · -- Nonpositive curvature: the Cauchy point is on the boundary.
    rw [cauchyPoint_of_inner_nonpos Δ hq]
    exact (trModel_neg_div_smul_self_le B hg hΔ
      ((mul_nonpos_of_nonneg_of_nonpos hΔ hq).trans (by positivity))).trans
      (neg_le_neg (cauchyBound_le g B Δ))
  rw [cauchyPoint_of_inner_pos Δ hq]
  rcases le_total (Δ * q) (‖g‖ ^ 3) with hΔq | hΔq
  · -- The minimizer of the model along `-g` lies outside the ball, or on its boundary.
    have hτ : min (‖g‖ ^ 3 / (Δ * q)) 1 * (Δ / ‖g‖) = Δ / ‖g‖ := by
      rcases hΔ.eq_or_lt with rfl | hΔ0
      · simp
      rw [min_eq_right ((one_le_div₀ (mul_pos hΔ0 hq)).2 hΔq), one_mul]
    rw [hτ]
    exact (trModel_neg_div_smul_self_le B hg hΔ hΔq).trans (neg_le_neg (cauchyBound_le g B Δ))
  -- The minimizer `-(‖g‖ ^ 2 / q) • g` of the model along `-g` lies inside the ball, and there
  -- the model takes the value `-‖g‖ ^ 4 / (2 q)`; Cauchy–Schwarz gives `q ≤ ‖B‖ ‖g‖ ^ 2`.
  have hΔ0 : 0 < Δ := pos_of_mul_pos_left ((by positivity : 0 < ‖g‖ ^ 3).trans_le hΔq) hq.le
  have hqB : q ≤ ‖B‖ * ‖g‖ ^ 2 :=
    calc q ≤ ‖g‖ * ‖B g‖ := real_inner_le_norm g (B g)
      _ ≤ ‖g‖ * (‖B‖ * ‖g‖) := by gcongr; exact B.le_opNorm g
      _ = ‖B‖ * ‖g‖ ^ 2 := by ring
  have hB : 0 < ‖B‖ := pos_of_mul_pos_left (hq.trans_le hqB) (by positivity)
  rw [min_eq_left ((div_le_one₀ (mul_pos hΔ0 hq)).2 hΔq), cauchyBound_of_norm_ne_zero g Δ hB.ne',
    trModel_neg_smul_self]
  have hval : -(‖g‖ ^ 3 / (Δ * q) * (Δ / ‖g‖) * ‖g‖ ^ 2) +
      (‖g‖ ^ 3 / (Δ * q) * (Δ / ‖g‖)) ^ 2 * q / 2 = -(‖g‖ ^ 4 / (2 * q)) := by
    field_simp
    ring
  rw [hval, neg_le_neg_iff]
  calc ‖g‖ / 2 * min Δ (‖g‖ / ‖B‖) ≤ ‖g‖ / 2 * (‖g‖ / ‖B‖) := by gcongr; exact min_le_right _ _
    _ ≤ ‖g‖ ^ 4 / (2 * q) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hqB (by positivity : (0 : ℝ) ≤ ‖g‖ ^ 2)]

/-- An exact minimizer of the trust-region model on the ball of radius `Δ` decreases the model
by at least `cauchyBound g B Δ`, since the Cauchy point lies in that ball. -/
theorem trModel_le_of_isMinOn {g : E} {B : E →L[ℝ] E} {Δ : ℝ} {p : E} (hΔ : 0 ≤ Δ)
    (hp : IsMinOn (trModel g B) (closedBall 0 Δ) p) :
    trModel g B p ≤ -cauchyBound g B Δ :=
  (hp (mem_closedBall_zero_iff.2 (norm_cauchyPoint_le g B hΔ))).trans
    (trModel_cauchyPoint_le g B hΔ)

end TauCeti
