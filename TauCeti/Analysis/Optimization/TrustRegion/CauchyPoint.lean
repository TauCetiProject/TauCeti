/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The Cauchy point of a trust-region subproblem

A trust-region method seeks, at each iterate, an approximate minimizer of a quadratic model
`m(p) = ⟪g, p⟫ + ⟪p, B p⟫ / 2` of the change in the objective within a ball `‖p‖ ≤ Δ`, where `g`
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
* `TauCeti.cauchyBound`: the lower bound `‖g‖ / 2 * min Δ (‖g‖ / ‖B‖)` on the decrease achieved
  by the Cauchy point, read as `‖g‖ / 2 * Δ` when `‖B‖ = 0`.

The main results are

* `TauCeti.isMinOn_trModel_cauchyPoint`: for `Δ ≥ 0`, the Cauchy point minimizes the model on the
  part of the ray along `-g` inside the trust region;
* `TauCeti.norm_cauchyPoint_le` and `TauCeti.trModel_cauchyPoint_le`: for `Δ ≥ 0`, the Cauchy
  point lies in the trust region and decreases the model by at least `cauchyBound`;
* `TauCeti.trModel_le_of_isMinOn`: hence, for `Δ ≥ 0`, so does every minimizer of the model on the
  closed ball of radius `Δ`;
* `TauCeti.cauchyBound_pos` and `TauCeti.le_cauchyBound_of_norm_le`: the bound `cauchyBound` is
  positive for a gradient of positive norm and a positive radius, and bounded below uniformly in
  model Hessians of bounded norm, which is how it enters global convergence proofs.

No symmetry of `B` is needed, and the norm need not separate points. See Nocedal and Wright,
*Numerical Optimization*, 2nd ed., §4.1, (4.11)–(4.12) and Lemma 4.3.
-/

public section

open Metric Set
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]

section InnerProductSpace

variable [InnerProductSpace ℝ E]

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

/-- With the zero model Hessian, the model is the linear term `⟪g, p⟫`. -/
@[simp] theorem trModel_zero_hessian (g p : E) : trModel g 0 p = ⟪g, p⟫_ℝ := by
  simp [trModel_def]

/-- The model along the line through a direction `v` is a quadratic polynomial in the signed
scalar `c`. -/
theorem trModel_smul (g : E) (B : E →L[ℝ] E) (c : ℝ) (v : E) :
    trModel g B (c • v) = c * ⟪g, v⟫_ℝ + c ^ 2 * ⟪v, B v⟫_ℝ / 2 := by
  simp only [trModel_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The model along the steepest-descent direction `-g`. -/
private theorem trModel_neg_smul_self (g : E) (B : E →L[ℝ] E) (s : ℝ) :
    trModel g B (-s • g) = -(s * ‖g‖ ^ 2) + s ^ 2 * ⟪g, B g⟫_ℝ / 2 := by
  rw [trModel_smul, real_inner_self_eq_norm_sq]
  ring

/-- The curvature of the model along `g` is bounded by `‖B‖ * ‖g‖ ^ 2`. -/
private theorem abs_inner_apply_self_le (g : E) (B : E →L[ℝ] E) :
    |⟪g, B g⟫_ℝ| ≤ ‖B‖ * ‖g‖ ^ 2 :=
  calc |⟪g, B g⟫_ℝ| ≤ ‖g‖ * ‖B g‖ := abs_real_inner_le_norm g (B g)
    _ ≤ ‖g‖ * (‖B‖ * ‖g‖) := by gcongr; exact B.le_opNorm g
    _ = ‖B‖ * ‖g‖ ^ 2 := by ring

/-- A step `-τ • g` with `0 ≤ τ ≤ Δ / ‖g‖` lies in the trust region of radius `Δ ≥ 0`. -/
private theorem norm_neg_smul_self_le {g : E} {τ Δ : ℝ} (hΔ : 0 ≤ Δ) (hτ : 0 ≤ τ)
    (h : τ ≤ Δ / ‖g‖) : ‖-τ • g‖ ≤ Δ := by
  rw [norm_smul, norm_neg, Real.norm_of_nonneg hτ]
  rcases (norm_nonneg g).eq_or_lt with hg | hg
  · simpa [← hg] using hΔ
  · exact (le_div_iff₀ hg).1 h

/-! ### The Cauchy point -/

/-- The Cauchy point of the trust-region subproblem with gradient `g`, model Hessian `B` and
radius `Δ`, given by the closed form (4.11)–(4.12) of Nocedal–Wright, which for `Δ ≥ 0` is a
minimizer of the model along `-g` within the trust region. For `‖g‖ ≠ 0` and `Δ ≥ 0`, it is the
boundary point `-(Δ / ‖g‖) • g` when the model has nonpositive curvature `⟪g, B g⟫` along `g`,
and otherwise the critical point `-(‖g‖ ^ 2 / ⟪g, B g⟫) • g` of the model along `-g`, cut off at
the boundary. It is `0` when `‖g‖ = 0`. -/
noncomputable def cauchyPoint (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : E :=
  if ⟪g, B g⟫_ℝ ≤ 0 then -(Δ / ‖g‖) • g
  else -(min (‖g‖ ^ 3 / (Δ * ⟪g, B g⟫_ℝ)) 1 * (Δ / ‖g‖)) • g

/-- Unfold the Cauchy point. -/
theorem cauchyPoint_def (g : E) (B : E →L[ℝ] E) (Δ : ℝ) :
    cauchyPoint g B Δ = if ⟪g, B g⟫_ℝ ≤ 0 then -(Δ / ‖g‖) • g
      else -(min (‖g‖ ^ 3 / (Δ * ⟪g, B g⟫_ℝ)) 1 * (Δ / ‖g‖)) • g := by
  rw [cauchyPoint]

/-- With nonpositive curvature along `g`, the Cauchy point is `-(Δ / ‖g‖) • g`, which lies on
the boundary of the trust region when `‖g‖ ≠ 0` and `Δ ≥ 0`. -/
theorem cauchyPoint_of_inner_nonpos {g : E} {B : E →L[ℝ] E} (Δ : ℝ) (h : ⟪g, B g⟫_ℝ ≤ 0) :
    cauchyPoint g B Δ = -(Δ / ‖g‖) • g := by
  simp only [cauchyPoint, h, ↓reduceIte]

/-- With positive curvature along `g`, the Cauchy point is given by this closed form, which for
`Δ ≥ 0` is the minimizer of the model along `-g`, cut off at the boundary of the trust region. -/
theorem cauchyPoint_of_inner_pos {g : E} {B : E →L[ℝ] E} (Δ : ℝ) (h : 0 < ⟪g, B g⟫_ℝ) :
    cauchyPoint g B Δ = -(min (‖g‖ ^ 3 / (Δ * ⟪g, B g⟫_ℝ)) 1 * (Δ / ‖g‖)) • g := by
  simp only [cauchyPoint, h.not_ge, ↓reduceIte]

/-- With positive curvature along `g` and a nonnegative radius, the Cauchy point is the step
along `-g` with coefficient the smaller of the boundary step length `Δ / ‖g‖` and the critical
step length `‖g‖ ^ 2 / ⟪g, B g⟫` of the model along `-g`. -/
theorem cauchyPoint_of_nonneg_of_inner_pos {g : E} {B : E →L[ℝ] E} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : 0 < ⟪g, B g⟫_ℝ) :
    cauchyPoint g B Δ = -min (Δ / ‖g‖) (‖g‖ ^ 2 / ⟪g, B g⟫_ℝ) • g := by
  rw [cauchyPoint_of_inner_pos Δ h]
  rcases hΔ.eq_or_lt with rfl | hΔ
  · rw [zero_div, mul_zero, min_eq_left (div_nonneg (sq_nonneg _) h.le)]
  have hg : 0 < ‖g‖ := by
    by_contra hg
    have := (le_abs_self _).trans (abs_inner_apply_self_le g B)
    rw [le_antisymm (not_lt.1 hg) (norm_nonneg g)] at this
    linarith
  rw [min_mul_of_nonneg _ _ (by positivity), one_mul, min_comm]
  congr 3
  field_simp

/-- The Cauchy point of a zero gradient is the zero step. -/
@[simp] theorem cauchyPoint_zero_left (B : E →L[ℝ] E) (Δ : ℝ) : cauchyPoint 0 B Δ = 0 := by
  simp [cauchyPoint]

/-- The Cauchy point for the zero model Hessian is the boundary point `-(Δ / ‖g‖) • g`. -/
@[simp] theorem cauchyPoint_zero_hessian (g : E) (Δ : ℝ) :
    cauchyPoint g 0 Δ = -(Δ / ‖g‖) • g :=
  cauchyPoint_of_inner_nonpos Δ (by simp)

/-- The Cauchy point for the zero radius is the zero step. -/
@[simp] theorem cauchyPoint_zero_radius (g : E) (B : E →L[ℝ] E) : cauchyPoint g B 0 = 0 := by
  simp [cauchyPoint]

/-- For a nonnegative radius `Δ`, the Cauchy point lies in the trust region. -/
theorem norm_cauchyPoint_le (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖cauchyPoint g B Δ‖ ≤ Δ := by
  rcases le_or_gt ⟪g, B g⟫_ℝ 0 with hq | hq
  · rw [cauchyPoint_of_inner_nonpos Δ hq]
    exact norm_neg_smul_self_le hΔ (by positivity) le_rfl
  · rw [cauchyPoint_of_nonneg_of_inner_pos hΔ hq]
    exact norm_neg_smul_self_le hΔ (le_min (by positivity) (div_nonneg (sq_nonneg _) hq.le))
      (min_le_left _ _)

/-- For a nonnegative radius `Δ`, the Cauchy point lies in the trust region and on the ray
along `-g`. -/
theorem cauchyPoint_mem_closedBall_inter_image (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    cauchyPoint g B Δ ∈ closedBall 0 Δ ∩ (fun t : ℝ ↦ -t • g) '' Ici 0 := by
  refine ⟨mem_closedBall_zero_iff.2 (norm_cauchyPoint_le g B hΔ), ?_⟩
  rcases le_or_gt ⟪g, B g⟫_ℝ 0 with hq | hq
  · exact ⟨Δ / ‖g‖, mem_Ici.2 (by positivity), (cauchyPoint_of_inner_nonpos Δ hq).symm⟩
  · exact ⟨_, mem_Ici.2 (le_min (by positivity) (div_nonneg (sq_nonneg _) hq.le)),
      (cauchyPoint_of_nonneg_of_inner_pos hΔ hq).symm⟩

/-- **The Cauchy point minimizes the model along the steepest-descent ray.** For a nonnegative
radius `Δ`, the Cauchy point minimizes the trust-region model over the steps `-t • g`, `t ≥ 0`,
in the trust region. -/
theorem isMinOn_trModel_cauchyPoint (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsMinOn (trModel g B) (closedBall 0 Δ ∩ (fun t : ℝ ↦ -t • g) '' Ici 0)
      (cauchyPoint g B Δ) := by
  refine isMinOn_iff.2 ?_
  rintro _ ⟨hp, t, ht, rfl⟩
  rw [mem_Ici] at ht
  rw [mem_closedBall_zero_iff, norm_smul, norm_neg, Real.norm_of_nonneg ht] at hp
  rw [trModel_neg_smul_self]
  rcases (norm_nonneg g).eq_or_lt with hg | hg
  · -- A gradient of norm zero has zero curvature, so the model vanishes along the ray.
    have hq : ⟪g, B g⟫_ℝ = 0 := abs_nonpos_iff.1 <|
      (abs_inner_apply_self_le g B).trans_eq (by simp [← hg])
    rw [cauchyPoint_of_inner_nonpos Δ hq.le, trModel_neg_smul_self, ← hg, hq]
    simp
  have ht' : t ≤ Δ / ‖g‖ := (le_div_iff₀ hg).2 hp
  rcases le_or_gt ⟪g, B g⟫_ℝ 0 with hq | hq
  · -- Nonpositive curvature: the model decreases along the ray up to the boundary.
    rw [cauchyPoint_of_inner_nonpos Δ hq, trModel_neg_smul_self]
    have hτ : 0 ≤ Δ / ‖g‖ := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 ht') (sq_nonneg ‖g‖),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.2 ht') (add_nonneg hτ ht)) hq]
  · -- Positive curvature: the model along the ray is `q / 2 * ((t - c) ^ 2 - c ^ 2)`, where
    -- `c = ‖g‖ ^ 2 / q` is its critical step length.
    rw [cauchyPoint_of_nonneg_of_inner_pos hΔ hq, trModel_neg_smul_self]
    set c := ‖g‖ ^ 2 / ⟪g, B g⟫_ℝ
    have hc : ‖g‖ ^ 2 = c * ⟪g, B g⟫_ℝ := (div_mul_cancel₀ _ hq.ne').symm
    have hsq : (min (Δ / ‖g‖) c - c) ^ 2 ≤ (t - c) ^ 2 := by
      rcases le_total (Δ / ‖g‖) c with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h, sub_self]
        simpa using sq_nonneg (t - c)
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_left hsq hq.le]

end InnerProductSpace

/-! ### The Cauchy decrease bound -/

section NormedSpace

variable [NormedSpace ℝ E]

/-- The lower bound `‖g‖ / 2 * min Δ (‖g‖ / ‖B‖)` on the decrease of the trust-region model
achieved by the Cauchy point, read as `‖g‖ / 2 * Δ` when `‖B‖ = 0`. This is the right-hand side
of Nocedal–Wright (4.20) with the constant `c₁ = 1/2` of their Lemma 4.3; the case split
avoids the junk value `‖g‖ / 0 = 0`, which would make the bound vanish at `B = 0`. -/
noncomputable def cauchyBound (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : ℝ :=
  ‖g‖ / 2 * (if ‖B‖ = 0 then Δ else min Δ (‖g‖ / ‖B‖))

/-- Unfold the Cauchy decrease bound. -/
theorem cauchyBound_def (g : E) (B : E →L[ℝ] E) (Δ : ℝ) :
    cauchyBound g B Δ = ‖g‖ / 2 * (if ‖B‖ = 0 then Δ else min Δ (‖g‖ / ‖B‖)) := by
  rw [cauchyBound]

/-- The bound `cauchyBound` for a model Hessian of norm zero. -/
theorem cauchyBound_of_norm_eq_zero (g : E) {B : E →L[ℝ] E} (Δ : ℝ) (hB : ‖B‖ = 0) :
    cauchyBound g B Δ = ‖g‖ / 2 * Δ := by
  simp only [cauchyBound, hB, ↓reduceIte]

/-- The bound `cauchyBound` for a model Hessian of nonzero norm. -/
theorem cauchyBound_of_norm_ne_zero (g : E) {B : E →L[ℝ] E} (Δ : ℝ) (hB : ‖B‖ ≠ 0) :
    cauchyBound g B Δ = ‖g‖ / 2 * min Δ (‖g‖ / ‖B‖) := by
  simp only [cauchyBound, hB, ↓reduceIte]

/-- The bound `cauchyBound` vanishes for a zero gradient. -/
@[simp] theorem cauchyBound_zero_left (B : E →L[ℝ] E) (Δ : ℝ) : cauchyBound 0 B Δ = 0 := by
  simp [cauchyBound]

/-- The bound `cauchyBound` for the zero model Hessian is `‖g‖ / 2 * Δ`. -/
@[simp] theorem cauchyBound_zero_hessian (g : E) (Δ : ℝ) : cauchyBound g 0 Δ = ‖g‖ / 2 * Δ :=
  cauchyBound_of_norm_eq_zero g Δ norm_zero

/-- The bound `cauchyBound` vanishes for the zero radius. -/
@[simp] theorem cauchyBound_zero_radius (g : E) (B : E →L[ℝ] E) : cauchyBound g B 0 = 0 := by
  rcases eq_or_ne ‖B‖ 0 with hB | hB
  · rw [cauchyBound_of_norm_eq_zero g 0 hB, mul_zero]
  · rw [cauchyBound_of_norm_ne_zero g 0 hB, min_eq_left (by positivity), mul_zero]

/-- The bound `cauchyBound` is at most `‖g‖ / 2 * Δ`, the value it takes when `‖B‖ = 0`. -/
theorem cauchyBound_le (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : cauchyBound g B Δ ≤ ‖g‖ / 2 * Δ := by
  rcases eq_or_ne ‖B‖ 0 with hB | hB
  · rw [cauchyBound_of_norm_eq_zero g Δ hB]
  · rw [cauchyBound_of_norm_ne_zero g Δ hB]
    gcongr
    exact min_le_left _ _

/-- A bound `‖B‖ ≤ β` on the model Hessian bounds `cauchyBound` below by the same expression
with `‖B‖` replaced by `β`, namely `‖g‖ / 2 * min Δ (‖g‖ / β)`, read as `‖g‖ / 2 * Δ` when
`β = 0`. -/
theorem le_cauchyBound_of_norm_le (g : E) {B : E →L[ℝ] E} (Δ : ℝ) {β : ℝ} (hB : ‖B‖ ≤ β) :
    ‖g‖ / 2 * (if β = 0 then Δ else min Δ (‖g‖ / β)) ≤ cauchyBound g B Δ := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [cauchyBound_of_norm_eq_zero g Δ (le_antisymm hB (norm_nonneg B))]
    simp
  simp only [hβ, ↓reduceIte]
  rcases eq_or_ne ‖B‖ 0 with hB0 | hB0
  · rw [cauchyBound_of_norm_eq_zero g Δ hB0]
    gcongr
    exact min_le_left _ _
  · rw [cauchyBound_of_norm_ne_zero g Δ hB0]
    gcongr

/-- For a nonnegative radius, the bound `cauchyBound` is nonnegative. -/
theorem cauchyBound_nonneg (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ cauchyBound g B Δ := by
  rcases eq_or_ne ‖B‖ 0 with hB | hB
  · rw [cauchyBound_of_norm_eq_zero g Δ hB]
    positivity
  · rw [cauchyBound_of_norm_ne_zero g Δ hB]
    exact mul_nonneg (by positivity) (le_min hΔ (by positivity))

/-- For a gradient of positive norm and a positive radius, the bound `cauchyBound` is
positive. -/
theorem cauchyBound_pos {g : E} (B : E →L[ℝ] E) {Δ : ℝ} (hg : 0 < ‖g‖) (hΔ : 0 < Δ) :
    0 < cauchyBound g B Δ := by
  rcases eq_or_ne ‖B‖ 0 with hB | hB
  · rw [cauchyBound_of_norm_eq_zero g Δ hB]
    positivity
  · rw [cauchyBound_of_norm_ne_zero g Δ hB]
    have : 0 < ‖B‖ := (norm_nonneg B).lt_of_ne' hB
    exact mul_pos (by positivity) (lt_min hΔ (by positivity))

end NormedSpace

/-! ### The Cauchy decrease -/

section InnerProductSpace

variable [InnerProductSpace ℝ E]

/-- For `0 ≤ Δ` with `Δ * ⟪g, B g⟫ ≤ ‖g‖ ^ 3`, the model decreases by at least `‖g‖ / 2 * Δ` at
the boundary point `-(Δ / ‖g‖) • g`. -/
private theorem trModel_neg_div_smul_self_le {g : E} (B : E →L[ℝ] E) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hq : Δ * ⟪g, B g⟫_ℝ ≤ ‖g‖ ^ 3) :
    trModel g B (-(Δ / ‖g‖) • g) ≤ -(‖g‖ / 2 * Δ) := by
  rcases (norm_nonneg g).eq_or_lt with hg | hg
  · simp [← hg]
  rw [trModel_neg_smul_self]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hq hΔ]

/-- **Cauchy decrease.** For a nonnegative radius `Δ`, the Cauchy point decreases the
trust-region model by at least `cauchyBound g B Δ`.
See Nocedal and Wright, *Numerical Optimization*, 2nd ed., Lemma 4.3. -/
theorem trModel_cauchyPoint_le (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    trModel g B (cauchyPoint g B Δ) ≤ -cauchyBound g B Δ := by
  rcases le_or_gt ⟪g, B g⟫_ℝ 0 with hq | hq
  · -- Nonpositive curvature: the Cauchy point is on the boundary.
    rw [cauchyPoint_of_inner_nonpos Δ hq]
    exact (trModel_neg_div_smul_self_le B hΔ
      ((mul_nonpos_of_nonneg_of_nonpos hΔ hq).trans (by positivity))).trans
      (neg_le_neg (cauchyBound_le g B Δ))
  have hqB : ⟪g, B g⟫_ℝ ≤ ‖B‖ * ‖g‖ ^ 2 := (le_abs_self _).trans (abs_inner_apply_self_le g B)
  have hB : 0 < ‖B‖ := pos_of_mul_pos_left (hq.trans_le hqB) (by positivity)
  have hg : 0 < ‖g‖ := by
    by_contra hg
    rw [le_antisymm (not_lt.1 hg) (norm_nonneg g)] at hqB
    linarith
  rw [cauchyPoint_of_nonneg_of_inner_pos hΔ hq]
  rcases le_total (Δ / ‖g‖) (‖g‖ ^ 2 / ⟪g, B g⟫_ℝ) with hb | hi
  · -- The minimizer of the model along `-g` lies outside the ball, or on its boundary.
    rw [min_eq_left hb]
    have hΔq : Δ * ⟪g, B g⟫_ℝ ≤ ‖g‖ ^ 3 := by
      rw [div_le_div_iff₀ hg hq] at hb
      linarith
    exact (trModel_neg_div_smul_self_le B hΔ hΔq).trans (neg_le_neg (cauchyBound_le g B Δ))
  -- The minimizer `-(‖g‖ ^ 2 / q) • g` of the model along `-g` lies inside the ball, and there
  -- the model takes the value `-‖g‖ ^ 4 / (2 q)`; Cauchy–Schwarz gives `q ≤ ‖B‖ ‖g‖ ^ 2`.
  rw [min_eq_right hi, trModel_neg_smul_self, cauchyBound_of_norm_ne_zero g Δ hB.ne']
  have hmin : ‖g‖ / 2 * min Δ (‖g‖ / ‖B‖) ≤ ‖g‖ / 2 * (‖g‖ / ‖B‖) := by
    gcongr
    exact min_le_right _ _
  have hval : ‖g‖ / 2 * (‖g‖ / ‖B‖) ≤ -(-(‖g‖ ^ 2 / ⟪g, B g⟫_ℝ * ‖g‖ ^ 2) +
      (‖g‖ ^ 2 / ⟪g, B g⟫_ℝ) ^ 2 * ⟪g, B g⟫_ℝ / 2) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hqB (by positivity : (0 : ℝ) ≤ ‖g‖ ^ 2)]
  linarith

/-- An exact minimizer of the trust-region model on the closed ball of radius `Δ ≥ 0`, that is,
a point at which `trModel g B` satisfies `IsMinOn` on `closedBall 0 Δ`, decreases the model by
at least `cauchyBound g B Δ`, since the Cauchy point lies in that ball. This is the
exact-minimizer clause of Nocedal and Wright, *Numerical Optimization*, 2nd ed., §4.2,
Theorem 4.4. -/
theorem trModel_le_of_isMinOn {g : E} {B : E →L[ℝ] E} {Δ : ℝ} {p : E} (hΔ : 0 ≤ Δ)
    (hp : IsMinOn (trModel g B) (closedBall 0 Δ) p) :
    trModel g B p ≤ -cauchyBound g B Δ :=
  (hp (mem_closedBall_zero_iff.2 (norm_cauchyPoint_le g B hΔ))).trans
    (trModel_cauchyPoint_le g B hΔ)

end InnerProductSpace

end TauCeti
