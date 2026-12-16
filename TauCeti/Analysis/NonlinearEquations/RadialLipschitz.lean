/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Analysis.Calculus.Newton
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Module.TransferInstance
import TauCeti.Analysis.NonlinearEquations.Kantorovich

/-!
# Local quadratic convergence of Newton's method under a radial Lipschitz condition

Let `E` be a real normed space whose endomorphism algebra has summable geometric series,
as holds for Banach spaces. Let `F` be a real topological vector space and `f : E → F` have
derivative `f' x` on the open ball `B(x⋆, κ)` about a zero `x⋆` of `f`. Suppose the derivative
`A = f' x⋆` is a continuous linear equivalence satisfying the radial Lipschitz condition

`‖A⁻¹ (f' x - f' (x⋆ + τ (x - x⋆)))‖ ≤ K (1 - τ) ‖x - x⋆‖` for `x ∈ B(x⋆, κ)`, `τ ∈ [0, 1]`.

This is Ferreira's majorant condition for the quadratic majorant `t ↦ K t² / 2 - t`. The condition
is stated for `A⁻¹ ∘ f'`, so it does not change when `f` is replaced by `T ∘ f` for an invertible
`T`. Then, with `r = min κ (2 / (3 K))`, the Newton iterates from any `x₀ ∈ B(x⋆, r)` stay in
`B(x⋆, r)`, converge to `x⋆`, and satisfy

`‖x_(k+1) - x⋆‖ ≤ K ‖x_k - x⋆‖² / (2 (1 - K ‖x_k - x⋆‖))`;

and every zero of `f` in `B(x⋆, min κ (2 / K))` equals `x⋆`. For `K > 0` and
`f x = x - (K / 2) x |x|` on `ℝ` with `x⋆ = 0`, the error bound is an equality and the
iterates from `2 / (3 K)` alternate in sign, so the radius `2 / (3 K)` cannot be enlarged.

The case `τ = 0` gives `‖M - 1‖ ≤ K ‖x - x⋆‖` for `M = A⁻¹ ∘ f' x`. At points where
`K ‖x - x⋆‖ < 1`, the Neumann series gives invertibility of `M` and
`‖M⁻¹‖ ≤ 1 / (1 - K ‖x - x⋆‖)`. The Newton error is
`M⁻¹ A⁻¹ (f' x (x - x⋆) - f x)`. On the segment from `x⋆` to `x` the condition reads
`‖A⁻¹ (f' y - f' x)‖ ≤ K ‖y - x‖`. Applying
`StarConvex.newtonMap_bounds_of_affineCovariant` to this segment bounds the error directly
using `(1 - K ‖x - x⋆‖) ‖v‖ ≤ ‖M v‖`. No integral is used, so `f'` need not be continuous.
Uniqueness is the zero-residual case of `TauCeti.mem_closedBall_kantorovichRadius_of_eq_zero`.

## Main results

* `TauCeti.norm_newtonMap_sub_le_of_radialLipschitz`: the one-step estimate
  `‖newtonMap f x - x⋆‖ ≤ K ‖x - x⋆‖² / (2 (1 - K ‖x - x⋆‖))`.
* `TauCeti.norm_newtonSeq_sub_le_pow_of_radialLipschitz`: the errors decrease at least
  geometrically, with ratio `K ‖x₀ - x⋆‖ / (2 (1 - K ‖x₀ - x⋆‖)) < 1`.
* `TauCeti.newtonSeq_local_quadratic`: local quadratic convergence with the radius
  `min κ (2 / (3 K))`.
* `TauCeti.norm_newtonSeq_succ_sub_le_of_lipschitzOnWith`: the usual form, for `‖A⁻¹‖ ≤ β` and
  an `L₀`-Lipschitz derivative, `‖x_(k+1) - x⋆‖ ≤ β L₀ ‖x_k - x⋆‖²` from
  `‖x₀ - x⋆‖ < min κ (1 / (2 β L₀))`.
* `TauCeti.eq_of_mem_ball_of_eq_zero`: every zero of `f` in `B(x⋆, min κ (2 / K))` equals `x⋆`.

## References

* O. P. Ferreira, *Local convergence of Newton's method under majorant condition*,
  arXiv:1002.4534, version 1 (2010): Theorem 13 with `p = 1` (p. 8), inequality (14) in the
  proof of Proposition 12 (p. 7), and Theorem 2 (pp. 2–3) for the uniqueness radius.
-/

public section

open ContinuousLinearMap Filter Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- The segment from the centre `x⋆` to a point `x` of `B(x⋆, κ)` lies in the ball. -/
private lemma segment_subset_ball_of_mem {κ : ℝ} {x xStar : E} (hx : x ∈ ball xStar κ) :
    segment ℝ xStar x ⊆ ball xStar κ :=
  (convex_ball xStar κ).segment_subset (mem_ball_self (dist_nonneg.trans_lt hx)) hx

/-- **One Newton step under the radial Lipschitz condition.** Suppose the endomorphism algebra
of `E` has summable geometric series. Let `f` have derivative `f' x` at `x` and derivative
`f' y` within the segment from a zero `x⋆` to `x` at every point `y` of that segment.
Let `f' x⋆ = A` for a continuous linear equivalence `A` and suppose
`‖A⁻¹ (f' x - f' (x⋆ + τ (x - x⋆)))‖ ≤ K (1 - τ) ‖x - x⋆‖` for `τ ∈ [0, 1]`. If
`K ‖x - x⋆‖ < 1`, then
`‖newtonMap f x - x⋆‖ ≤ K ‖x - x⋆‖² / (2 (1 - K ‖x - x⋆‖))`. -/
theorem norm_newtonMap_sub_le_of_radialLipschitz
    [HasSummableGeomSeries (E →L[ℝ] E)] {f : E → F}
    {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {K : ℝ} {x xStar : E}
    (hfx : HasFDerivAt f (f' x) x)
    (hf : ∀ y ∈ segment ℝ xStar x, HasFDerivWithinAt f (f' y) (segment ℝ xStar x) y)
    (hA : f' xStar = A)
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1, ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
      K * (1 - τ) * ‖x - xStar‖)
    (hzero : f xStar = 0) (hKx : K * ‖x - xStar‖ < 1) :
    ‖newtonMap f x - xStar‖ ≤ K * ‖x - xStar‖ ^ 2 / (2 * (1 - K * ‖x - xStar‖)) := by
  have hM : ‖(A.symm : F →L[ℝ] E) ∘L f' x - .id ℝ E‖ ≤ K * ‖x - xStar‖ := by
    simpa [hA, comp_sub] using hK 0 ⟨le_rfl, zero_le_one⟩
  have hx := right_mem_segment ℝ xStar x
  have : ContinuousSMul ℝ F := A.symm.continuousSMul
  have hb (w) (hw : w ∈ segment ℝ xStar x) :
      ‖A.symm ((f' w - f' x) (w - x))‖ ≤ K * ‖w - x‖ ^ 2 := by
    have h : ‖(A.symm : F →L[ℝ] E) ∘L (f' w - f' x)‖ ≤ K * ‖w - x‖ := by
      rw [segment_eq_image_lineMap] at hw
      obtain ⟨τ, hτ, rfl⟩ := hw
      rw [comp_sub, norm_sub_rev, ← comp_sub, ← dist_eq_norm, dist_lineMap_right,
        Real.norm_of_nonneg (sub_nonneg.2 hτ.2), dist_eq_norm', ← mul_assoc,
        AffineMap.lineMap_apply_module', add_comm _ xStar]
      exact hK τ hτ
    simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, pow_two, mul_assoc] using
      ContinuousLinearMap.le_of_opNorm_le _ h (w - x)
  have he := ((convex_segment xStar x).starConvex hx).newtonMap_bounds_of_affineCovariant
    hfx hf hM hKx hb
  have hs := left_mem_segment ℝ xStar x
  have h := he.2.2 xStar (subset_closure hs) (hf _ hs).continuousWithinAt hzero
  rw [norm_sub_rev xStar, norm_sub_rev xStar] at h
  rw [le_div_iff₀ (mul_pos two_pos (sub_pos.mpr hKx))]
  linarith only [h]

/-- The one-step estimate of `TauCeti.norm_newtonMap_sub_le_of_radialLipschitz` at the iterate
`x_k ∈ B(x⋆, κ)`, assuming the radial condition there, `f x⋆ = 0` and `K ‖x_k - x⋆‖ < 1`. -/
private lemma norm_newtonSeq_succ_sub_le_of_mem_ball
    [HasSummableGeomSeries (E →L[ℝ] E)] {f : E → F}
    {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ K : ℝ} {xStar x₀ : E}
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hA : f' xStar = A)
    (hK : ∀ x ∈ ball xStar κ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
        K * (1 - τ) * ‖x - xStar‖)
    (hzero : f xStar = 0) {k : ℕ} (hk : newtonSeq f x₀ k ∈ ball xStar κ)
    (hKk : K * ‖newtonSeq f x₀ k - xStar‖ < 1) :
    ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤
      K * ‖newtonSeq f x₀ k - xStar‖ ^ 2 / (2 * (1 - K * ‖newtonSeq f x₀ k - xStar‖)) := by
  rw [newtonSeq_succ]
  exact norm_newtonMap_sub_le_of_radialLipschitz (hf _ hk)
    (fun y hy ↦ (hf y (segment_subset_ball_of_mem hk hy)).hasFDerivWithinAt)
    hA (hK _ hk) hzero hKk

/-- The ratio `q = K ρ / (2 (1 - K ρ))` of successive Newton errors from `ρ < 2 / (3 K)`. -/
private lemma radialLipschitz_rate {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 2 / (3 * K)) :
    0 < K ∧ K * ρ < 1 ∧ 0 ≤ K * ρ / (2 * (1 - K * ρ)) ∧ K * ρ / (2 * (1 - K * ρ)) < 1 := by
  have hK : 0 < K := by
    have h3 : 0 < 3 * K := (div_pos_iff_of_pos_left two_pos).1 (hρ0.trans_lt hρ)
    linarith
  have hKρ : K * ρ < 2 / 3 := by
    rw [lt_div_iff₀ (by positivity)] at hρ
    linarith
  have hden : 0 < 2 * (1 - K * ρ) := by linarith
  refine ⟨hK, by linarith, by positivity, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- The geometric bound `q ^ k ρ` with `q = K ρ / (2 (1 - K ρ))` never exceeds `ρ`. -/
private lemma radialLipschitz_rate_pow_mul_le {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 2 / (3 * K))
    (k : ℕ) : (K * ρ / (2 * (1 - K * ρ))) ^ k * ρ ≤ ρ := by
  obtain ⟨-, -, hq0, hq1⟩ := radialLipschitz_rate hρ0 hρ
  exact mul_le_of_le_one_left hρ0 (pow_le_one₀ hq0 hq1.le)

/-- **The Newton errors decrease geometrically.** Suppose the endomorphism algebra of `E`
has summable geometric series, `f x⋆ = 0` and `f` has derivative `f'` on `B(x⋆, κ)` satisfying
the radial Lipschitz condition with `f' x⋆ = A`. Then the Newton iterates
from `x₀ ∈ B(x⋆, min κ (2 / (3 K)))` satisfy
`‖x_k - x⋆‖ ≤ q ^ k ‖x₀ - x⋆‖` with `q = K ‖x₀ - x⋆‖ / (2 (1 - K ‖x₀ - x⋆‖)) < 1`. -/
theorem norm_newtonSeq_sub_le_pow_of_radialLipschitz
    [HasSummableGeomSeries (E →L[ℝ] E)] {f : E → F}
    {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ K : ℝ} {xStar x₀ : E}
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hA : f' xStar = A)
    (hK : ∀ x ∈ ball xStar κ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
        K * (1 - τ) * ‖x - xStar‖)
    (hzero : f xStar = 0) (hx₀ : x₀ ∈ ball xStar (min κ (2 / (3 * K)))) (k : ℕ) :
    ‖newtonSeq f x₀ k - xStar‖ ≤
      (K * ‖x₀ - xStar‖ / (2 * (1 - K * ‖x₀ - xStar‖))) ^ k * ‖x₀ - xStar‖ := by
  set ρ := ‖x₀ - xStar‖
  set q := K * ρ / (2 * (1 - K * ρ))
  rw [mem_ball_iff_norm, lt_min_iff] at hx₀
  obtain ⟨hK0, hKρ, hq0, -⟩ := radialLipschitz_rate (norm_nonneg _) hx₀.2
  induction k with
  | zero => simp [ρ]
  | succ k ih =>
    set d := ‖newtonSeq f x₀ k - xStar‖
    have hdρ : d ≤ ρ := ih.trans (radialLipschitz_rate_pow_mul_le (norm_nonneg _) hx₀.2 k)
    have hmem : newtonSeq f x₀ k ∈ ball xStar κ :=
      mem_ball_iff_norm.2 (hdρ.trans_lt hx₀.1)
    have hKd : K * d ≤ K * ρ := mul_le_mul_of_nonneg_left hdρ hK0.le
    have hstep := norm_newtonSeq_succ_sub_le_of_mem_ball hf hA hK hzero hmem (hKd.trans_lt hKρ)
    -- `K d² / (2 (1 - K d)) ≤ q d`, since the ratio increases with `d ≤ ρ`.
    have hratio : K * d ^ 2 / (2 * (1 - K * d)) ≤ q * d := by
      have hd0 : 0 ≤ d := norm_nonneg _
      have hq : q * d * (2 * (1 - K * d)) = K * ρ * d * (1 - K * d) / (1 - K * ρ) := by
        simp only [q]
        field_simp
      rw [div_le_iff₀ (by linarith), hq, le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg hK0.le hd0) (sub_nonneg.2 hdρ)]
    calc ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤ q * d := hstep.trans hratio
      _ ≤ q * (q ^ k * ρ) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (k + 1) * ρ := by ring

/-- **Local quadratic convergence of Newton's method** (Ferreira, Theorem 13 with `p = 1`, and
inequality (14)). Suppose the endomorphism algebra of `E` has summable geometric series.
Let `f` have derivative `f' x` at every `x ∈ B(x⋆, κ)`,
`f x⋆ = 0`, `f' x⋆ = A` for a continuous linear equivalence `A`, and
`‖A⁻¹ (f' x - f' (x⋆ + τ (x - x⋆)))‖ ≤ K (1 - τ) ‖x - x⋆‖` for `x ∈ B(x⋆, κ)` and `τ ∈ [0, 1]`.
Then from every `x₀ ∈ B(x⋆, r)`, `r = min κ (2 / (3 K))`, the Newton iterates stay in
`B(x⋆, r)`, satisfy `‖x_(k+1) - x⋆‖ ≤ K ‖x_k - x⋆‖² / (2 (1 - K ‖x_k - x⋆‖))`, and converge to
`x⋆`. Neither `F` complete nor `f'` continuous is needed. -/
theorem newtonSeq_local_quadratic
    [HasSummableGeomSeries (E →L[ℝ] E)] {f : E → F} {f' : E → E →L[ℝ] F}
    {A : E ≃L[ℝ] F} {κ K : ℝ} {xStar x₀ : E}
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hA : f' xStar = A)
    (hK : ∀ x ∈ ball xStar κ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
        K * (1 - τ) * ‖x - xStar‖)
    (hzero : f xStar = 0) (hx₀ : x₀ ∈ ball xStar (min κ (2 / (3 * K)))) :
    (∀ k, newtonSeq f x₀ k ∈ ball xStar (min κ (2 / (3 * K)))) ∧
    (∀ k, ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤
      K * ‖newtonSeq f x₀ k - xStar‖ ^ 2 / (2 * (1 - K * ‖newtonSeq f x₀ k - xStar‖))) ∧
    Tendsto (newtonSeq f x₀) atTop (𝓝 xStar) := by
  have H := norm_newtonSeq_sub_le_pow_of_radialLipschitz hf hA hK hzero hx₀
  set ρ := ‖x₀ - xStar‖
  set q := K * ρ / (2 * (1 - K * ρ))
  have hρ := hx₀
  rw [mem_ball_iff_norm, lt_min_iff] at hρ
  obtain ⟨hK0, hKρ, hq0, hq1⟩ := radialLipschitz_rate (norm_nonneg _) hρ.2
  have hle (k : ℕ) := (H k).trans (radialLipschitz_rate_pow_mul_le (norm_nonneg _) hρ.2 k)
  have hmem (k : ℕ) : newtonSeq f x₀ k ∈ ball xStar (min κ (2 / (3 * K))) :=
    mem_ball_iff_norm.2 ((hle k).trans_lt (mem_ball_iff_norm.1 hx₀))
  refine ⟨hmem, fun k ↦ ?_, ?_⟩
  · have hk := hmem k
    rw [mem_ball_iff_norm, lt_min_iff] at hk
    exact norm_newtonSeq_succ_sub_le_of_mem_ball hf hA hK hzero (mem_ball_iff_norm.2 hk.1)
      ((mul_le_mul_of_nonneg_left (hle k) hK0.le).trans_lt hKρ)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ q ^ k * ρ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ρ
    exact squeeze_zero (fun _ ↦ norm_nonneg _) H hlim

section Lipschitz

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- An `L₀`-Lipschitz derivative on `B(x⋆, κ)` together with `‖A⁻¹‖ ≤ β` gives the radial Lipschitz
condition of `TauCeti.newtonSeq_local_quadratic` with `K = β L₀`: the point
`x⋆ + τ (x - x⋆)` lies in the ball at distance `(1 - τ) ‖x - x⋆‖` from `x`. -/
private lemma radialLipschitz_of_lipschitzOnWith {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ β : ℝ}
    {L₀ : ℝ≥0} {xStar : E} (hf' : LipschitzOnWith L₀ f' (ball xStar κ))
    (hβ : ‖(A.symm : F →L[ℝ] E)‖ ≤ β) :
    ∀ x ∈ ball xStar κ, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖ ≤
        β * L₀ * (1 - τ) * ‖x - xStar‖ := by
  intro x hx τ hτ
  have hz := segment_subset_ball_of_mem hx (lineMap_mem_segment ℝ xStar x hτ)
  have hL := hf'.dist_le_mul x hx _ hz
  rw [dist_right_lineMap, Real.norm_of_nonneg (sub_nonneg.2 hτ.2), dist_eq_norm' xStar,
    dist_eq_norm, AffineMap.lineMap_apply_module', add_comm _ xStar] at hL
  calc ‖(A.symm : F →L[ℝ] E) ∘L (f' x - f' (xStar + τ • (x - xStar)))‖
      ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖f' x - f' (xStar + τ • (x - xStar))‖ := opNorm_comp_le _ _
    _ ≤ β * (L₀ * ((1 - τ) * ‖x - xStar‖)) := by gcongr; exact (norm_nonneg _).trans hβ
    _ = β * L₀ * (1 - τ) * ‖x - xStar‖ := by ring

/-- **Local quadratic convergence for a Lipschitz derivative.** Suppose the endomorphism algebra
of `E` has summable geometric series. Let `f` have derivative `f' x` at every `x ∈ B(x⋆, κ)`
with `f'` `L₀`-Lipschitz there, `f x⋆ = 0`, and
`f' x⋆ = A` for a continuous linear equivalence `A` with `‖A⁻¹‖ ≤ β`. From every
`x₀ ∈ B(x⋆, min κ (1 / (2 β L₀)))`, the Newton iterates satisfy
`‖x_(k+1) - x⋆‖ ≤ β L₀ ‖x_k - x⋆‖²`. -/
theorem norm_newtonSeq_succ_sub_le_of_lipschitzOnWith
    [HasSummableGeomSeries (E →L[ℝ] E)] {f : E → F}
    {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ β : ℝ} {L₀ : ℝ≥0} {xStar x₀ : E}
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x) (hf' : LipschitzOnWith L₀ f' (ball xStar κ))
    (hA : f' xStar = A) (hβ : ‖(A.symm : F →L[ℝ] E)‖ ≤ β) (hzero : f xStar = 0)
    (hx₀ : x₀ ∈ ball xStar (min κ (1 / (2 * (β * L₀))))) (k : ℕ) :
    ‖newtonSeq f x₀ (k + 1) - xStar‖ ≤ β * L₀ * ‖newtonSeq f x₀ k - xStar‖ ^ 2 := by
  set K := β * L₀
  set ρ := ‖x₀ - xStar‖
  rw [mem_ball_iff_norm, lt_min_iff] at hx₀
  have hK0 : 0 < K := by
    have h2 : 0 < 2 * K := (div_pos_iff_of_pos_left one_pos).1 ((norm_nonneg _).trans_lt hx₀.2)
    linarith
  have hKρ : K * ρ < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hx₀
    linarith [hx₀.2]
  have hrad := radialLipschitz_of_lipschitzOnWith (f' := f') (A := A) hf' hβ
  have hρ3 : ρ < 2 / (3 * K) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hx₀' : x₀ ∈ ball xStar (min κ (2 / (3 * K))) :=
    mem_ball_iff_norm.2 (lt_min hx₀.1 hρ3)
  obtain ⟨-, hquad, -⟩ := newtonSeq_local_quadratic hf hA hrad hzero hx₀'
  set d := ‖newtonSeq f x₀ k - xStar‖
  have hdρ : d ≤ ρ := (norm_newtonSeq_sub_le_pow_of_radialLipschitz hf hA hrad hzero hx₀' k).trans
    (radialLipschitz_rate_pow_mul_le (norm_nonneg _) hρ3 k)
  have hKd : K * d ≤ K * ρ := mul_le_mul_of_nonneg_left hdρ hK0.le
  -- From `K d ≤ K ρ < 1 / 2`, the denominator `2 (1 - K d)` is at least `1`.
  refine (hquad k).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ K * d ^ 2 := by positivity
  nlinarith

end Lipschitz

/-- **Uniqueness of the zero** (Ferreira, Theorem 2 for the majorant `t ↦ K t² / 2 - t`). Let `f`
have derivative `f' x` at every `x ∈ B(x⋆, κ)`, `f x⋆ = 0`, and let `A` be a continuous linear
equivalence with `‖A⁻¹ (f' x - A)‖ ≤ K ‖x - x⋆‖` for `x ∈ B(x⋆, κ)`, which forces `f' x⋆ = A` when
`κ > 0`. With `f' x⋆ = A` this is the case `τ = 0` of the radial Lipschitz condition of
`TauCeti.newtonSeq_local_quadratic`. Then every zero of `f` in `B(x⋆, min κ (2 / K))` equals `x⋆`.
Neither space needs to be complete. -/
theorem eq_of_mem_ball_of_eq_zero {f : E → F} {f' : E → E →L[ℝ] F} {A : E ≃L[ℝ] F} {κ K : ℝ}
    {xStar z : E} (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hK : ∀ x ∈ ball xStar κ, ‖(A.symm : F →L[ℝ] E) ∘L (f' x - (A : E →L[ℝ] F))‖ ≤
      K * ‖x - xStar‖)
    (hzero : f xStar = 0) (hz : z ∈ ball xStar (min κ (2 / K))) (hfz : f z = 0) :
    z = xStar := by
  obtain ⟨hz, hzK⟩ := lt_min_iff.mp (mem_ball_iff_norm.mp hz)
  have hs := ball_subset_ball (x := xStar) hz.le
  have hA : f' xStar = A := by
    have h := hK xStar (mem_ball_self ((norm_nonneg _).trans_lt hz))
    simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] at h
    ext v
    exact sub_eq_zero.mp (A.symm.map_eq_zero_iff.mp (congr($h v)))
  have : ContinuousSMul ℝ F := A.symm.continuousSMul
  have h := mem_closedBall_kantorovichRadius_of_eq_zero (L := K) (b := 0) hA (by simp [hzero])
    (by simpa [dist_eq_norm] using hzK)
    (fun w hw ↦ hf w (hs hw)) (hf z (mem_ball_iff_norm.mpr hz)).continuousAt.continuousWithinAt
    (fun w hw ↦ by
      rw [hA, pow_two, ← mul_assoc]
      exact ContinuousLinearMap.le_of_opNorm_le _ (hK w (hs hw)) (w - xStar)) hfz
  simpa using h

end TauCeti
