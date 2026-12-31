/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign

/-!
# Soft thresholding

Soft thresholding at level `λ` is `η_λ(y) = sign y · (|y| - λ)₊`. For `λ ≥ 0` it shrinks `y`
towards `0` by `λ` and sends `[-λ, λ]` to `0`; applied coordinatewise, it is then the proximal map
of `λ ‖·‖₁` with unit step, and the classical estimator of a sparse Gaussian mean (Johnstone,
*Gaussian Estimation: Sequence and Wavelet Models*, §8.2).

## Main definitions

* `TauCeti.softThreshold λ y`: soft thresholding `sign y · max (|y| - λ) 0`.
* `TauCeti.softThresholdVec λ y`: coordinatewise soft thresholding of a Euclidean vector.

## Main results

* `TauCeti.eq_softThreshold_iff`: for `λ ≥ 0`, `b = η_λ(z)` iff `z - b` is a subgradient of
  `λ |·|` at `b`.
* `TauCeti.abs_sub_softThreshold_le`: `|y - η_λ(y)| ≤ |λ|`.
* `TauCeti.continuous_softThreshold`, `TauCeti.monotone_sub_softThreshold`: for `λ ≥ 0`, soft
  thresholding is continuous and `y ↦ y - η_λ(y)` is monotone.

The bound `|y - η_λ(y)| ≤ |λ|` follows `CKSD.abs_softThreshold_sub_le` of the project `lean-CKSD`
(`https://github.com/bjbraams/lean-CKSD`), file
`CKSD/Nonparametric/HighDimensional/SparseMinimax.lean`.
-/

public section

noncomputable section

namespace TauCeti

/-! ### Soft thresholding -/

/-- **Soft thresholding** at level `λ`: `η_λ(y) = sign y · (|y| - λ)₊`. -/
def softThreshold (lam y : ℝ) : ℝ := Real.sign y * max (|y| - lam) 0

/-- The defining formula of soft thresholding. -/
theorem softThreshold_def (lam y : ℝ) : softThreshold lam y = Real.sign y * max (|y| - lam) 0 :=
  (rfl)

/-- Soft thresholding is `y - λ` at and above `λ ≥ 0`. -/
theorem softThreshold_of_le {lam y : ℝ} (hlam : 0 ≤ lam) (h : lam ≤ y) :
    softThreshold lam y = y - lam := by
  rcases h.eq_or_lt with rfl | h'
  · simp [softThreshold_def, abs_of_nonneg hlam]
  rw [softThreshold_def, Real.sign_of_pos (hlam.trans_lt h'), abs_of_pos (hlam.trans_lt h'),
    max_eq_left (by linarith), one_mul]

/-- Soft thresholding is `y + λ` at and below `-λ ≤ 0`. -/
theorem softThreshold_of_le_neg {lam y : ℝ} (hlam : 0 ≤ lam) (h : y ≤ -lam) :
    softThreshold lam y = y + lam := by
  rcases h.eq_or_lt with rfl | h'
  · simp [softThreshold_def, abs_of_nonneg hlam]
  rw [softThreshold_def, Real.sign_of_neg (by linarith), abs_of_neg (by linarith),
    max_eq_left (by linarith)]
  ring

/-- Soft thresholding vanishes on `[-λ, λ]`. -/
theorem softThreshold_of_abs_le {lam y : ℝ} (h : |y| ≤ lam) : softThreshold lam y = 0 := by
  rw [softThreshold_def, max_eq_right (by linarith), mul_zero]

/-- Soft thresholding at level `0` is the identity. -/
@[simp]
theorem softThreshold_zero_left (y : ℝ) : softThreshold 0 y = y := by
  rcases le_total 0 y with h | h
  · rw [softThreshold_of_le le_rfl h, sub_zero]
  · rw [softThreshold_of_le_neg le_rfl (by simpa using h), add_zero]

/-- Soft thresholding vanishes at zero for every level. -/
@[simp]
theorem softThreshold_zero_right (lam : ℝ) : softThreshold lam 0 = 0 := by
  simp [softThreshold_def]

/-- Soft thresholding is odd. -/
@[simp]
theorem softThreshold_neg (lam y : ℝ) : softThreshold lam (-y) = -softThreshold lam y := by
  rw [softThreshold_def, softThreshold_def, Real.sign_neg, abs_neg, neg_mul]

/-- Soft thresholding is positively homogeneous in the level and the argument jointly. -/
theorem softThreshold_mul {c : ℝ} (hc : 0 ≤ c) (lam y : ℝ) :
    softThreshold (c * lam) (c * y) = c * softThreshold lam y := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [softThreshold_def]
  have hs : Real.sign (c * y) = Real.sign y := by
    rcases lt_trichotomy y 0 with h | rfl | h
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc h), Real.sign_of_neg h]
    · simp
    · rw [Real.sign_of_pos (mul_pos hc h), Real.sign_of_pos h]
  rw [softThreshold_def, softThreshold_def, hs, abs_mul, abs_of_pos hc, ← mul_sub,
    show max (c * (|y| - lam)) 0 = c * max (|y| - lam) 0 by
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero]]
  ring

/-- Soft thresholding is measurable. -/
@[fun_prop]
theorem measurable_softThreshold (lam : ℝ) : Measurable (softThreshold lam) := by
  unfold softThreshold
  exact measurable_real_sign.mul (by fun_prop)

/-- At a level `λ ≤ 0`, soft thresholding moves every nonzero point away from `0` by `|λ|`:
`η_λ(y) = y - λ sign y`. -/
theorem softThreshold_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (y : ℝ) :
    softThreshold lam y = y - lam * Real.sign y := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [softThreshold_def, Real.sign_of_neg h, abs_of_neg h, max_eq_left (by linarith)]
    ring
  · simp [softThreshold_def]
  · rw [softThreshold_def, Real.sign_of_pos h, abs_of_pos h, max_eq_left (by linarith)]
    ring

/-- The part `y - η_λ(y)` removed by soft thresholding is at most `|λ|` in absolute value. -/
theorem abs_sub_softThreshold_le (lam y : ℝ) : |y - softThreshold lam y| ≤ |lam| := by
  rcases le_total lam 0 with hlam | hlam
  · rw [softThreshold_of_nonpos hlam, sub_sub_cancel, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sign_le_one y)
  rw [abs_of_nonneg hlam]
  rcases le_total lam y with h | h
  · rw [softThreshold_of_le hlam h, sub_sub_cancel, abs_of_nonneg hlam]
  rcases le_total y (-lam) with h' | h'
  · rw [softThreshold_of_le_neg hlam h', sub_add_cancel_left, abs_neg, abs_of_nonneg hlam]
  · rw [softThreshold_of_abs_le (abs_le.2 ⟨h', h⟩), sub_zero]
    exact abs_le.2 ⟨h', h⟩

/-- The squared part removed by soft thresholding is bounded by the squared level. -/
theorem sub_softThreshold_sq_le (lam y : ℝ) : (y - softThreshold lam y) ^ 2 ≤ lam ^ 2 := by
  rw [← sq_abs, ← sq_abs lam]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_softThreshold_le lam y) 2

/-- For a nonnegative level, the part removed by soft thresholding is clamping to `[-λ, λ]`. -/
theorem sub_softThreshold_eq_max_min {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) :
    y - softThreshold lam y = max (-lam) (min lam y) := by
  rcases le_total lam y with h | h
  · rw [softThreshold_of_le hlam h, min_eq_left h, max_eq_right (by linarith)]
    ring
  rcases le_total y (-lam) with h' | h'
  · rw [softThreshold_of_le_neg hlam h', min_eq_right h, max_eq_left h']
    ring
  · rw [softThreshold_of_abs_le (abs_le.2 ⟨h', h⟩), min_eq_right h, max_eq_right h', sub_zero]

/-- For a nonnegative level, soft thresholding is continuous. -/
@[fun_prop]
theorem continuous_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (softThreshold lam) := by
  have h (y : ℝ) : softThreshold lam y = y - max (-lam) (min lam y) := by
    rw [← sub_softThreshold_eq_max_min hlam]
    ring
  simp_rw [funext h]
  fun_prop

/-- For `λ ≥ 0`, the part `y - η_λ(y)` removed by soft thresholding is monotone in `y`. -/
theorem monotone_sub_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) :
    Monotone fun y ↦ y - softThreshold lam y := by
  intro y y' hy
  simp only [sub_softThreshold_eq_max_min hlam]
  exact max_le_max le_rfl (min_le_min le_rfl hy)

/-- For `λ ≥ 0`, `b = η_λ(z)` iff `z - b` is a subgradient of `λ |·|` at `b`: `z - b = λ sign b`
when `b ≠ 0`, and `|z - b| ≤ λ` when `b = 0`. This is the subgradient (first-order optimality)
condition of the strictly convex problem `b ↦ b² / 2 - z b + λ |b|`. -/
theorem eq_softThreshold_iff {lam z b : ℝ} (hlam : 0 ≤ lam) :
    b = softThreshold lam z ↔
      (b ≠ 0 → z - b = lam * Real.sign b) ∧ (b = 0 → |z - b| ≤ lam) := by
  constructor
  · rintro rfl
    rcases lt_or_ge lam z with h | h
    · rw [softThreshold_of_le hlam h.le, Real.sign_of_pos (sub_pos.2 h)]
      exact ⟨fun _ ↦ by ring, fun h0 ↦ absurd h0 (sub_pos.2 h).ne'⟩
    rcases lt_or_ge z (-lam) with h' | h'
    · rw [softThreshold_of_le_neg hlam h'.le, Real.sign_of_neg (by linarith)]
      exact ⟨fun _ ↦ by ring, fun h0 ↦ absurd h0 (by linarith)⟩
    · rw [softThreshold_of_abs_le (abs_le.2 ⟨h', h⟩), sub_zero]
      exact ⟨fun h0 ↦ absurd rfl h0, fun _ ↦ abs_le.2 ⟨h', h⟩⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hz := h1 hb.ne
      rw [Real.sign_of_neg hb] at hz
      rw [softThreshold_of_le_neg hlam (by linarith)]
      linarith
    · rw [softThreshold_of_abs_le (by simpa using h2 rfl)]
    · have hz := h1 hb.ne'
      rw [Real.sign_of_pos hb] at hz
      rw [softThreshold_of_le hlam (by linarith)]
      linarith

/-! ### Vector soft thresholding -/

/-- **Vector soft thresholding**: soft thresholding of each coordinate at level `l`. -/
def softThresholdVec {ι : Type*} (l : ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ softThreshold l (y j))

@[simp]
theorem softThresholdVec_apply {ι : Type*} (l : ℝ) (y : EuclideanSpace ℝ ι) (j : ι) :
    softThresholdVec l y j = softThreshold l (y j) := by
  simp only [softThresholdVec, PiLp.toLp_apply]

/-- Coordinatewise soft thresholding is measurable at every threshold. -/
@[fun_prop]
theorem measurable_softThresholdVec {ι : Type*} (l : ℝ) :
    Measurable (softThresholdVec (ι := ι) l) := by
  exact (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun j ↦ (measurable_softThreshold l).comp (by fun_prop))

/-- Coordinatewise soft thresholding is continuous at nonnegative thresholds. -/
@[fun_prop]
theorem continuous_softThresholdVec {ι : Type*} {l : ℝ} (hl : 0 ≤ l) :
    Continuous (softThresholdVec (ι := ι) l) := by
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_softThreshold hl).comp (PiLp.continuous_apply 2 _ j))

end TauCeti
