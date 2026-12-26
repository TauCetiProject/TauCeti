/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Three-lines bounds in a scale parameter

When the bounds on the two edges are powers of a common positive scale, the exponent in
Hadamard's three-lines estimate is the affine interpolation of the two edge exponents
(`TauCeti.Complex.HadamardThreeLines.norm_le_max_mul_rpow_of_mem_verticalClosedStrip`).

Conversely, the entire function `expSubMulLog θ k σ z = exp ((z - θ) k log σ)`, which is
`σ ^ ((z - θ) k)` for `σ > 0`, rescales a size `σ ≥ 0` so that on the line `re z = t` it becomes
`σ ^ (1 + (t - θ) k)` (`TauCeti.Complex.HadamardThreeLines.norm_expSubMulLog_mul_le`; for a
vector `v` scaled with `σ = ‖v‖`,
`TauCeti.Complex.HadamardThreeLines.norm_expSubMulLog_smul_le`), and it is `1` at `z = θ` and
bounded on the closed unit strip. These are the coefficients of the analytic
families of Stein's interpolation theorem for `Lᵖ`-type norms.
-/

public section

open Complex Complex.HadamardThreeLines Set

namespace TauCeti.Complex.HadamardThreeLines

/-- Interpolate bounds `A * T ^ p` and `B * T ^ q` across a vertical strip. The constant
`max A B` is uniform in the position in the strip. -/
theorem norm_le_max_mul_rpow_of_mem_verticalClosedStrip {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a b A B T p q : ℝ} {z : ℂ}
    (hT : 0 < T) (hz : z ∈ verticalClosedStrip a b)
    (hd : DiffContOnCl ℂ f (verticalStrip a b))
    (hbounded : BddAbove ((norm ∘ f) '' verticalClosedStrip a b))
    (ha : ∀ w : ℂ, w.re = a → ‖f w‖ ≤ A * T ^ p)
    (hb : ∀ w : ℂ, w.re = b → ‖f w‖ ≤ B * T ^ q) :
    ‖f z‖ ≤ max A B * T ^ ((1 - (z.re - a) / (b - a)) * p + (z.re - a) / (b - a) * q) := by
  rcases (hz.1.trans hz.2).eq_or_lt with rfl | hab
  · have he : z.re = a := le_antisymm hz.2 hz.1
    simpa only [sub_self, div_zero, sub_zero, one_mul, zero_mul, add_zero] using
      (ha z he).trans (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity))
  set θ := (z.re - a) / (b - a)
  have hC : 0 ≤ max A B := (nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (ha a (ofReal_re a))) (Real.rpow_pos_of_pos hT _)).trans (le_max_left ..)
  refine (norm_le_interp_of_mem_verticalClosedStrip' hab hz hd hbounded
    (fun w hw ↦ (ha w hw).trans (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity)))
    (fun w hw ↦ (hb w hw).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))))
    |>.trans_eq ?_
  rw [Real.mul_rpow hC (by positivity), Real.mul_rpow hC (by positivity)]
  rw [← Real.rpow_mul hT.le, ← Real.rpow_mul hT.le]
  calc
    _ = ((max A B) ^ (1 - θ) * (max A B) ^ θ) * (T ^ (p * (1 - θ)) * T ^ (q * θ)) := by ring
    _ = _ := by rw [← Real.rpow_add' hC (by ring_nf; norm_num), sub_add_cancel, Real.rpow_one,
      ← Real.rpow_add hT, mul_comm p, mul_comm q]

section ExpSubMulLog

/-- The entire function `z ↦ σ ^ ((z - θ) k)` for `σ > 0` (`expSubMulLog_eq_cpow`), written as
`exp ((z - θ) k log σ)`. Since `Real.log 0 = 0`, it is the constant `1` for `σ = 0`
(`expSubMulLog_zero`). -/
noncomputable def expSubMulLog (θ k σ : ℝ) (z : ℂ) : ℂ :=
  exp ((z - θ) * ((k * Real.log σ : ℝ) : ℂ))

theorem expSubMulLog_def (θ k σ : ℝ) (z : ℂ) :
    expSubMulLog θ k σ z = exp ((z - θ) * ((k * Real.log σ : ℝ) : ℂ)) := (rfl)

@[simp]
theorem expSubMulLog_self (θ k σ : ℝ) : expSubMulLog θ k σ θ = 1 := by
  simp [expSubMulLog]

/-- For `σ > 0`, `expSubMulLog θ k σ z` is the complex power `σ ^ ((z - θ) k)`. -/
theorem expSubMulLog_eq_cpow (θ k : ℝ) {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    expSubMulLog θ k σ z = (σ : ℂ) ^ ((z - θ) * k) := by
  rw [expSubMulLog, cpow_def_of_ne_zero (ofReal_ne_zero.2 hσ.ne'), ← ofReal_log hσ.le]
  push_cast
  ring_nf

/-- For `σ = 0`, `expSubMulLog θ k σ` is the constant `1`. -/
@[simp]
theorem expSubMulLog_zero (θ k : ℝ) (z : ℂ) : expSubMulLog θ k 0 z = 1 := by
  simp [expSubMulLog]

theorem differentiable_expSubMulLog (θ k σ : ℝ) : Differentiable ℂ (expSubMulLog θ k σ) := by
  unfold expSubMulLog
  fun_prop

theorem norm_expSubMulLog (θ k σ : ℝ) (z : ℂ) :
    ‖expSubMulLog θ k σ z‖ = Real.exp ((z.re - θ) * (k * Real.log σ)) := by
  simp [expSubMulLog, norm_exp]

/-- On the closed unit strip, `‖σ ^ ((z - θ) k)‖ ≤ exp |k log σ|` for `0 ≤ θ ≤ 1`. -/
theorem norm_expSubMulLog_le {θ : ℝ} (hθ : θ ∈ Icc 0 1) (k σ : ℝ) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) : ‖expSubMulLog θ k σ z‖ ≤ Real.exp |k * Real.log σ| :=
  norm_exp_sub_mul_le hθ _ hz

/-- For `σ ≥ 0`, `‖σ ^ ((z - θ) k)‖ σ ≤ σ ^ (1 + (re z - θ) k)`, with equality for `σ > 0`. -/
theorem norm_expSubMulLog_mul_le (θ k : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (z : ℂ) :
    ‖expSubMulLog θ k σ z‖ * σ ≤ σ ^ (1 + (z.re - θ) * k) := by
  rcases hσ.eq_or_lt with rfl | hpos
  · simpa using Real.rpow_nonneg le_rfl _
  refine le_of_eq ?_
  rw [norm_expSubMulLog, Real.rpow_add hpos, Real.rpow_one, Real.rpow_def_of_pos hpos]
  ring_nf

/-- The vector form of `norm_expSubMulLog_mul_le`: `‖‖v‖ ^ ((z - θ) k) • v‖ ≤
‖v‖ ^ (1 + (re z - θ) k)`, with equality for `v ≠ 0`. -/
theorem norm_expSubMulLog_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (θ k : ℝ) (v : E) (z : ℂ) :
    ‖expSubMulLog θ k ‖v‖ z • v‖ ≤ ‖v‖ ^ (1 + (z.re - θ) * k) := by
  rw [norm_smul]
  exact norm_expSubMulLog_mul_le θ k (norm_nonneg v) z

end ExpSubMulLog

end TauCeti.Complex.HadamardThreeLines
