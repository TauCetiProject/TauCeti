/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# The two-parameter Mittag-Leffler function

This file defines the two-parameter Mittag-Leffler function
`E_{α,β}(z) = ∑_{k ≥ 0} z ^ k / Γ(α k + β)` for real `α` and complex `β`, `z`, as a `tsum`. The
`tsum` equals the sum of the series only when the series converges, and it is `0` otherwise.
`TauCeti.hasSum_mittagLeffler` shows the convergence for all `z` when `0 < α`. For `0 < α` the
series converges absolutely at every `z`, the function is entire, and it satisfies the two
recurrences `E_{α,β}(z) = 1 / Γ(β) + z E_{α,α+β}(z)` and
`E_{α,β}(z) = β E_{α,β+1}(z) + α z E'_{α,β+1}(z)`. The second recurrence gives the derivative
`d/dt [t ^ (β - 1) E_{α,β}(c t ^ α)] = t ^ (β - 2) E_{α,β-1}(c t ^ α)` for `t > 0`.

The convergence comes from the decay of `1 / Γ(α k + β)`: with `n = ⌊α k⌋₊`, the factorial
bound `Complex.norm_inv_Gamma_add_natCast_mul_factorial_le` gives
`‖1 / Γ(α k + β)‖ n! ≤ B (A + n) ^ N` with constants `A`, `B` and `N` that depend only on `β`.

## Main definitions

* `TauCeti.mittagLeffler α β z`: the two-parameter Mittag-Leffler function `E_{α,β}(z)`.

## Main statements

* `Complex.summable_norm_pow_div_Gamma_mul_add`: for `0 < α` the series converges absolutely.
* `TauCeti.hasSum_mittagLeffler`, `TauCeti.differentiable_mittagLeffler`: for `0 < α` the series
  has the sum `E_{α,β}(z)` at every `z`, and `E_{α,β}` is entire.
* `TauCeti.mittagLeffler_conj`: `E_{α,conj β}(conj z) = conj E_{α,β}(z)`.
* `TauCeti.im_mittagLeffler_eq_zero`, `TauCeti.ofReal_re_mittagLeffler`,
  `TauCeti.hasSum_re_mittagLeffler`: at real parameters and a real argument the value is real, and
  for `0 < α` it is the sum of the real series.
* `TauCeti.mittagLeffler_one_one`, `TauCeti.mittagLeffler_two_one_neg_sq`: `E_{1,1} = exp` and
  `E_{2,1}(-z ^ 2) = cos z`.
* `TauCeti.mittagLeffler_eq_inv_Gamma_add_mul`: for `0 < α`,
  `E_{α,β}(z) = 1 / Γ(β) + z E_{α,α+β}(z)`.
* `TauCeti.mittagLeffler_eq_mul_add_mul_deriv`: for `0 < α`,
  `E_{α,β}(z) = β E_{α,β+1}(z) + α z E'_{α,β+1}(z)`.
* `TauCeti.hasDerivAt_ofReal_cpow_mul_mittagLeffler`: for `0 < α` and `t > 0`,
  `d/dt [t ^ (β - 1) E_{α,β}(c t ^ α)] = t ^ (β - 2) E_{α,β-1}(c t ^ α)`.
* `TauCeti.iteratedDeriv_mittagLeffler_zero`: for `0 ≤ α` the derivatives at `0`,
  `E_{α,β}^(k)(0) = k! / Γ(α k + β)`.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010. Definition 4.2, p. 67, and Theorem 4.1, p. 68.
* R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer Monographs in Mathematics, Springer, Berlin, 2014. (4.1.1),
  p. 56; (4.2.3) and (4.2.4), p. 57; (4.3.1), p. 58.
-/

public section

noncomputable section

open Complex
open scoped Nat

namespace Complex

/-- For `0 < α`, the sequence `s ^ k ‖1 / Γ(α k + β)‖` is bounded for every real `s`. -/
private theorem exists_pow_mul_norm_inv_Gamma_mul_add_le {α : ℝ} (hα : 0 < α) (β : ℂ) (s : ℝ) :
    ∃ C, ∀ k : ℕ, s ^ k * ‖(Complex.Gamma (α * k + β))⁻¹‖ ≤ C := by
  obtain ⟨C, D, hC, hD, hCD⟩ := exists_norm_inv_Gamma_ofReal_add_mul_factorial_floor_le β
  set m : ℕ := ⌈1 / α⌉₊
  set a : ℝ := max |s| 1
  refine ⟨a ^ m * C * Real.exp (a ^ m * D), fun k ↦ ?_⟩
  have hαk : 0 ≤ α * k := by positivity
  set n : ℕ := ⌊α * k⌋₊
  have hkey := hCD (α * k) hαk
  push_cast at hkey
  -- `s ^ k ≤ (a ^ m) ^ (n + 1)` because `k ≤ m (n + 1)`
  have hk : k ≤ m * (n + 1) := by
    have h₁ : 1 / α ≤ m := Nat.le_ceil _
    rw [div_le_iff₀ hα] at h₁
    have h₂ : (k : ℝ) ≤ m * (n + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h₁) (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (sub_nonneg.2 (Nat.lt_floor_add_one (α * k)).le) (Nat.cast_nonneg (α := ℝ) m)]
    exact_mod_cast h₂
  have hpow : s ^ k ≤ (a ^ m) ^ (n + 1) := by
    rw [← pow_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg s) (le_max_left _ _) k).trans
      (pow_le_pow_right₀ (le_max_right _ _) hk)
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  calc s ^ k * ‖(Complex.Gamma (α * k + β))⁻¹‖
      ≤ (a ^ m) ^ (n + 1) * ‖(Complex.Gamma (α * k + β))⁻¹‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = a ^ m * ((a ^ m) ^ n / n !) * (‖(Complex.Gamma (α * k + β))⁻¹‖ * n !) := by
        field_simp
        ring
    _ ≤ a ^ m * ((a ^ m) ^ n / n !) * (C * D ^ n) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = a ^ m * C * ((a ^ m * D) ^ n / n !) := by
        rw [mul_pow]
        ring
    _ ≤ a ^ m * C * Real.exp (a ^ m * D) :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) n)
          (by positivity)

/-- For `0 < α` the series `∑ z ^ k / Γ(α k + β)` converges absolutely at every `z`. -/
theorem summable_norm_pow_div_Gamma_mul_add {α : ℝ} (hα : 0 < α) (β z : ℂ) :
    Summable fun k : ℕ ↦ ‖z ^ k / Complex.Gamma (α * k + β)‖ := by
  obtain ⟨C, hC⟩ := exists_pow_mul_norm_inv_Gamma_mul_add_le hα β (2 * ‖z‖)
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C)
  rw [norm_div, norm_pow, div_eq_mul_inv, ← norm_inv]
  calc ‖z‖ ^ k * ‖(Complex.Gamma (α * k + β))⁻¹‖
      = (2 * ‖z‖) ^ k * ‖(Complex.Gamma (α * k + β))⁻¹‖ * (1 / 2) ^ k := by
        rw [mul_pow, div_pow, one_pow]
        field_simp
    _ ≤ C * (1 / 2) ^ k := mul_le_mul_of_nonneg_right (hC k) (by positivity)

/-- For `α = 0` the series of `E_{0,β}(w)` converges exactly when `‖w‖ < 1` or `Γ(β) = 0`; the
latter happens at the poles of `Γ`, where Mathlib's `Complex.Gamma` takes the value `0`. -/
theorem summable_pow_div_Gamma_zero_mul_add_iff (β w : ℂ) :
    (Summable fun k : ℕ ↦ w ^ k / Complex.Gamma ((0 : ℝ) * k + β)) ↔
      Complex.Gamma β = 0 ∨ ‖w‖ < 1 := by
  simp only [ofReal_zero, zero_mul, zero_add]
  exact TauCeti.summable_geometric_div_const_iff w (Complex.Gamma β)

end Complex

namespace TauCeti

/-- The two-parameter Mittag-Leffler function `E_{α,β}(z)`, the `tsum` of `z ^ k / Γ(α k + β)`.
The `tsum` equals the sum of the series only when the series converges. `hasSum_mittagLeffler`
shows this for all `z` when `0 < α`. When the series does not converge, the value is `0`. -/
def mittagLeffler (α : ℝ) (β z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / Complex.Gamma (α * k + β)

/-- `E_{α,β}(z)` is the `tsum` of `z ^ k / Γ(α k + β)`. This is the sum of the series only when
the series converges. `hasSum_mittagLeffler` shows this for all `z` when `0 < α`. When the series
does not converge, the value is `0`. -/
theorem mittagLeffler_def (α : ℝ) (β z : ℂ) :
    mittagLeffler α β z = ∑' k : ℕ, z ^ k / Complex.Gamma (α * k + β) := (rfl)

/-- `E_{α,β}(0) = 1 / Γ(β)`. -/
@[simp]
theorem mittagLeffler_zero (α : ℝ) (β : ℂ) : mittagLeffler α β 0 = (Complex.Gamma β)⁻¹ := by
  rw [mittagLeffler_def, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

/-- `E_{1,1}` is the exponential function. -/
@[simp]
theorem mittagLeffler_one_one (z : ℂ) : mittagLeffler 1 1 z = Complex.exp z := by
  rw [mittagLeffler_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun k ↦ ?_
  rw [ofReal_one, one_mul, Gamma_nat_eq_factorial]

/-- For `0 < α` the series `∑ z ^ k / Γ(α k + β)` has the sum `E_{α,β}(z)`. -/
theorem hasSum_mittagLeffler {α : ℝ} (hα : 0 < α) (β z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ k / Complex.Gamma (α * k + β)) (mittagLeffler α β z) :=
  (summable_norm_pow_div_Gamma_mul_add hα β z).of_norm.hasSum

/-- Conjugation symmetry of the Mittag-Leffler function: `E_{α,conj β}(conj z) = conj E_{α,β}(z)`.
-/
theorem mittagLeffler_conj (α : ℝ) (β z : ℂ) :
    mittagLeffler α (starRingEnd ℂ β) (starRingEnd ℂ z) = starRingEnd ℂ (mittagLeffler α β z) := by
  rw [mittagLeffler_def, mittagLeffler_def, conj_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [map_div₀, map_pow, ← Gamma_conj, map_add, map_mul, conj_ofReal, conj_natCast]

/-- If `β` and `z` have zero imaginary part, then so does `E_{α,β}(z)`. The hypotheses are on
imaginary parts so that `simp` can discharge them for expressions such as `β = 1` or `z = -x` with
real `x`, which are not coercions of real numbers syntactically. -/
@[simp]
theorem im_mittagLeffler_eq_zero (α : ℝ) {β z : ℂ} (hβ : β.im = 0) (hz : z.im = 0) :
    (mittagLeffler α β z).im = 0 := by
  rw [← conj_eq_iff_im, ← mittagLeffler_conj, conj_eq_iff_im.2 hβ, conj_eq_iff_im.2 hz]

/-- If `β` and `z` have zero imaginary part, then `E_{α,β}(z)` equals its real part. -/
@[simp]
theorem ofReal_re_mittagLeffler (α : ℝ) {β z : ℂ} (hβ : β.im = 0) (hz : z.im = 0) :
    ((mittagLeffler α β z).re : ℂ) = mittagLeffler α β z :=
  Complex.ext (ofReal_re _) (by rw [ofReal_im, im_mittagLeffler_eq_zero α hβ hz])

/-- For `0 < α` and real `β`, `x`, the real series `∑ x ^ k / Γ(α k + β)` has the sum
`E_{α,β}(x)`. -/
theorem hasSum_re_mittagLeffler {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / Real.Gamma (α * k + β)) (mittagLeffler α β x).re := by
  rw [← hasSum_ofReal, ofReal_re_mittagLeffler α (ofReal_im β) (ofReal_im x)]
  refine (hasSum_mittagLeffler hα β x).congr_fun fun k ↦ ?_
  simp [← Gamma_ofReal]

/-- On the ball of radius `‖z‖ + 1`, the terms of the series are bounded by the terms at the
real point `‖z‖ + 1`. -/
private lemma norm_pow_div_Gamma_le_of_mem_ball (α : ℝ) (β : ℂ) {z w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (‖z‖ + 1)) (k : ℕ) :
    ‖w ^ k / Complex.Gamma (α * k + β)‖ ≤
      ‖(((‖z‖ + 1 : ℝ) : ℂ)) ^ k / Complex.Gamma (α * k + β)‖ := by
  rw [norm_div, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg (by positivity)]
  gcongr
  exact (mem_ball_zero_iff.1 hw).le

/-- For `0 < α`, `E_{α,β}` is entire. -/
theorem differentiable_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℂ) :
    Differentiable ℂ (mittagLeffler α β) := fun z ↦
  (differentiableOn_tsum_of_summable_norm
    (F := fun (k : ℕ) w ↦ w ^ k / Complex.Gamma (α * k + β))
    (summable_norm_pow_div_Gamma_mul_add hα β ((‖z‖ + 1 : ℝ) : ℂ))
    (fun k ↦ ((differentiable_pow k).div_const _).differentiableOn) Metric.isOpen_ball
    fun k _ hw ↦ norm_pow_div_Gamma_le_of_mem_ball α β hw k).differentiableAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one _)))

/-- For `0 < α` the termwise derivative of the series has the sum `E'_{α,β}(z)`. -/
theorem hasSum_deriv_mittagLeffler {α : ℝ} (hα : 0 < α) (β z : ℂ) :
    HasSum (fun k : ℕ ↦ k * z ^ (k - 1) / Complex.Gamma (α * k + β))
      (deriv (mittagLeffler α β) z) :=
  (hasSum_deriv_of_summable_norm (F := fun (k : ℕ) w ↦ w ^ k / Complex.Gamma (α * k + β))
    (summable_norm_pow_div_Gamma_mul_add hα β ((‖z‖ + 1 : ℝ) : ℂ))
    (fun k ↦ ((differentiable_pow k).div_const _).differentiableOn) Metric.isOpen_ball
    (fun k _ hw ↦ norm_pow_div_Gamma_le_of_mem_ball α β hw k)
    (mem_ball_zero_iff.2 (lt_add_one _))).congr_fun fun k ↦
      ((hasDerivAt_pow k z).div_const _).deriv.symm

/-- For `0 < α`, the first recurrence: `E_{α,β}(z) = 1 / Γ(β) + z E_{α,α+β}(z)`. -/
theorem mittagLeffler_eq_inv_Gamma_add_mul {α : ℝ} (hα : 0 < α) (β z : ℂ) :
    mittagLeffler α β z = (Complex.Gamma β)⁻¹ + z * mittagLeffler α (α + β) z := by
  have h : HasSum (fun k : ℕ ↦ z ^ (k + 1) / Complex.Gamma (α * ((k + 1 : ℕ) : ℂ) + β))
      (z * mittagLeffler α (α + β) z) :=
    ((hasSum_mittagLeffler hα (α + β) z).mul_left z).congr_fun fun k ↦ by
      rw [pow_succ', mul_div_assoc, Nat.cast_succ, mul_add_one, add_assoc]
  rw [(hasSum_mittagLeffler hα β z).unique
    (HasSum.zero_add (f := fun k : ℕ ↦ z ^ k / Complex.Gamma (α * k + β)) h)]
  simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, one_div]

/-- For `0 < α`, the second recurrence: `E_{α,β}(z) = β E_{α,β+1}(z) + α z E'_{α,β+1}(z)`. -/
theorem mittagLeffler_eq_mul_add_mul_deriv {α : ℝ} (hα : 0 < α) (β z : ℂ) :
    mittagLeffler α β z =
      β * mittagLeffler α (β + 1) z + α * z * deriv (mittagLeffler α (β + 1)) z := by
  refine (hasSum_mittagLeffler hα β z).unique
    ((((hasSum_mittagLeffler hα (β + 1) z).mul_left β).add
      ((hasSum_deriv_mittagLeffler hα (β + 1) z).mul_left (α * z))).congr_fun fun k ↦ ?_)
  have h₁ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((α : ℂ) * k + β)
  rw [add_assoc] at h₁
  have h₂ : z * (k * z ^ (k - 1)) = k * z ^ k := by
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      ring
  linear_combination z ^ k * h₁ - α * (Complex.Gamma (α * k + (β + 1)))⁻¹ * h₂

/-- The derivative of the scaled function: for `0 < α` and `t > 0`,
`d/dt [t ^ (β - 1) E_{α,β}(c t ^ α)] = t ^ (β - 2) E_{α,β-1}(c t ^ α)`. -/
theorem hasDerivAt_ofReal_cpow_mul_mittagLeffler {α : ℝ} (hα : 0 < α) (β c : ℂ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (β - 1) * mittagLeffler α β (c * ((t ^ α : ℝ) : ℂ)))
      ((t : ℂ) ^ (β - 2) * mittagLeffler α (β - 1) (c * ((t ^ α : ℝ) : ℂ))) t := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (β - 1)) ((β - 1) * (t : ℂ) ^ (β - 1 - 1)) t :=
    (hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.2 ht)).hasDerivAt.comp_ofReal
  have hin : HasDerivAt (fun t : ℝ ↦ c * ((t ^ α : ℝ) : ℂ)) (c * ((α * t ^ (α - 1) : ℝ) : ℂ)) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).ofReal_comp).const_mul c
  have hE := (differentiable_mittagLeffler hα β (c * ((t ^ α : ℝ) : ℂ))).hasDerivAt
  refine (hpow.mul (hE.comp t hin)).congr_deriv ?_
  have hrec := mittagLeffler_eq_mul_add_mul_deriv hα (β - 1) (c * ((t ^ α : ℝ) : ℂ))
  rw [sub_add_cancel] at hrec
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hβ : (t : ℂ) ^ (β - 1) = (t : ℂ) ^ (β - 2) * t := by
    have hsub : β - 1 = β - 2 + 1 := by ring
    rw [hsub, cpow_add _ _ ht₀, cpow_one]
  have hα' : ((t ^ (α - 1) : ℝ) : ℂ) * t = ((t ^ α : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.rpow_add_one ht.ne', sub_add_cancel]
  rw [Function.comp_apply, hrec, hβ, sub_sub, one_add_one_eq_two, ofReal_mul]
  linear_combination (t : ℂ) ^ (β - 2) * deriv (mittagLeffler α β) (c * ((t ^ α : ℝ) : ℂ)) * c *
    α * hα'

/-- For `α ≥ 0` the derivatives of the Mittag-Leffler function at `0` are
`E_{α,β}^(k)(0) = k! / Γ(α k + β)`. -/
@[simp]
theorem iteratedDeriv_mittagLeffler_zero {α : ℝ} (hα : 0 ≤ α) (β : ℂ) (k : ℕ) :
    iteratedDeriv k (mittagLeffler α β) 0 = k ! / Complex.Gamma (α * k + β) := by
  have hsum : ∀ z ∈ Metric.eball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (Complex.Gamma (α * k + β))⁻¹ * z ^ k) (mittagLeffler α β z) := by
    intro z hz
    have hs : Summable fun k : ℕ ↦ z ^ k / Complex.Gamma (α * k + β) := by
      rcases hα.eq_or_lt with rfl | hα
      · have hz : ‖z‖ < 1 := by simpa [← ofReal_norm] using hz
        simpa using (summable_geometric_of_norm_lt_one hz).div_const (Complex.Gamma β)
      · exact (hasSum_mittagLeffler hα β z).summable
    exact (mittagLeffler_def α β z ▸ hs.hasSum).congr_fun fun k ↦ by rw [div_eq_mul_inv, mul_comm]
  have h := hasFPowerSeriesOnBall_of_hasSum_mul_pow one_pos hsum
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h.factorial_smul]
  simp [div_eq_mul_inv]

/-! ### Special values -/

/-- `E_{1,0}(z) = z e^z`: the term `k = 0` is `z ^ 0 / Γ(0) = 0`. -/
example (z : ℂ) : mittagLeffler 1 0 z = z * Complex.exp z := by
  rw [mittagLeffler_eq_inv_Gamma_add_mul one_pos, Gamma_zero, inv_zero, zero_add, ofReal_one,
    add_zero, mittagLeffler_one_one]

/-- `z E_{1,2}(z) = e^z - 1`. -/
example (z : ℂ) : z * mittagLeffler 1 2 z = Complex.exp z - 1 := by
  rw [← mittagLeffler_one_one, mittagLeffler_eq_inv_Gamma_add_mul one_pos 1 z, Gamma_one, inv_one,
    ofReal_one, one_add_one_eq_two, add_sub_cancel_left]

/-- `E_{2,1}(-z ^ 2) = cos z`. -/
@[simp]
theorem mittagLeffler_two_one_neg_sq (z : ℂ) : mittagLeffler 2 1 (-z ^ 2) = Complex.cos z := by
  rw [mittagLeffler_def, cos_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  have h : ((2 : ℝ) : ℂ) * k + 1 = ((2 * k : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [h, Gamma_nat_eq_factorial, neg_pow, ← pow_mul]

/-- `E_{2,1}(z ^ 2) = cosh z`. -/
example (z : ℂ) : mittagLeffler 2 1 (z ^ 2) = Complex.cosh z := by
  have hz : z ^ 2 = -(z * I) ^ 2 := by rw [mul_pow, I_sq]; ring
  rw [hz, mittagLeffler_two_one_neg_sq, cos_mul_I]

/-- `z E_{2,2}(z ^ 2) = sinh z`. -/
example (z : ℂ) : z * mittagLeffler 2 2 (z ^ 2) = Complex.sinh z := by
  have hzI : -(z * I) * I = z := by rw [neg_mul, mul_assoc, I_mul_I]; ring
  have hs : -sin (z * I) * I = sinh z := by rw [sin_mul_I, neg_mul, mul_assoc, I_mul_I]; ring
  have h := (hasSum_sin' (-(z * I))).mul_right I
  rw [sin_neg, hs, hzI] at h
  rw [← h.tsum_eq, mittagLeffler_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hk : ((2 : ℝ) : ℂ) * k + 2 = ((2 * k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [hk, Gamma_nat_eq_factorial, div_mul_cancel₀ _ I_ne_zero, ← pow_mul]
  ring

end TauCeti
