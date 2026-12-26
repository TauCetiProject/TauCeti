/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.Chebyshev.ThetaTransfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Equivalent prime-counting error bounds

At the square-root scale the errors in the Chebyshev functions `ψ` and `θ` cost two
logarithms exactly when the error in the prime-counting function costs one. We prove
this for both the offset and the unoffset logarithmic integral.

The finite-interval estimates take the constant `C` for the error in `ψ` to `C + 4` for `θ`
and `2 * C + 16` for `π`, uniformly in every exponent at least one half.

For the passage between `θ` and `π`, the square root can be replaced by a weight which is
nondecreasing and positive on a tail. Use Abel summation in each direction, splitting
the integral at the point from which the assumed bound holds. The initial interval contributes
a constant.
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped Chebyshev Nat.Prime

namespace Chebyshev

open TauCeti.Real (logIntegral li li_eq_logIntegral_add_li_two hasDerivAt_logIntegral
  differentiableOn_logIntegral)

private theorem intervalIntegrable_primeCounting_div {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ (π ⌊t⌋₊ : ℝ) / t) volume 2 x := by
  have hmono : Monotone (fun t : ℝ ↦ (π ⌊t⌋₊ : ℝ)) := by
    intro a b hab
    exact Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hab))
  simp only [div_eq_mul_inv]
  refine hmono.intervalIntegrable.mul_continuousOn ?_
  rw [uIcc_of_le hx]
  exact continuousOn_id.inv₀ fun _ ht ↦ (two_pos.trans_le ht.1).ne'

private theorem intervalIntegrable_logIntegral_div {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ logIntegral t / t) volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hx]
  have hs : Icc (2 : ℝ) x ⊆ Ioi 1 := fun _ ht ↦ one_lt_two.trans_le ht.1
  exact (differentiableOn_logIntegral.continuousOn.mono hs).div continuousOn_id
    (fun _ ht ↦ (two_pos.trans_le ht.1).ne')

private theorem integral_logIntegral_div {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in 2..x, logIntegral t / t) = logIntegral x * Real.log x - x + 2 := by
  have hgt : ∀ t ∈ uIcc (2 : ℝ) x, 1 < t := by
    rw [uIcc_of_le hx]
    exact fun _ ht ↦ one_lt_two.trans_le ht.1
  have hderiv : ∀ t ∈ uIcc (2 : ℝ) x,
      HasDerivAt (fun t ↦ logIntegral t * Real.log t - t) (logIntegral t / t) t := by
    intro t ht
    have ht₁ := hgt t ht
    have h := ((hasDerivAt_logIntegral ht₁).mul
      (Real.hasDerivAt_log (zero_lt_one.trans ht₁).ne')).sub (hasDerivAt_id t)
    simpa only [inv_mul_cancel₀ (Real.log_pos ht₁).ne', add_sub_cancel_left,
      Pi.sub_def, Pi.mul_def, id_eq, div_eq_mul_inv] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_logIntegral_div hx), TauCeti.Real.logIntegral_two]
  ring

/-- Partial summation for the error in `θ`, with the lower endpoint term for `Li(2) = 0`. -/
theorem theta_sub_self_eq_primeCounting_sub_logIntegral_mul_log_sub_integral {x : ℝ}
    (hx : 2 ≤ x) :
    θ x - x = ((π ⌊x⌋₊ : ℝ) - logIntegral x) * Real.log x -
      (∫ t in 2..x, ((π ⌊t⌋₊ : ℝ) - logIntegral t) / t) - 2 := by
  simp only [sub_div]
  rw [intervalIntegral.integral_sub (intervalIntegrable_primeCounting_div hx)
    (intervalIntegrable_logIntegral_div hx),
    integral_logIntegral_div hx, theta_eq_primeCounting_mul_log_sub_integral hx]
  ring

private theorem abs_integral_le_mul_log {a x M : ℝ} {f : ℝ → ℝ}
    (ha : 1 ≤ a) (hax : a ≤ x) (hf : ∀ t ∈ Icc a x, |f t| ≤ M / t) :
    |∫ t in a..x, f t| ≤ M * Real.log x := by
  have ha₀ := zero_lt_one.trans_le ha
  have hM : 0 ≤ M := by
    simpa using (le_div_iff₀ ha₀).mp ((abs_nonneg _).trans (hf a ⟨le_rfl, hax⟩))
  have ht : 0 ∉ uIcc a x := by
    rw [uIcc_of_le hax]
    exact fun h ↦ ha₀.not_ge h.1
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hax (g := fun t ↦ M * t⁻¹)
    (ae_of_all _ fun t h ↦ ?_) ((intervalIntegrable_inv_iff.mpr (.inr ht)).const_mul M)).trans ?_
  · rw [Real.norm_eq_abs, ← div_eq_mul_inv]
    exact hf t ⟨h.1.le, h.2⟩
  · rw [intervalIntegral.integral_const_mul, integral_inv ht,
      Real.log_div (ha₀.trans_le hax).ne' ha₀.ne']
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg ha)) hM

/-- A uniform error for `θ` over a finite interval gives a bound at the right endpoint.
The additive constant comes from the normalization of `Li` at two. -/
theorem abs_primeCounting_sub_logIntegral_le_of_abs_theta_sub_self_le {x M : ℝ} (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |θ t - t| ≤ M * Real.log t ^ 2) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤ 2 * M * Real.log x + 2 / Real.log 2 := by
  have hx₁ := one_lt_two.trans_le hx
  have hb : |(θ x - x) / Real.log x| ≤ M * Real.log x := by
    have hl := Real.log_pos hx₁
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl, mul_assoc, ← pow_two]
    exact h x ⟨hx, le_rfl⟩
  have hi : |∫ t in 2..x, (θ t - t) / (t * Real.log t ^ 2)| ≤ M * Real.log x := by
    refine abs_integral_le_mul_log one_lt_two.le hx fun t ht ↦ ?_
    have ht₀ := two_pos.trans_le ht.1
    have hl := Real.log_pos (one_lt_two.trans_le ht.1)
    rw [abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity),
      div_le_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ ht₀.ne']
    exact h t ht
  rw [primeCounting_sub_logIntegral_eq hx₁]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (div_pos two_pos (Real.log_pos one_lt_two)), two_mul, add_mul]
  exact add_le_add_left ((abs_add_le _ _).trans (add_le_add hb hi)) _

/-- Removing prime powers costs an absolute increment to the constant, uniform in the
exponent `σ ≥ 1/2`. -/
theorem abs_theta_sub_self_le_of_abs_psi_sub_self_le {σ C x : ℝ} (hσ : 1 / 2 ≤ σ)
    (hx : 2 ≤ x) (h : |ψ x - x| ≤ C * x ^ σ * Real.log x ^ 2) :
    |θ x - x| ≤ (C + 4) * x ^ σ * Real.log x ^ 2 := by
  have hx₁ := one_lt_two.le.trans hx
  have hl := Real.one_half_le_log_of_two_le hx
  have hs : √x ≤ x ^ σ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ hσ
  have hp : 0 ≤ x ^ σ := Real.rpow_nonneg (zero_le_one.trans hx₁) _
  have hlog : 2 * Real.log x ≤ 4 * Real.log x ^ 2 := by nlinarith
  calc
    _ ≤ |ψ x - x| + |ψ x - θ x| := by
      simpa only [sub_sub_sub_cancel_left, abs_sub_comm x] using
        abs_sub (ψ x - x) (ψ x - θ x)
    _ ≤ C * x ^ σ * Real.log x ^ 2 + 2 * √x * Real.log x :=
      add_le_add h (abs_psi_sub_theta_le_sqrt_mul_log hx₁)
    _ ≤ C * x ^ σ * Real.log x ^ 2 + 2 * x ^ σ * Real.log x := by
      have : 0 ≤ Real.log x := Real.log_nonneg hx₁
      gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hlog hp]

/-- Transfer a prime-power estimate to a prime-counting estimate with an explicit
constant independent of the exponent. Only the interval up to the cutoff is needed. -/
theorem abs_primeCounting_sub_logIntegral_le_of_abs_psi_sub_self_le {σ C x : ℝ}
    (hσ : 1 / 2 ≤ σ) (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |ψ t - t| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤ (2 * C + 16) * x ^ σ * Real.log x := by
  have hσ₀ : 0 ≤ σ := by linarith
  have hx₁ := one_lt_two.le.trans hx
  have hpow := Real.one_le_rpow hx₁ hσ₀
  have hC : 0 ≤ C := by
    have hn := (abs_nonneg _).trans (h 2 ⟨le_rfl, hx⟩)
    rw [mul_assoc] at hn
    exact nonneg_of_mul_nonneg_left hn (by positivity)
  refine (abs_primeCounting_sub_logIntegral_le_of_abs_theta_sub_self_le hx (M := (C + 4) * x ^ σ)
    ?_).trans ?_
  · intro t ht
    have ht₀ := two_pos.trans_le ht.1
    refine (abs_theta_sub_self_le_of_abs_psi_sub_self_le hσ ht.1 (h t ht)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht₀.le ht.2 hσ₀) (by positivity)) (sq_nonneg _)
  · have hl := Real.one_half_le_log_of_two_le hx
    have h₂ : 2 / Real.log 2 ≤ 4 := by
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      linarith [Real.one_half_le_log_of_two_le (le_refl 2)]
    linarith [le_mul_of_one_le_left (Real.log_nonneg hx₁) hpow]

-- Both Abel identities have one boundary term and an integral which costs one logarithm.
private theorem isBigO_of_boundary_add_integral {F B H w : ℝ → ℝ} {c C : ℝ}
    (hw : ∀ᶠ t in atTop, ∀ x ≥ t, w t ≤ w x)
    (hw₁ : ∀ᶠ t in atTop, 0 < w t)
    (hint : ∀ x : ℝ, 2 ≤ x → IntervalIntegrable H volume 2 x)
    (hF : ∀ x : ℝ, 2 ≤ x → F x = B x + (∫ t in 2..x, H t) + c)
    (hb : ∀ᶠ x in atTop, |B x| ≤ C * w x * Real.log x)
    (hh : ∀ᶠ t in atTop, |H t| ≤ C * w t / t) :
    F =O[atTop] (fun x ↦ w x * Real.log x) := by
  obtain ⟨u, hu, hu₀, huB, hu₁⟩ :=
    (hw.and (hw₁.and (hb.and (eventually_gt_atTop (1 : ℝ))))).exists
  have hC : 0 ≤ C := by
    rw [mul_assoc] at huB
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans huB) (mul_pos hu₀ (Real.log_pos hu₁))
  have hlarge : ∀ᶠ x in atTop, 1 ≤ w x * Real.log x := by
    filter_upwards [eventually_ge_atTop u,
      (Real.tendsto_log_atTop.const_mul_atTop hu₀).eventually_ge_atTop 1] with x hx hl
    exact hl.trans (mul_le_mul_of_nonneg_right (hu x hx) (Real.log_nonneg (hu₁.le.trans hx)))
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((hh.and hw).and (eventually_ge_atTop (2 : ℝ)))
  have ha₂ := (ha a le_rfl).2
  let D := (∫ t in 2..a, H t) + c
  refine IsBigO.of_bound (2 * C + |D|) ?_
  filter_upwards [eventually_ge_atTop a, hb, hlarge] with x hx hbx hwx
  have hxt := ha₂.trans hx
  have hi : |∫ t in a..x, H t| ≤ C * w x * Real.log x := by
    refine abs_integral_le_mul_log (one_lt_two.le.trans ha₂) hx fun t ht ↦ ?_
    have ht₂ := ha₂.trans ht.1
    obtain ⟨htH, htw⟩ := (ha t ht.1).1
    have : 0 < t := two_pos.trans_le ht₂
    exact htH.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htw x ht.2) hC) this.le)
  have hD : |D| ≤ |D| * (w x * Real.log x) :=
    le_mul_of_one_le_right (abs_nonneg _) hwx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hwx)]
  calc
    _ = |(B x + ∫ t in a..x, H t) + D| := by
      rw [hF x hxt, ← intervalIntegral.integral_interval_sub_left (hint x hxt) (hint a ha₂)]
      dsimp only [D]
      congr 1
      ring
    _ ≤ |B x| + |∫ t in a..x, H t| + |D| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith

/-- Abel summation saves one logarithm on passing from the error in `θ` to the
prime-counting error. For example, one may take `w x = x ^ α` with `0 ≤ α`. -/
theorem primeCounting_sub_logIntegral_isBigO_of_theta_sub_self {w : ℝ → ℝ}
    (hw : ∀ᶠ t in atTop, ∀ x ≥ t, w t ≤ w x)
    (hw₁ : ∀ᶠ t in atTop, 0 < w t)
    (h : (fun x ↦ θ x - x) =O[atTop] (fun x ↦ w x * Real.log x ^ 2)) :
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] (fun x ↦ w x * Real.log x) := by
  obtain ⟨C, -, hb⟩ := isBigO_iff'.mp h
  have hd : ∀ᶠ x in atTop, |θ x - x| ≤ C * w x * Real.log x ^ 2 := by
    filter_upwards [hb, hw₁] with x hx hwx
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ w x * Real.log x ^ 2 by positivity), ← mul_assoc] at hx
    exact hx
  refine isBigO_of_boundary_add_integral (C := C) (c := 2 / Real.log 2)
    (H := fun t ↦ (θ t - t) / (t * Real.log t ^ 2)) (B := fun x ↦ (θ x - x) / Real.log x)
    hw hw₁ (fun x hx ↦ TauCeti.Real.intervalIntegrable_div_mul_log_sq one_lt_two
      (one_lt_two.trans_le hx) (intervalIntegrable_theta_sub_id 2 x))
    (fun _ hx ↦ primeCounting_sub_logIntegral_eq (one_lt_two.trans_le hx)) ?_ ?_
  · filter_upwards [hd, eventually_gt_atTop (1 : ℝ)] with x hx h₁
    have hl := Real.log_pos h₁
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl, mul_assoc (C * w x), ← pow_two]
    exact hx
  · filter_upwards [hd, eventually_gt_atTop (1 : ℝ)] with x hx h₁
    have hl := Real.log_pos h₁
    have hx₀ := zero_lt_one.trans h₁
    rw [abs_div, abs_of_pos (show 0 < x * Real.log x ^ 2 by positivity)]
    rw [div_le_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ hx₀.ne']
    exact hx

/-- Conversely, an upper bound on the absolute prime-counting error gives the
corresponding bound on the error in `θ` with one more logarithm. -/
theorem theta_sub_self_isBigO_of_primeCounting_sub_logIntegral {w : ℝ → ℝ}
    (hw : ∀ᶠ t in atTop, ∀ x ≥ t, w t ≤ w x)
    (hw₁ : ∀ᶠ t in atTop, 0 < w t)
    (h : (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] (fun x ↦ w x * Real.log x)) :
    (fun x ↦ θ x - x) =O[atTop] (fun x ↦ w x * Real.log x ^ 2) := by
  obtain ⟨C, -, hb⟩ := isBigO_iff'.mp h
  have hd : ∀ᶠ x in atTop, |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤ C * (w x * Real.log x) := by
    filter_upwards [hb, hw₁, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hwx hl
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ w x * Real.log x by positivity)] at hx
    exact hx
  simp only [pow_two, ← mul_assoc]
  refine isBigO_of_boundary_add_integral (C := C) (c := -2)
    (w := fun x ↦ w x * Real.log x)
    (B := fun x ↦ ((π ⌊x⌋₊ : ℝ) - logIntegral x) * Real.log x)
    (H := fun t ↦ -(((π ⌊t⌋₊ : ℝ) - logIntegral t) / t))
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hw, hw₁, eventually_gt_atTop (1 : ℝ)] with t ht hwₜ ht₁
    intro x hx
    exact mul_le_mul (ht x hx) (Real.log_le_log (zero_lt_one.trans ht₁) hx)
      (Real.log_nonneg ht₁.le) (hwₜ.le.trans (ht x hx))
  · filter_upwards [hw₁, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
    exact mul_pos hx (zero_lt_one.trans_le hl)
  · intro x hx
    simp only [sub_div]
    exact ((intervalIntegrable_primeCounting_div hx).sub
      (intervalIntegrable_logIntegral_div hx)).neg
  · intro x hx
    rw [intervalIntegral.integral_neg,
      theta_sub_self_eq_primeCounting_sub_logIntegral_mul_log_sub_integral hx]
    ring
  · filter_upwards [hd, eventually_gt_atTop (1 : ℝ)] with x hx h₁
    have hl := Real.log_pos h₁
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_right hx hl.le
  · filter_upwards [hd, eventually_gt_atTop (0 : ℝ)] with x hx h₀
    rw [abs_neg, abs_div, abs_of_pos h₀]
    exact div_le_div_of_nonneg_right hx h₀.le

/-- The terms from higher prime powers fit within the square-root error term. -/
theorem psi_sub_self_isBigO_iff_theta_sub_self :
    (fun x ↦ ψ x - x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x ^ 2) ↔
    (fun x ↦ θ x - x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x ^ 2) := by
  have h : (fun x ↦ ψ x - θ x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x ^ 2) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with x hx hl
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ √x * Real.log x ^ 2 by positivity), ← mul_assoc]
    exact (abs_psi_sub_theta_le_sqrt_mul_log hx).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : 2 ≠ 0)) (by positivity))
  exact ⟨fun hψ ↦ (hψ.sub h).congr_left fun _ ↦ by ring,
    fun hθ ↦ (h.add hθ).congr_left fun _ ↦ by ring⟩

/-- Equivalence of the two classical prime error bounds in the von Koch criterion. -/
theorem psi_sub_self_isBigO_iff_primeCounting_sub_logIntegral :
    (fun x ↦ ψ x - x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x ^ 2) ↔
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x) := by
  rw [psi_sub_self_isBigO_iff_theta_sub_self]
  have hw : ∀ᶠ t in atTop, ∀ x ≥ t, √t ≤ √x :=
    Eventually.of_forall fun _ _ h ↦ Real.sqrt_le_sqrt h
  have hw₁ : ∀ᶠ t in atTop, 0 < √t :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ Real.sqrt_pos_of_pos h
  exact ⟨primeCounting_sub_logIntegral_isBigO_of_theta_sub_self hw hw₁,
    theta_sub_self_isBigO_of_primeCounting_sub_logIntegral hw hw₁⟩

/-- The change of normalization from `Li` to `li` has no effect on the square-root bound. -/
theorem primeCounting_sub_logIntegral_isBigO_iff_sub_li :
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x) ↔
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - li x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x) := by
  have hc : (fun _ : ℝ ↦ li 2) =O[atTop] (fun x : ℝ ↦ √x * Real.log x) := by
    refine IsBigO.of_bound ‖li 2‖ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with x hx hl
    apply le_mul_of_one_le_right (norm_nonneg _)
    exact (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hx) hl).trans
      (Real.le_norm_self _)
  constructor
  · intro h
    refine (h.sub hc).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [li_eq_logIntegral_add_li_two hx, sub_add_eq_sub_sub]
  · intro h
    refine (h.add hc).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [li_eq_logIntegral_add_li_two hx, sub_add_eq_sub_sub, sub_add_cancel]

end Chebyshev
