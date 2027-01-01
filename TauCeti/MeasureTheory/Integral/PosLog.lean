/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.SpecialFunctions.Log.PosLog

/-!
# Means of `log⁺` and of the log-Lipschitz modulus

For a nonnegative integrable function `H` and a probability measure `μ`,
`∫ log⁺ H dμ ≤ log⁺ (∫ H dμ) + exp (-1)`.

Jensen's inequality does not apply directly since `log⁺` is not concave; the additive constant
`exp (-1)` is the price of the region where `H < 1`, and it is sharp: if `H` equals `1 / p` on a
set of measure `p` and vanishes elsewhere, the left side is `p * log (1 / p)`, which equals
`exp (-1)` at `p = exp (-1)`, while the right side is `exp (-1)` for every `p`.

The circle-average form `CircleIntegrable.circleAverage_posLog_le_posLog_circleAverage_add` is the
entropy estimate used to bound the proximity function `m(r, f) = circleAverage (log⁺ ‖f‖) 0 r`
of a logarithmic derivative by the logarithm of its circle mean.

The log-Lipschitz modulus `ℓ(r) = r (1 + log⁺ r⁻¹)` is not concave either. Integrating the affine
bound `ℓ(r) ≤ (1 - log ε) (r + ε)` (`Real.mul_one_add_posLog_inv_le`) against a weight `|w|` and
choosing `ε = min D 1` for the mean `D` of `r` gives the substitute `(A + 1) ℓ(D)` for Jensen's
bound, where `A ≥ ∫ |w|`. This is the form needed in Osgood-type uniqueness arguments for
averaged distances.

## Main results

* `MeasureTheory.Integrable.integrable_mul_posLog_const_mul_iff`: rescaling an integrable
  real function by a nonzero constant preserves its weighted logarithmic moment condition.
* `MeasureTheory.Integrable.integral_posLog_le_posLog_integral_add`: the estimate for
  probability measures.
* `CircleIntegrable.circleAverage_posLog_le_posLog_circleAverage_add`: the estimate for circle
  averages.
* `MeasureTheory.Integrable.lintegral_enorm_mul_ofReal_mul_one_add_posLog_inv_le`: the mean of
  the log-Lipschitz modulus `ℓ(r) = r (1 + log⁺ r⁻¹)` of a nonnegative function `δ` against a
  weight `|w|` is at most `(A + 1) ℓ(D)`, where `D` is the mean of `δ` and `A ≥ ∫ |w|`.

## Implementation notes

The estimate follows by integrating the pointwise bound
`log⁺ x ≤ log⁺ M + exp (-1) * (x / max 1 M)` with `M = ∫ H dμ`, a consequence of
`log⁺ (s * y) ≤ log⁺ s + log⁺ y` and of `Real.posLog_le_exp_neg_one_mul`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. **38** (2025), 627–702, proof of Lemma 6.1.7.
-/

public section

open MeasureTheory Metric Real Set

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- Multiplication by a nonzero constant preserves integrability of `Y log⁺ Y` for
integrable real functions, including signed ones. -/
theorem Integrable.integrable_mul_posLog_const_mul_iff {Y : α → ℝ} (hY : Integrable Y μ)
    {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x ↦ c * Y x * log⁺ (c * Y x)) μ ↔
      Integrable (fun x ↦ Y x * log⁺ (Y x)) μ := by
  have hdiff : Integrable (fun x ↦ Y x * (log⁺ (c * Y x) - log⁺ (Y x))) μ := by
    refine hY.mul_bdd (c := log⁺ c + log⁺ c⁻¹) ?_ ?_
    · exact (continuous_posLog.comp_aestronglyMeasurable (hY.const_mul c).aestronglyMeasurable).sub
        (continuous_posLog.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_posLog_mul_sub_posLog_le_posLog_add_posLog hc
  simp only [mul_assoc, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc)]
  simpa only [mul_sub, sub_add_cancel] using
    (integrable_add_iff_integrable_right' (g := fun x ↦ Y x * log⁺ (Y x)) hdiff)

/-- For a nonnegative integrable function `H` and a probability measure `μ`, the mean of
`log⁺ H` is at most `log⁺` of the mean of `H`, plus `exp (-1)`. -/
theorem Integrable.integral_posLog_le_posLog_integral_add [IsProbabilityMeasure μ] {H : α → ℝ}
    (hH : Integrable H μ) (h0 : 0 ≤ᵐ[μ] H) :
    ∫ x, log⁺ (H x) ∂μ ≤ log⁺ (∫ x, H x ∂μ) + exp (-1) := by
  set M := ∫ x, H x ∂μ
  have hM : 0 ≤ M := integral_nonneg_of_ae h0
  set s := max 1 M
  have hs : 0 < s := lt_max_of_lt_left one_pos
  -- The pointwise bound `log⁺ x ≤ log⁺ M + exp (-1) * (x / s)` on `[0, ∞)`.
  have key : ∀ x : ℝ, 0 ≤ x → log⁺ x ≤ log⁺ M + exp (-1) * (x / s) := fun x hx ↦
    calc log⁺ x = log⁺ (s * (x / s)) := by rw [mul_div_cancel₀ _ hs.ne']
      _ ≤ log⁺ s + log⁺ (x / s) := Real.posLog_mul
      _ ≤ log⁺ M + exp (-1) * (x / s) := by
        rw [Real.posLog_eq_log_max_one hM,
          Real.posLog_eq_log (by rw [abs_of_pos hs]; exact le_max_left 1 M)]
        gcongr
        exact Real.posLog_le_exp_neg_one_mul (div_nonneg hx hs.le)
  have hint : Integrable (fun x ↦ log⁺ M + exp (-1) * (H x / s)) μ :=
    (integrable_const _).add ((hH.div_const s).const_mul _)
  calc ∫ x, log⁺ (H x) ∂μ ≤ ∫ x, (log⁺ M + exp (-1) * (H x / s)) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ Real.posLog_nonneg) hint
          (h0.mono fun x hx ↦ key _ hx)
    _ = log⁺ M + exp (-1) * (M / s) := by
        rw [integral_add (integrable_const _) ((hH.div_const s).const_mul _), integral_const,
          integral_const_mul, integral_div]
        simp [M]
    _ ≤ log⁺ M + exp (-1) := by
        gcongr
        exact mul_le_of_le_one_right (exp_pos _).le
          ((div_le_one hs).2 (le_max_right 1 M))

/-- The affine bound `ℓ(r) ≤ (1 - log ε) (r + ε)` of the log-Lipschitz modulus
`ℓ(r) = r (1 + log⁺ r⁻¹)`, integrated against the weight `|w|`: if the mean of `δ ≥ 0` against
`|w|` is `D` and `A ≥ ∫ |w|`, then the mean of `ℓ ∘ δ` against `|w|` is at most
`(1 - log ε) (D + A ε)` for every `ε ∈ (0, 1]`. -/
theorem Integrable.lintegral_enorm_mul_ofReal_mul_one_add_posLog_inv_le_mul_add {w δ : α → ℝ}
    {A D ε : ℝ} (hw : Integrable w μ) (hA : ∫ x, ‖w x‖ ∂μ ≤ A) (hδ₀ : ∀ x, 0 ≤ δ x) (hD₀ : 0 ≤ D)
    (hD : ∫⁻ x, ‖w x‖ₑ * ENNReal.ofReal (δ x) ∂μ = ENNReal.ofReal D) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∫⁻ x, ‖w x‖ₑ * ENNReal.ofReal (δ x * (1 + log⁺ (δ x)⁻¹)) ∂μ ≤
      ENNReal.ofReal ((1 - log ε) * (D + A * ε)) := by
  have hA₀ : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA
  have hW : ∫⁻ x, ‖w x‖ₑ ∂μ ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hw]
    exact ENNReal.ofReal_le_ofReal hA
  have hl : 0 ≤ 1 - log ε := by linarith [log_nonpos hε.le hε₁]
  calc ∫⁻ x, ‖w x‖ₑ * ENNReal.ofReal (δ x * (1 + log⁺ (δ x)⁻¹)) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (1 - log ε) *
          (‖w x‖ₑ * ENNReal.ofReal (δ x) + ENNReal.ofReal ε * ‖w x‖ₑ) ∂μ :=
        lintegral_mono fun x ↦ by
          calc ‖w x‖ₑ * ENNReal.ofReal (δ x * (1 + log⁺ (δ x)⁻¹))
              ≤ ‖w x‖ₑ * ENNReal.ofReal ((1 - log ε) * (δ x + ε)) :=
                mul_le_mul_right (ENNReal.ofReal_le_ofReal
                  (mul_one_add_posLog_inv_le (hδ₀ x) hε hε₁)) _
            _ = _ := by
              rw [ENNReal.ofReal_mul hl, ENNReal.ofReal_add (hδ₀ x) hε.le]
              ring
    _ = ENNReal.ofReal (1 - log ε) *
          (ENNReal.ofReal D + ENNReal.ofReal ε * ∫⁻ x, ‖w x‖ₑ ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ (hw.aestronglyMeasurable.eNorm.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hD]
    _ ≤ ENNReal.ofReal (1 - log ε) *
          (ENNReal.ofReal D + ENNReal.ofReal ε * ENNReal.ofReal A) := by
        gcongr
    _ = ENNReal.ofReal ((1 - log ε) * (D + A * ε)) := by
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_add hD₀ (by positivity),
          ← ENNReal.ofReal_mul hl, mul_comm ε A]

/-- **A substitute for Jensen's inequality for the log-Lipschitz modulus.** If the mean of
`δ ≥ 0` against the weight `|w|` is `D`, then the mean of `ℓ ∘ δ` against `|w|`, with
`ℓ(r) = r (1 + log⁺ r⁻¹)`, is at most `(A + 1) ℓ(D)`, where `A ≥ ∫ |w|`. The modulus `ℓ` is not
concave, so Jensen's inequality does not apply directly. -/
theorem Integrable.lintegral_enorm_mul_ofReal_mul_one_add_posLog_inv_le {w δ : α → ℝ} {A D : ℝ}
    (hw : Integrable w μ) (hA : ∫ x, ‖w x‖ ∂μ ≤ A) (hδ : AEMeasurable δ μ) (hδ₀ : ∀ x, 0 ≤ δ x)
    (hD₀ : 0 ≤ D) (hD : ∫⁻ x, ‖w x‖ₑ * ENNReal.ofReal (δ x) ∂μ = ENNReal.ofReal D) :
    ∫⁻ x, ‖w x‖ₑ * ENNReal.ofReal (δ x * (1 + log⁺ (δ x)⁻¹)) ∂μ ≤
      ENNReal.ofReal ((A + 1) * (D * (1 + log⁺ D⁻¹))) := by
  have hA₀ : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA
  have key {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :=
    hw.lintegral_enorm_mul_ofReal_mul_one_add_posLog_inv_le_mul_add hA hδ₀ hD₀ hD hε hε₁
  rcases hD₀.eq_or_lt with rfl | hDpos
  · -- If `D = 0`, then `δ = 0` wherever `w ≠ 0`.
    have h0 : ∀ᵐ x ∂μ, ‖w x‖ₑ * ENNReal.ofReal (δ x) = 0 :=
      (lintegral_eq_zero_iff' (f := fun x ↦ ‖w x‖ₑ * ENNReal.ofReal (δ x))
        (hw.aestronglyMeasurable.eNorm.mul hδ.ennreal_ofReal)).1 (by rw [hD, ENNReal.ofReal_zero])
    refine le_trans (le_of_eq ?_) zero_le
    refine (lintegral_congr_ae (h0.mono fun x hx ↦ ?_)).trans lintegral_zero
    rcases mul_eq_zero.1 hx with h | h
    · simp [h]
    · rw [ENNReal.ofReal_eq_zero] at h
      simp [le_antisymm h (hδ₀ x)]
  rcases le_or_gt D 1 with hD1 | hD1
  · -- `ε = D`
    refine (key hDpos hD1).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [mul_one_add_posLog_inv_of_le_one hD₀ hD1]
    ring
  · -- `ε = 1`
    refine (key one_pos le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [log_one, (posLog_eq_zero_iff _).2 (by
      rw [abs_inv, abs_of_pos hDpos]; exact inv_le_one_of_one_le₀ hD1.le)]
    nlinarith

end MeasureTheory

/-- For a circle-integrable function `H` that is nonnegative on the circle, the circle average of
`log⁺ H` is at most `log⁺` of the circle average of `H`, plus `exp (-1)`. -/
theorem CircleIntegrable.circleAverage_posLog_le_posLog_circleAverage_add
    {H : ℂ → ℝ} {c : ℂ} {R : ℝ} (hH : CircleIntegrable H c R) (h0 : ∀ z ∈ sphere c |R|, 0 ≤ H z) :
    circleAverage (fun z ↦ log⁺ (H z)) c R ≤ log⁺ (circleAverage H c R) + exp (-1) := by
  simp only [circleAverage_eq_intervalAverage, uIoc_of_le two_pi_pos.le, average_eq']
  have hint : IntegrableOn (fun θ ↦ H (circleMap c R θ)) (Ioc 0 (2 * π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1 hH
  have hne : NeZero (volume.restrict (Ioc 0 (2 * π))) :=
    ⟨by simp [Measure.restrict_eq_zero, pi_pos]⟩
  exact (hint.smul_measure (ENNReal.inv_ne_top.2 (NeZero.ne _)))
    |>.integral_posLog_le_posLog_integral_add
      (.of_forall fun θ ↦ h0 _ (circleMap_mem_sphere' c R θ))
