/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.NumberTheory.LSeries.Landau.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.LaplaceTransform.Landau
import all TauCeti.NumberTheory.LSeries.Landau.Basic -- for unfolding HasAnalyticExtensionAt
import TauCeti.NumberTheory.LSeries.SummatoryMellin

/-!
# Agreement of the Dirichlet-series and Laplace-transform forms of Landau's theorem

For nonnegative real coefficients `c`, write `∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, c n` for the
summatory function pulled back under `Real.exp`, as in
`LSeriesSummable.hasLaplace_summatory_comp_exp`; its indices start at one, as in `LSeries.term`.
At a positive real parameter, Tonelli identifies its absolute Laplace integral with the
nonnegative Dirichlet sum divided by the parameter. This identifies the abscissae even when
convergence holds at the boundary. Applying Landau's theorem for Laplace transforms to the
continuation divided by its parameter recovers the Dirichlet-series singularity.

## References

* E. Landau, *Über einen Satz von Tschebyschef*, Math. Ann. 61 (1905).
-/

public section

namespace TauCeti.LSeries

open MeasureTheory Metric Set
open scoped ENNReal

variable {c : ℕ → ℝ} {σ σa : ℝ}

/-- A nonnegative coefficient times `n ^ (-σ)` is the extended norm of the Dirichlet term at the
real parameter `σ`; at `n = 0` both sides vanish because `σ ≠ 0`. -/
private lemma ofReal_mul_rpow_neg_eq_eNorm_term (hc : ∀ n, 0 ≤ c n) (hσ : 0 < σ) (n : ℕ) :
    ENNReal.ofReal (c n * (n : ℝ) ^ (-σ)) =
      ‖_root_.LSeries.term (fun m ↦ (c m : ℂ)) (σ : ℂ) n‖ₑ := by
  rw [← ofReal_norm, LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (neg_ne_zero.mpr hσ.ne')]
  · simp [hn, abs_of_nonneg (hc n), Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- The Jacobian of `x = exp t` turns the Mellin weight `x ^ (-(σ + 1))` into the Laplace weight
`exp (-σ t)`. -/
private lemma ofReal_exp_mul_eNorm_cpow (σ t : ℝ) :
    ENNReal.ofReal (Real.exp t) * ‖((Real.exp t : ℝ) : ℂ) ^ (-((σ : ℂ) + 1))‖ₑ =
      ‖Complex.exp (-(σ : ℂ) * t)‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos t).le,
    Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos t), Complex.norm_exp, ← Real.exp_mul,
    ← Real.exp_add]
  congr 2
  simp
  ring

/-- The absolute Laplace integral of the summatory function equals the extended Dirichlet sum
divided by the positive parameter. The term at zero vanishes even when `c 0 ≠ 0`. -/
theorem lintegral_eNorm_cexp_smul_summatory_comp_exp (hc : ∀ n, 0 ≤ c n) (hσ : 0 < σ) :
    (∫⁻ t in Ioi (0 : ℝ),
      ‖Complex.exp (-(σ : ℂ) * t) • ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (c n : ℂ)‖ₑ) =
      ENNReal.ofReal σ⁻¹ * ∑' n, ENNReal.ofReal (c n * (n : ℝ) ^ (-σ)) := by
  -- Transport the Mellin form of the identity along `x = exp t`.
  have hmellin := lintegral_eNorm_summatory_mul_cpow_of_nonneg (fun n ↦ hc n) hσ
  have himg : Real.exp '' Ioi 0 = Ioi 1 := by rw [Real.image_exp_Ioi, Real.exp_zero]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn] at hmellin
  rw [← ENNReal.tsum_mul_left]
  convert hmellin using 1
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [abs_of_pos (Real.exp_pos t), eNorm_smul, eNorm_mul, mul_left_comm,
      ofReal_exp_mul_eNorm_cpow, mul_comm]
  · refine tsum_congr fun n ↦ ?_
    rw [ofReal_mul_rpow_neg_eq_eNorm_term hc hσ, ← ofReal_norm, ← ENNReal.ofReal_mul
      (inv_nonneg.mpr hσ.le), inv_mul_eq_div]

/-- At a positive real parameter, the summatory function is Laplace integrable exactly when the
corresponding Dirichlet series is summable. -/
theorem integrableOn_summatory_comp_exp_iff (hc : ∀ n, 0 ≤ c n) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(σ : ℂ) * t) • ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (c n : ℂ)) (Ioi 0) ↔
      LSeriesSummable (fun n ↦ (c n : ℂ)) σ := by
  have hmeas : Measurable fun t : ℝ ↦
      Complex.exp (-(σ : ℂ) * t) • ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (c n : ℂ) :=
    (by fun_prop : Measurable fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * t)).smul
      ((measurable_from_nat (f := fun m ↦ ∑ n ∈ Finset.Icc 1 m, (c n : ℂ))).comp
        Real.measurable_exp.nat_floor)
  have hfinite (u : ℝ≥0∞) : ENNReal.ofReal σ⁻¹ * u < ∞ ↔ u ≠ ∞ := by
    simp [lt_top_iff_ne_top, ENNReal.mul_eq_top, hσ]
  rw [IntegrableOn, Integrable, hasFiniteIntegral_iff_eNorm,
    lintegral_eNorm_cexp_smul_summatory_comp_exp hc hσ, hfinite]
  simp only [hmeas.aestronglyMeasurable, true_and, ofReal_mul_rpow_neg_eq_eNorm_term hc hσ,
    tsum_eNorm_ne_top_iff_summable_norm, summable_norm_iff, LSeriesSummable]

/-- The infimum of the real Laplace integrability parameters is the positive abscissa of
absolute convergence. Convergence at the infimum is allowed. -/
theorem sInf_integrableOn_summatory_comp_exp (hc : ∀ n, 0 ≤ c n) (hσa : 0 < σa)
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (c n : ℂ)) = (σa : EReal)) :
    sInf {x : ℝ | IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(x : ℂ) * t) • ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (c n : ℂ)) (Ioi 0)} = σa := by
  let S := {x : ℝ | IntegrableOn (fun t : ℝ ↦
    Complex.exp (-(x : ℂ) * t) • ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (c n : ℂ)) (Ioi 0)}
  have hupper : Ioi σa ⊆ S := by
    intro x hx
    refine (integrableOn_summatory_comp_exp_iff hc (hσa.trans hx)).mpr ?_
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    simpa only [habsc, Complex.ofReal_re, EReal.coe_lt_coe_iff, mem_Ioi] using hx
  -- Convergence at any real parameter propagates to the positive parameter `max x (σa / 2)`.
  have hlower : ∀ x ∈ S, σa ≤ x := by
    intro x hx
    have hy : 0 < max x (σa / 2) := lt_max_of_lt_right (half_pos hσa)
    have hint := (Integrable.hasLaplace hx).integrableOn_of_re_le
      (s := (max x (σa / 2) : ℝ)) (by simp)
    have h := ((integrableOn_summatory_comp_exp_iff hc hy).mp hint).abscissaOfAbsConv_le
    rw [habsc, Complex.ofReal_re, EReal.coe_le_coe_iff] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (nonempty_Ioi.mono hupper) hlower
    fun w hw ↦ ?_
  obtain ⟨x, hσx, hxw⟩ := exists_between hw
  exact ⟨x, hupper hσx, hxw⟩

/-! ### Agreement with `TauCeti.LSeries.landau`

For nonnegative coefficients and a positive abscissa of absolute convergence, Landau's theorem for
Laplace transforms, applied to the continuation divided by its parameter, recovers the
Dirichlet-series singularity that `TauCeti.LSeries.landau` proves directly. -/

example (hc : ∀ n, 0 ≤ c n) (hσa : 0 < σa)
    (habsc : LSeries.abscissaOfAbsConv (fun n ↦ (c n : ℂ)) = (σa : EReal)) :
    ¬ HasAnalyticExtensionAt (fun n ↦ (c n : ℂ)) σa := by
  rw [HasAnalyticExtensionAt]
  rintro ⟨r, hr, F, hF, heq⟩
  let ρ := min r σa / 2
  have hmin : 0 < min r σa := lt_min hr hσa
  have hρ : 0 < ρ := half_pos hmin
  have hρr : ρ ≤ r := (half_le_self hmin.le).trans (min_le_left r σa)
  have hρa : ρ < σa := (half_lt_self hmin).trans_le (min_le_right r σa)
  have hsub := ball_subset_ball (x := (σa : ℂ)) hρr
  have hquot : DifferentiableOn ℂ (fun z ↦ F z / z) (ball (σa : ℂ) ρ) := by
    refine (hF.mono hsub).div differentiableOn_id fun z hz ↦ ?_
    have hre : σa - ρ < z.re :=
      Complex.ball_subset_setOfPred_lt_re (by simp) hz
    exact fun hz₀ ↦ (ne_of_gt ((sub_pos.mpr hρa).trans hre)) (by simp [hz₀])
  have hmatch (z : ℂ) (hz : z ∈ ball (σa : ℂ) ρ) (hzre : σa < z.re) :
      HasLaplace (fun t ↦ ((∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, c n : ℝ) : ℂ)) z (F z / z) := by
    have h : LSeriesSummable (fun n ↦ (c n : ℂ)) z :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
        simpa only [habsc, EReal.coe_lt_coe_iff] using hzre)
    rw [heq z (hsub hz) hzre]
    simpa only [Complex.ofReal_sum] using h.hasLaplace_summatory_comp_exp (hσa.trans hzre)
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, c n :=
    .of_forall fun t ↦ Finset.sum_nonneg fun n _ ↦ hc n
  -- Choose a positive real point strictly below the abscissa in the enlarged convergence region.
  let x := σa - ρ / 2
  have hx : 0 < x := by dsimp [x]; linarith
  have hint := integrableOn_cexp_neg_mul_smul_ofReal_of_ae_nonneg hnonneg hρ hquot hmatch
    (s := (x : ℂ)) (by rw [Complex.ofReal_re]; dsimp [x]; linarith)
  have hsum := (integrableOn_summatory_comp_exp_iff hc hx).mp (by
    simpa only [Complex.ofReal_sum] using hint)
  have hle := hsum.abscissaOfAbsConv_le
  rw [habsc, Complex.ofReal_re, EReal.coe_le_coe_iff] at hle
  dsimp [x] at hle
  linarith

end TauCeti.LSeries
