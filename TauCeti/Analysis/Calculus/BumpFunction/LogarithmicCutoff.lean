/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Logarithmic cutoffs in the plane

A point of the plane has capacity zero: there are smooth compactly supported functions
`χ_n : ℝ × ℝ → [0, 1]`, equal to `1` on discs exhausting the plane, whose Dirichlet energies
`∫ ‖dχ_n‖²` tend to `0` (`TauCeti.exists_seq_contDiff_cutoff_tendsto_integral_sq_norm_fderiv`).
Equivalently, the plane is parabolic, and the constant function `1` is a limit of compactly
supported functions in the homogeneous Sobolev norm `‖dχ‖_{L²}`. This is the reason why the
compactly supported sections are dense in `W^{1,2}` of a closed surface punctured at finitely many
points, and why the constant sections of the Riemann sphere lie in the completion of the compactly
supported sections of the plane.

The cutoffs are logarithmic: `χ_n(w) = σ(2 - log (1 + |w|²) / (n + 1))` for the smooth transition
`σ` from `0` to `1` (`Real.smoothTransition`), with `w` the point of `ℂ` with real coordinates
`z`. It equals `1` where `log (1 + |w|²) ≤ n + 1` and `0` where `|w| ≥ e^(n + 1)`. Its derivative
is of order `n⁻¹ |w| / (1 + |w|²)`, so its energy density is at most a constant times
`n⁻² (1 + |w|²)⁻¹` on the disc `|w| ≤ e^(n + 1)`, whose integral is `π log (1 + e^(2 (n + 1)))`, of
order `n`. Hence the energy of `χ_n` is of order `n⁻¹`. No cutoff of a fixed profile rescaled to
larger discs works: the Dirichlet energy is invariant under dilations of the plane. The radial
profile `TauCeti.logCutoffProfile` is the corresponding cutoff around a puncture of a surface.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  CRC Press, 2015, Section 4.7, on capacity.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Function
open Complex (equivRealProdCLM)

namespace TauCeti

/-- The logarithmic cutoff `χ_n(w) = σ(2 - log (1 + |w|²) / (n + 1))`, for the smooth transition
`σ` from `0` to `1`: it is `1` on `|w|² ≤ e^(n + 1) - 1` and `0` on `|w|² ≥ e^(2 (n + 1)) - 1`. -/
private def logCutoff (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 - ((n : ℝ) + 1)⁻¹ * Real.log (1 + ‖equivRealProdCLM.symm z‖ ^ 2))

private theorem hasFDerivAt_logCutoff (n : ℕ) (z : ℝ × ℝ) :
    HasFDerivAt (logCutoff n)
      (deriv Real.smoothTransition
          (2 - ((n : ℝ) + 1)⁻¹ * Real.log (1 + ‖equivRealProdCLM.symm z‖ ^ 2)) •
        -(((n : ℝ) + 1)⁻¹ • (1 + ‖equivRealProdCLM.symm z‖ ^ 2)⁻¹ •
          (2 : ℕ) • (innerSL ℝ (equivRealProdCLM.symm z)).comp
            (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))) z := by
  have hN := (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt (x := z) |>.norm_sq
  have hL := (hN.const_add 1).log (by positivity)
  have hg := (hL.const_mul ((n : ℝ) + 1)⁻¹).const_sub 2
  exact (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasDerivAt
    |>.comp_hasFDerivAt z hg

open scoped ContDiff in
private theorem contDiff_logCutoff (n : ℕ) : ContDiff ℝ ∞ (logCutoff n) := by
  unfold logCutoff
  refine Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul ?_))
  refine ContDiff.log (contDiff_const.add ((contDiff_norm_sq ℝ).comp
    (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff)) fun z ↦ by positivity

private theorem logCutoff_eq_one {n : ℕ} {z : ℝ × ℝ}
    (hz : Real.log (1 + ‖equivRealProdCLM.symm z‖ ^ 2) ≤ n + 1) : logCutoff n z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ((n : ℝ) + 1)⁻¹ * Real.log (1 + ‖equivRealProdCLM.symm z‖ ^ 2) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hz
  linarith

private theorem logCutoff_nonneg (n : ℕ) (z : ℝ × ℝ) : 0 ≤ logCutoff n z :=
  Real.smoothTransition.nonneg _

private theorem logCutoff_le_one (n : ℕ) (z : ℝ × ℝ) : logCutoff n z ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Off the disc `|w| ≤ e^(n + 1)` the logarithmic cutoff `χ_n` and its derivative vanish. -/
private theorem deriv_smoothTransition_logCutoff_eq_zero {n : ℕ} {z : ℝ × ℝ}
    (hz : Real.exp (n + 1) < ‖equivRealProdCLM.symm z‖) :
    deriv Real.smoothTransition
      (2 - ((n : ℝ) + 1)⁻¹ * Real.log (1 + ‖equivRealProdCLM.symm z‖ ^ 2)) = 0 ∧
        logCutoff n z = 0 := by
  have hlog : 2 * ((n : ℝ) + 1) ≤ Real.log (1 + ‖equivRealProdCLM.symm z‖ ^ 2) := by
    rw [Real.le_log_iff_exp_le (by positivity), mul_comm, Real.exp_mul]
    have h0 : 0 ≤ Real.exp ((n : ℝ) + 1) := (Real.exp_pos _).le
    have := pow_le_pow_left₀ h0 hz.le 2
    rw [← Real.rpow_natCast] at this
    push_cast at this ⊢
    linarith
  have hneg : 2 - ((n : ℝ) + 1)⁻¹ * Real.log (1 + ‖equivRealProdCLM.symm z‖ ^ 2) ≤ 0 := by
    rw [sub_nonpos, le_inv_mul_iff₀ (by positivity)]
    linarith
  exact ⟨Real.smoothTransition.deriv_of_nonpos hneg, Real.smoothTransition.zero_of_nonpos hneg⟩

private theorem hasCompactSupport_logCutoff (n : ℕ) : HasCompactSupport (logCutoff n) :=
  HasCompactSupport.intro (isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (n + 1)))
    fun _ hz ↦ (deriv_smoothTransition_logCutoff_eq_zero (not_le.1 hz)).2

/-- **The energy of the logarithmic cutoffs.** With `L` a bound of the derivative of the smooth
transition, `‖dχ_n‖²` is at most `16 L² / (n + 1)²` times the indicator of the disc
`|w| ≤ e^(n + 1)` times `(1 + |w|²)⁻¹`. -/
private theorem sq_norm_fderiv_logCutoff_le {L : ℝ}
    (hL : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ L) (n : ℕ) (z : ℝ × ℝ) :
    ‖fderiv ℝ (logCutoff n) z‖ ^ 2 ≤ 16 * L ^ 2 / ((n : ℝ) + 1) ^ 2 *
      {z : ℝ × ℝ | ‖equivRealProdCLM.symm z‖ ≤ Real.exp (n + 1)}.indicator
        (fun z ↦ (1 + ‖equivRealProdCLM.symm z‖ ^ 2)⁻¹) z := by
  set w := equivRealProdCLM.symm z
  rw [(hasFDerivAt_logCutoff n z).fderiv]
  by_cases hz : ‖w‖ ≤ Real.exp (n + 1)
  swap
  · rw [(deriv_smoothTransition_logCutoff_eq_zero (not_le.1 hz)).1, zero_smul, norm_zero,
      zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ by positivity) _)
  rw [indicator_of_mem (show z ∈ {z : ℝ × ℝ | ‖equivRealProdCLM.symm z‖ ≤ _} from hz)]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have he : ‖(equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two norm_equivRealProdCLM_symm_le_two_mul
  have hq : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  -- `‖dχ_n‖ ≤ L (n + 1)⁻¹ (1 + |w|²)⁻¹ ⋅ 2 |w| ⋅ 2`.
  have hnorm : ‖deriv Real.smoothTransition (2 - ((n : ℝ) + 1)⁻¹ * Real.log (1 + ‖w‖ ^ 2)) •
      -(((n : ℝ) + 1)⁻¹ • (1 + ‖w‖ ^ 2)⁻¹ •
        (2 : ℕ) • (innerSL ℝ w).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))‖ ≤
      L * (((n : ℝ) + 1)⁻¹ * (1 + ‖w‖ ^ 2)⁻¹) * (2 * ‖w‖ * 2) := by
    rw [norm_smul, norm_neg, norm_smul, norm_smul, ← mul_assoc ‖((n : ℝ) + 1)⁻¹‖, mul_assoc L]
    refine mul_le_mul (hL _) ?_ (by positivity) hL0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_nsmul_le ..).trans ?_) (by positivity)
    rw [Nat.cast_ofNat, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc ‖(innerSL ℝ w).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖
        ≤ ‖innerSL ℝ w‖ * ‖(equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖w‖ * 2 := by
          rw [innerSL_apply_norm]
          exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  calc _ ≤ (L * (((n : ℝ) + 1)⁻¹ * (1 + ‖w‖ ^ 2)⁻¹) * (2 * ‖w‖ * 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = 16 * L ^ 2 / ((n : ℝ) + 1) ^ 2 * (‖w‖ ^ 2 / (1 + ‖w‖ ^ 2)) * (1 + ‖w‖ ^ 2)⁻¹ := by
        field_simp
        ring
    _ ≤ 16 * L ^ 2 / ((n : ℝ) + 1) ^ 2 * 1 * (1 + ‖w‖ ^ 2)⁻¹ := by
        gcongr
        rw [div_le_one hq]
        linarith
    _ = _ := by rw [mul_one]

/-- The integral of `(1 + |w|²)⁻¹` over the disc `|w| ≤ a` of the plane is `π log (1 + a²)`. -/
private theorem integral_indicator_inv_one_add_sq_norm {a : ℝ} (ha : 0 ≤ a) :
    ∫ z : ℝ × ℝ, {z : ℝ × ℝ | ‖equivRealProdCLM.symm z‖ ≤ a}.indicator
      (fun z ↦ (1 + ‖equivRealProdCLM.symm z‖ ^ 2)⁻¹) z = Real.pi * Real.log (1 + a ^ 2) := by
  set f : ℝ → ℝ := (Iic a).indicator fun r ↦ (1 + r ^ 2)⁻¹
  have hf (z : ℝ × ℝ) : {z : ℝ × ℝ | ‖equivRealProdCLM.symm z‖ ≤ a}.indicator
      (fun z ↦ (1 + ‖equivRealProdCLM.symm z‖ ^ 2)⁻¹) z = f ‖equivRealProdCLM.symm z‖ := by
    by_cases h : ‖equivRealProdCLM.symm z‖ ≤ a <;> simp [f, h]
  simp_rw [hf]
  rw [Complex.measurePreserving_equivRealProdCLM_symm.integral_comp
    equivRealProdCLM.symm.toHomeomorph.measurableEmbedding (fun w ↦ f ‖w‖),
    integral_fun_norm_complex]
  -- The radial integral is `∫₀ᵃ r / (1 + r²) dr = log (1 + a²) / 2`.
  have hrad : ∫ r in Ioi (0 : ℝ), r • f r = Real.log (1 + a ^ 2) / 2 := by
    have hind : (fun r ↦ r • f r) = (Iic a).indicator fun r ↦ r * (1 + r ^ 2)⁻¹ := by
      funext r
      by_cases h : r ≤ a <;> simp [f, h]
    rw [hind, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le ha]
    have hderiv (r : ℝ) : HasDerivAt (fun r ↦ Real.log (1 + r ^ 2) / 2)
        (r * (1 + r ^ 2)⁻¹) r := by
      have h := (((hasDerivAt_pow 2 r).const_add 1).log (by positivity)).div_const 2
      convert h using 1
      field_simp
      norm_num
      ring
    have hcont : Continuous fun r : ℝ ↦ r * (1 + r ^ 2)⁻¹ :=
      continuous_id.mul ((by fun_prop : Continuous fun r : ℝ ↦ 1 + r ^ 2).inv₀ fun r ↦ by
        positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hcont.intervalIntegrable _ _)]
    simp
  rw [hrad, smul_eq_mul]
  ring

/-- **The energy of the logarithmic cutoffs tends to zero.** This is the statement that a point has
capacity zero in dimension two. -/
private theorem tendsto_integral_sq_norm_fderiv_logCutoff :
    Tendsto (fun n : ℕ ↦ ∫ z, ‖fderiv ℝ (logCutoff n) z‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hbound (n : ℕ) : ∫ z, ‖fderiv ℝ (logCutoff n) z‖ ^ 2 ≤
      48 * Real.pi * L ^ 2 * (1 / ((n : ℝ) + 1)) := by
    set m : ℝ := (n : ℝ) + 1
    have hm : 1 ≤ m := by simp [m]
    have hK := isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp m)
    have hint : Integrable ({z : ℝ × ℝ | ‖equivRealProdCLM.symm z‖ ≤ Real.exp m}.indicator
        fun z ↦ (1 + ‖equivRealProdCLM.symm z‖ ^ 2)⁻¹) :=
      (ContinuousOn.integrableOn_compact hK (Continuous.continuousOn
        ((by fun_prop : Continuous fun z : ℝ × ℝ ↦ 1 + ‖equivRealProdCLM.symm z‖ ^ 2).inv₀
          fun z ↦ by positivity))).integrable_indicator hK.measurableSet
    -- `log (1 + e^(2m)) ≤ 2 m + 1`.
    have hlog : Real.log (1 + Real.exp m ^ 2) ≤ 2 * m + 1 := by
      rw [Real.log_le_iff_le_exp (by positivity), show 2 * m + 1 = m + m + 1 by ring,
        Real.exp_add (m + m) 1, Real.exp_add m m]
      have h1 : 1 ≤ Real.exp m := Real.one_le_exp (by linarith)
      have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    calc ∫ z, ‖fderiv ℝ (logCutoff n) z‖ ^ 2
        ≤ ∫ z, 16 * L ^ 2 / m ^ 2 * {z : ℝ × ℝ | ‖equivRealProdCLM.symm z‖ ≤ Real.exp m}.indicator
            (fun z ↦ (1 + ‖equivRealProdCLM.symm z‖ ^ 2)⁻¹) z :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
            (hint.const_mul _) (Eventually.of_forall (sq_norm_fderiv_logCutoff_le hL n))
      _ = 16 * L ^ 2 / m ^ 2 * (Real.pi * Real.log (1 + Real.exp m ^ 2)) := by
          rw [integral_const_mul, integral_indicator_inv_one_add_sq_norm (Real.exp_pos m).le]
      _ ≤ 16 * L ^ 2 / m ^ 2 * (Real.pi * (3 * m)) := by
          gcongr
          linarith
      _ = 48 * Real.pi * L ^ 2 * (1 / m) := by
          field_simp
          ring
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ by positivity) hbound ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (48 * Real.pi * L ^ 2)


open scoped ContDiff in
/-- **A point has capacity zero in the plane.** There are smooth compactly supported functions
`χ_n : ℝ × ℝ → [0, 1]` such that every point has `χ_n = 1` there for all large `n`, and whose
Dirichlet energies `∫ ‖dχ_n‖²` tend to `0`. They are the logarithmic cutoffs
`χ_n(w) = σ(2 - log (1 + |w|²) / (n + 1))`. -/
theorem exists_seq_contDiff_cutoff_tendsto_integral_sq_norm_fderiv :
    ∃ χ : ℕ → ℝ × ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧ (∀ z, ∀ᶠ n in atTop, χ n z = 1) ∧
      Tendsto (fun n ↦ ∫ z, ‖fderiv ℝ (χ n) z‖ ^ 2) atTop (𝓝 0) := by
  refine ⟨logCutoff, contDiff_logCutoff, hasCompactSupport_logCutoff,
    fun n z ↦ ⟨logCutoff_nonneg n z, logCutoff_le_one n z⟩, fun z ↦ ?_,
    tendsto_integral_sq_norm_fderiv_logCutoff⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (Real.log (1 + ‖equivRealProdCLM.symm z‖ ^ 2))] with n hn
  exact logCutoff_eq_one (by linarith)

end TauCeti
