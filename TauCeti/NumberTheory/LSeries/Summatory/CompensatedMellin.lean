/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Summatory.Mellin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.LaplaceTransform.Elementary

/-!
# Mellin transform after subtraction of a summatory main term

Subtracting `A * x` from a Dirichlet series' summatory function subtracts `A / (s - 1)`
from its Mellin transform. If the Dirichlet series converges for real `s` sufficiently
close to `1` from above and the summatory error weighted by `x⁻²` is integrable on `(1, ∞)`,
this transform has a right-hand limit at `1`. This identifies the constant term in smoothed
summation formulas with the right-hand limit at `1` of the compensated Dirichlet series.

Similarly, subtracting `(log x)^(j + 1) / (j + 1) + L` from the summatory function subtracts
`j! / u^(j + 2) + L / u` from its Mellin transform at `u > 0`. If the remaining error is integrable
against `dx / x` on `(1, ∞)`, then `LSeries a u - j! / u^(j + 1)` tends to `L` as `u → 0⁺`
(`TauCeti.LSeries.tendsto_sub_factorial_div_pow_of_integrable_summatory_error`). This is the
Abelian direction used to identify the constant term of sums such as
`∑_{n ≤ x} Λ(n) (log n)^j / n`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.LSeries

/-- The compensated Dirichlet series divided by its parameter is the Mellin transform of
the summatory error. Here the pole is subtracted as `A / (s - 1)` after division by `s`. -/
theorem integral_summatory_sub_linear_mul_cpow {a : ℕ → ℂ} (A : ℂ) {s : ℂ}
    (ha : LSeriesSummable a s) (hs : 1 < s.re) :
    (∫ t in Ioi (1 : ℝ), ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) * (t : ℂ) ^ (-(s + 1))) =
      LSeries a s / s - A / (s - 1) := by
  have hQ : (-s).re < -1 := by simpa using hs
  have hlin : (fun t : ℝ ↦ A * (t : ℂ) * (t : ℂ) ^ (-(s + 1))) =ᵐ[volume.restrict (Ioi 1)]
      fun t ↦ A * (t : ℂ) ^ (-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    rw [mul_assoc]
    congr 1
    calc
      (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (1 + -(s + 1)) := by
        rw [cpow_add _ _ ht₀, cpow_one]
      _ = (t : ℂ) ^ (-s) := by ring_nf
  simp_rw [sub_mul]
  rw [integral_sub (ha.integrableOn_summatory_mul_cpow (zero_lt_one.trans hs))
    (((integrableOn_Ioi_cpow_of_lt hQ zero_lt_one).const_mul A).congr hlin.symm),
    ha.integral_summatory_mul_cpow (zero_lt_one.trans hs), integral_congr_ae hlin,
    integral_const_mul, integral_Ioi_cpow_of_lt hQ zero_lt_one, ofReal_one, one_cpow]
  have he : -s + 1 = -(s - 1) := by ring
  rw [he, neg_div_neg_eq, mul_one_div]

/-- If the Dirichlet series of `a` is summable for real parameters sufficiently close to `1`
from above and the summatory error divided by `x²` is integrable on `(1, ∞)`, the compensated
Dirichlet series has a right-hand limit at `1` given by the integral of that weighted error. -/
theorem tendsto_sub_linear_pole_of_integrable_summatory_error {a : ℕ → ℂ} (A : ℂ)
    (ha : ∀ᶠ σ : ℝ in 𝓝[>] 1, LSeriesSummable a (σ : ℂ))
    (hE : IntegrableOn (fun t : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) / (t : ℂ) ^ 2)
      (Ioi 1)) :
    Tendsto (fun σ : ℝ ↦ LSeries a (σ : ℂ) - A * σ / ((σ : ℂ) - 1)) (𝓝[>] 1)
      (𝓝 (∫ t in Ioi (1 : ℝ), ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) / (t : ℂ) ^ 2)) := by
  let E (t : ℝ) : ℂ := ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) / (t : ℂ) ^ 2
  let K (σ t : ℝ) : ℂ := (t : ℂ) ^ (1 - (σ : ℂ))
  have hLim : Tendsto (fun σ : ℝ ↦ ∫ t in Ioi (1 : ℝ), E t * K σ t) (𝓝[>] 1)
      (𝓝 (∫ t in Ioi (1 : ℝ), E t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖E t‖) ?_ ?_ hE.norm ?_
    · exact .of_forall fun σ ↦ hE.aestronglyMeasurable.mul
        ((measurable_ofReal.pow_const (1 - (σ : ℂ))).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ))] with σ hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hK : ‖K σ t‖ ≤ 1 := by
        dsimp only [K]
        rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), sub_re, one_re, ofReal_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos ht.le (sub_nonpos.mpr hσ.le)
      simpa only [norm_mul, mul_one] using mul_le_mul_of_nonneg_left hK (norm_nonneg (E t))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have h : ContinuousAt (fun σ : ℝ ↦ E t * K σ t) 1 := by
        have hpow := continuous_const_cpow' ht₀
        exact (hpow.comp (by fun_prop : Continuous fun σ : ℝ ↦ 1 - (σ : ℂ))).const_mul (E t)
          |>.continuousAt
      simpa [K] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have hId : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  refine (by simpa only [one_mul] using hId.mul hLim : Tendsto (fun σ : ℝ ↦
    (σ : ℂ) * (∫ t in Ioi (1 : ℝ), E t * K σ t)) (𝓝[>] 1) (𝓝 (∫ t in Ioi (1 : ℝ), E t)))
    |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ)), ha] with σ hσ hsum
  have hσ₀ : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hσ).ne'
  have hInt : (∫ t in Ioi (1 : ℝ), E t * K σ t) =
      LSeries a (σ : ℂ) / (σ : ℂ) - A / ((σ : ℂ) - 1) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_).trans
      (integral_summatory_sub_linear_mul_cpow A hsum (by simpa using hσ))
    have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    dsimp only [E, K]
    rw [div_eq_mul_inv, mul_assoc, ← cpow_two, ← cpow_neg, ← cpow_add _ _ ht₀]
    ring_nf
  rw [hInt, mul_sub, mul_div_cancel₀ _ hσ₀, ← mul_div_assoc, mul_comm (σ : ℂ) A]

/-- **Abelian limit for a logarithmic-power main term.** Suppose the summatory function of `a`
is `(log x) ^ (j + 1) / (j + 1) + L` up to an error that is integrable against `dx / x` on
`(1, ∞)`, and the Dirichlet series of `a` converges absolutely at small positive real
parameters. Then `LSeries a u - j! / u ^ (j + 1)` tends to `L` as `u → 0⁺`. -/
theorem tendsto_sub_factorial_div_pow_of_integrable_summatory_error {a : ℕ → ℂ} (j : ℕ) (L : ℂ)
    (ha : ∀ᶠ u : ℝ in 𝓝[>] 0, LSeriesSummable a (u : ℂ))
    (hE : IntegrableOn (fun t : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) -
      (Real.log t : ℂ) ^ (j + 1) / (j + 1) - L) / t) (Ioi 1)) :
    Tendsto (fun u : ℝ ↦ LSeries a (u : ℂ) - j.factorial / (u : ℂ) ^ (j + 1)) (𝓝[>] 0)
      (𝓝 L) := by
  -- The summatory error in the logarithmic variable `v = log t`.
  let e (v : ℝ) : ℂ :=
    (∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n) - (v : ℂ) ^ (j + 1) / (j + 1) - L
  have he : IntegrableOn e (Ioi 0) := by
    rw [← Real.log_one, ← integrableOn_comp_log_Ioi e one_pos]
    refine hE.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [e, Real.exp_log (zero_lt_one.trans ht), real_smul, ofReal_inv, div_eq_inv_mul]
  -- Each Laplace integral of `e` is bounded by `∫ ‖e‖`.
  have hbound (u : ℝ) (hu : 0 < u) :
      ‖∫ v : ℝ in Ioi 0, Complex.exp (-(u : ℂ) * v) • e v‖ ≤ ∫ v in Ioi 0, ‖e v‖ := by
    refine norm_integral_le_of_norm_le he.norm (ae_restrict_of_forall_mem measurableSet_Ioi
      fun v hv ↦ ?_)
    rw [norm_smul, Complex.norm_exp]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    simpa using mul_nonneg hu.le hv.le
  -- Splitting the Laplace transform of the summatory function into its three parts.
  have hid : ∀ᶠ u : ℝ in 𝓝[>] 0, LSeries a (u : ℂ) - j.factorial / (u : ℂ) ^ (j + 1) =
      L + u * ∫ v : ℝ in Ioi 0, Complex.exp (-(u : ℂ) * v) • e v := by
    filter_upwards [self_mem_nhdsWithin, ha] with u (hu : 0 < u) hsum
    have hu' : 0 < (u : ℂ).re := by simpa using hu
    have hA := hsum.hasLaplace_summatory_comp_exp hu'
    have hP := (hasLaplace_pow (j + 1) hu').const_smul ((j + 1 : ℂ)⁻¹)
    have h := ((hA.sub hP).sub (hasLaplace_const L hu')).integral_eq
    have hfun : ((fun v : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a n) -
        (j + 1 : ℂ)⁻¹ • (fun v : ℝ ↦ (v : ℂ) ^ (j + 1)) - fun _ ↦ L) = e := by
      funext v
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]
      ring
    rw [hfun] at h
    rw [h]
    have hu₀ : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    have hj : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast j.succ_ne_zero
    simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
    ring
  -- The remaining term is at most `u ∫ ‖e‖`, which tends to `0`.
  have hu0 : Tendsto (fun u : ℝ ↦ u * ∫ v in Ioi 0, ‖e v‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _))
  have hrem : Tendsto (fun u : ℝ ↦ (u : ℂ) * ∫ v : ℝ in Ioi 0, Complex.exp (-(u : ℂ) * v) • e v)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hu0
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hu.le]
    exact mul_le_mul_of_nonneg_left (hbound u hu) hu.le
  simpa using (tendsto_const_nhds (x := L)).add hrem |>.congr' (hid.mono fun _ h ↦ h.symm)

end TauCeti.LSeries
