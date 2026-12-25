/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Equality
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Convergence of truncations of the non-linear Fourier transform

Let `q` be square-integrable on `[0, ∞)` and let `q^*` be the boundary function of its
non-linear Fourier transform (`TauCeti.diracNonlinearFourierBoundary`). For `T ≥ 0` the
truncated potential `q · 1_{(0, T)}` has transform with boundary function
`ρ(T, x) = b(T, x) / a(T, x)` (`TauCeti.diracNonlinearFourierBoundary_eq_of_ae_eq_zero`). This
file proves that these truncated transforms converge to `q^*` as `T → ∞`, with a rate, and that
the logarithmic moduli `log |a(T, ·)|` of the finite-time transmission coefficients converge to
the boundary values `log |a(∞, ·)|` in `L¹(ℝ)`. The scattering functions themselves converge in
measure: `a(T, ·) → a(∞, ·)` and `b(T, ·) → b(∞, ·)` in measure for the Poisson measure
`dx / (1 + x²)`, and for every finite measure absolutely continuous with respect to `dx`.

## Main results

* `TauCeti.lintegral_eNorm_diracNonlinearFourierBoundary_comp_add_sq_le`: the tail Plancherel
  inequality `‖ρ₂‖²_{L²(ℝ)} ≤ π ∫_T^∞ |q|²` for the transform `ρ₂` of the tail `q(T + ·)`;
* `TauCeti.lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq_le`: the
  rate `‖q^* - ρ(T, ·)‖²_{L²(ℝ)} ≤ 4π ∫_T^∞ |q|²`;
* `TauCeti.tendsto_lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq` and
  `TauCeti.tendstoInMeasure_diracScatteringRho`: hence `ρ(T, ·) → q^*` in `L²(ℝ)`, and in measure
  for every measure `μ ≤ dx` on `ℝ`, such as the Poisson measure `dx / (1 + x²)` or Lebesgue
  measure on a bounded interval;
* `TauCeti.ae_eq_diracNonlinearFourierBoundary_of_tendsto`: up to null sets, `q^*` is the only
  `L²(ℝ)` limit of the truncated transforms;
* `TauCeti.exists_diracNonlinearFourier_plancherel`: **the non-linear Plancherel theorem**, in a
  form which does not mention the upper half-plane: there is a measurable `F` with `|F| < 1`
  almost everywhere, `‖F - ρ(T, ·)‖²_{L²(ℝ)} ≤ 4π ∫_T^∞ |q|²` for every `T ≥ 0` and
  `∫_ℝ -log (1 - |F(x)|²) dx = π ∫₀^∞ |q|²`;
* `TauCeti.tendsto_integral_abs_log_norm_diracScatteringABoundary_sub_log_norm_diracScatteringA`:
  `log |a(T, ·)| → log |a(∞, ·)|` in `L¹(ℝ)`;
* `TauCeti.tendsto_diracScatteringALimit_comp_add`: the infinite-time transmission coefficient
  `a_{>T}(∞, z)` of the tail `q(T + ·)` tends to `1` at every `z` of the upper half-plane;
* `TauCeti.tendstoInMeasure_diracScatteringA` and `TauCeti.tendstoInMeasure_diracScatteringB`:
  `a(T, ·) → a(∞, ·)` and `b(T, ·) → b(∞, ·) = q^* a(∞, ·)` in measure, for every finite measure
  `μ ≪ dx` on `ℝ`, such as the Poisson measure `dx / (1 + x²)`.

## Implementation notes

By the concatenation law at the boundary
(`TauCeti.ae_diracNonlinearFourierBoundary_eq_add_div`), almost everywhere
`q^* = (u ρ₂ + ρ₁) / (1 + u ρ₂ conj ρ₁)`, where `ρ₁ = ρ(T, ·)`, `|u| = 1` and `ρ₂` is the boundary
function of the transform of the tail `q(T + ·)`. The Moebius bound
`TauCeti.norm_div_one_sub_conj_mul_add_le` gives `|q^* - ρ₁| ≤ |ρ₂| (1 + |ρ₁|) ≤ 2 |ρ₂|`, and
`|ρ₂|² ≤ -log (1 - |ρ₂|²) ≤ 2 log |a₂|`, where `a₂` is the boundary transmission of the tail.
The Plancherel inequality for the tail bounds `∫ log |a₂|` by `(π/2) ∫_T^∞ |q|²`.

For the logarithms, `log |a(∞, ·)| - log |a(T, ·)| = log |a₂| + log |1 + u ρ₂ conj ρ₁|`, and for
every `ε > 0` the cross term is at most `ε log |a(T, ·)| + ε⁻¹ log |a₂|` in absolute value
(`TauCeti.ae_abs_log_norm_diracScatteringABoundary_sub_sub_le`). Integrating,
`∫ |log |a(∞, x)| - log |a(T, x)|| dx ≤ (π/2) (ε ∫₀^∞ |q|² + (1 + ε⁻¹) ∫_T^∞ |q|²)`.

For the transmission coefficients, the concatenation law
(`TauCeti.ae_diracScatteringABoundary_eq_mul_one_add`) gives
`a(T, x) / a(∞, x) = a₂⁻¹ / (1 + u ρ₂ conj ρ₁)` almost everywhere, where `|u ρ₂ conj ρ₁| ≤ |ρ₂|`.
The tail transform `ρ₂` tends to `0` in `L²(ℝ)`, and `a₂⁻¹` tends to `1` in `L²(Π)` for the
Poisson measure `Π`: it is the boundary function of the holomorphic function `1 / a_{>T}(∞, ·)`,
bounded by `1`, so `∫ |a₂⁻¹ - 1|² dΠ ≤ 2π (1 - Re a_{>T}(∞, i)⁻¹)`
(`TauCeti.integral_norm_upperHalfPlaneBoundaryFun_sub_one_sq_le`), and `a_{>T}(∞, i) → 1`.
Hence `a(T, ·) / a(∞, ·) → 1` in `Π`-measure. Multiplying by the fixed function `a(∞, ·)` and
then by `ρ(T, ·) → q^*` gives the convergence of `a(T, ·)` and of `b(T, ·) = ρ(T, ·) a(T, ·)`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5: the convergence of truncations in measure and of `log |a(T, ·)|`, and
  of `a(T, ·)` and `b(T, ·)` in measure.
-/

public section

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Real Topology

namespace TauCeti

variable {q : ℝ → ℂ}

variable (hq : MemLp q 2 (volume.restrict (Ici 0)))
include hq

/-- For a square-integrable potential, a time `T ≥ 0` and almost every real `x`, the boundary
function `q^*` of the non-linear Fourier transform differs from the truncated transform
`ρ(T, x)` by at most twice the boundary function of the transform of the tail `q(T + ·)`. -/
theorem ae_norm_diracNonlinearFourierBoundary_sub_diracScatteringRho_le {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ x : ℝ, ‖diracNonlinearFourierBoundary q x - diracScatteringRho q T x‖ ≤
      2 * ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖ := by
  have hI : IntegrableOn q (Icc 0 T) := hq.integrableOn_Icc_of_Ici one_le_two
  filter_upwards [ae_diracNonlinearFourierBoundary_eq_add_div hq hT,
    ae_norm_diracNonlinearFourierBoundary_lt_one (hq.comp_add_left_restrict_Ici_of_nonneg hT)]
    with x hx hρ₂
  have hu := norm_exp_mul_conj_diracScatteringA_div_eq_one hI hT x
  set u := exp (2 * I * (T * x)) * conj (diracScatteringA q T x) / diracScatteringA q T x
  set ρ₂ := diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x
  set ρ₁ := diracScatteringRho q T x
  have hρ₁ : ‖ρ₁‖ < 1 := norm_diracScatteringRho_lt_one hI hT (by simp)
  have huρ : ‖u * ρ₂‖ = ‖ρ₂‖ := by rw [norm_mul, hu, one_mul]
  have h := norm_div_one_sub_conj_mul_add_le (z := u * ρ₂) (w := -ρ₁) (huρ ▸ hρ₂.le)
    (by rw [norm_neg]; exact hρ₁.le)
  have heq : (u * ρ₂ - -ρ₁) / (1 - conj (-ρ₁) * (u * ρ₂)) + -ρ₁ =
      (u * ρ₂ + ρ₁) / (1 + u * ρ₂ * conj ρ₁) - ρ₁ := by
    rw [map_neg]
    ring
  rw [heq, huρ, norm_neg] at h
  rw [hx]
  nlinarith [norm_nonneg ρ₂]

/-- **The tail Plancherel inequality.** For a potential square-integrable on `[0, ∞)` and
`T ≥ 0`, the boundary function `ρ₂` of the non-linear Fourier transform of the tail `q(T + ·)`
satisfies `‖ρ₂‖²_{L²(ℝ)} ≤ π ∫_T^∞ |q|²`. -/
theorem lintegral_eNorm_diracNonlinearFourierBoundary_comp_add_sq_le {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ x : ℝ, ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (π * ∫ s in Ioi T, ‖q s‖ ^ 2) := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hT
  have hL := ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le hq₂
  have hint := (integrable_log_norm_diracScatteringABoundary hq₂).const_mul 2
  have hnn : 0 ≤ᵐ[volume] fun x ↦
      2 * Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖ :=
    hL.mono fun x hx ↦ by
      simp only [Pi.zero_apply]
      linarith [hx.1, hx.2]
  calc ∫⁻ x : ℝ, ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖ₑ ^ 2
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal
          (2 * Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_norm_diracNonlinearFourierBoundary_lt_one hq₂, hL] with x hlt hLx
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        -- `|ρ₂|² ≤ -log (1 - |ρ₂|²) ≤ 2 log |a₂|`
        linarith [hLx.2, Real.neg_log_one_sub_sub_nonneg
          (pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero)]
    _ = ENNReal.ofReal
          (∫ x, 2 * Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ ≤ ENNReal.ofReal (π * ∫ s in Ioi T, ‖q s‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        linarith [integral_log_norm_diracScatteringABoundary_comp_add_le hq hT]

/-- **The rate of convergence of truncations.** For a potential square-integrable on `[0, ∞)`
and `T ≥ 0`, the boundary function `q^*` of the non-linear Fourier transform and the transform
`ρ(T, ·) = b(T, ·) / a(T, ·)` of the truncation `q · 1_{(0, T)}` satisfy
`‖q^* - ρ(T, ·)‖²_{L²(ℝ)} ≤ 4π ∫_T^∞ |q|²`. -/
theorem lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq_le {T : ℝ}
    (hT : 0 ≤ T) :
    ∫⁻ x : ℝ, ‖diracNonlinearFourierBoundary q x - diracScatteringRho q T x‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * π * ∫ s in Ioi T, ‖q s‖ ^ 2) := by
  calc ∫⁻ x : ℝ, ‖diracNonlinearFourierBoundary q x - diracScatteringRho q T x‖ₑ ^ 2
      ≤ ∫⁻ x : ℝ, 4 * ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖ₑ ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_norm_diracNonlinearFourierBoundary_sub_diracScatteringRho_le hq hT]
          with x hx
        -- `|q^* - ρ₁|² ≤ (2 |ρ₂|)² = 4 |ρ₂|²`
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [norm_nonneg (diracNonlinearFourierBoundary q x - diracScatteringRho q T x)]
    _ = 4 * ∫⁻ x : ℝ, ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top
    _ ≤ 4 * ENNReal.ofReal (π * ∫ s in Ioi T, ‖q s‖ ^ 2) := by
        gcongr
        exact lintegral_eNorm_diracNonlinearFourierBoundary_comp_add_sq_le hq hT
    _ = ENNReal.ofReal (4 * π * ∫ s in Ioi T, ‖q s‖ ^ 2) := by
        rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]

/-- **Convergence of truncations in `L²(ℝ)`.** For a potential square-integrable on `[0, ∞)`,
the transforms `ρ(T, ·)` of the truncations converge to `q^*` in `L²(ℝ)` as `T → ∞`. -/
theorem tendsto_lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq :
    Tendsto (fun T ↦ ∫⁻ x : ℝ,
      ‖diracNonlinearFourierBoundary q x - diracScatteringRho q T x‖ₑ ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ ↦ ENNReal.ofReal (4 * π * ∫ s in Ioi T, ‖q s‖ ^ 2)) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_integral_Ioi_zero (f := fun s ↦ ‖q s‖ ^ 2) (μ := volume)
      tendsto_id).const_mul (4 * π)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ((eventually_ge_atTop 0).mono fun _ hT ↦
      lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq_le hq hT)

/-- If the truncated transforms `ρ(T, ·)` converge in `L²(ℝ)` to an almost everywhere strongly
measurable `F`, then they converge to `F` in measure for every measure `μ ≤ dx`. -/
private theorem tendstoInMeasure_diracScatteringRho_of_tendsto {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F)
    (h : Tendsto (fun T ↦ ∫⁻ x : ℝ, ‖F x - diracScatteringRho q T x‖ₑ ^ 2) atTop (𝓝 0))
    {μ : Measure ℝ} (hμ : μ ≤ volume) :
    TendstoInMeasure μ (fun T (x : ℝ) ↦ diracScatteringRho q T x) atTop F := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  have h' : Tendsto (fun T ↦ (∫⁻ x : ℝ, ‖F x - diracScatteringRho q T x‖ₑ ^ 2) ^ (1 / (2 : ℝ)))
      atTop (𝓝 0) := by
    have h₁ := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp h
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hρ : AEStronglyMeasurable (fun x : ℝ ↦ diracScatteringRho q T x) :=
    ((continuousOn_diracScatteringRho (hq.integrableOn_Icc_of_Ici one_le_two) hT).comp_continuous
      continuous_ofReal fun _ ↦ by simp).aestronglyMeasurable
  refine (eLpNorm_mono_measure _ hμ).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hρ.sub hF)]
  simp_rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Pi.sub_apply, eNorm_sub_rev]

/-- **Convergence of truncations in measure.** For a potential square-integrable on `[0, ∞)`,
the transforms `ρ(T, ·)` of the truncations converge to `q^*` in measure as `T → ∞`, for every
measure `μ ≤ dx` on `ℝ`: for instance the Poisson measure `dx / (1 + x²)`
(`TauCeti.upperHalfPlanePoissonMeasure_le_volume`) or Lebesgue measure on a bounded interval. -/
theorem tendstoInMeasure_diracScatteringRho {μ : Measure ℝ} (hμ : μ ≤ volume) :
    TendstoInMeasure μ (fun T (x : ℝ) ↦ diracScatteringRho q T x) atTop
      (diracNonlinearFourierBoundary q) :=
  tendstoInMeasure_diracScatteringRho_of_tendsto hq
    (aestronglyMeasurable_diracNonlinearFourierBoundary hq)
    (tendsto_lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq hq) hμ

/-- **Uniqueness of the limit of truncations.** For a potential square-integrable on `[0, ∞)`,
every almost everywhere strongly measurable `L²(ℝ)` limit of the truncated transforms `ρ(T, ·)`
agrees almost everywhere with the boundary function `q^*` of the non-linear Fourier
transform. -/
theorem ae_eq_diracNonlinearFourierBoundary_of_tendsto {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F)
    (h : Tendsto (fun T ↦ ∫⁻ x : ℝ, ‖F x - diracScatteringRho q T x‖ₑ ^ 2) atTop (𝓝 0)) :
    F =ᵐ[volume] diracNonlinearFourierBoundary q :=
  tendstoInMeasure_ae_unique (tendstoInMeasure_diracScatteringRho_of_tendsto hq hF h le_rfl)
    (tendstoInMeasure_diracScatteringRho hq le_rfl)

/-- **The non-linear Plancherel theorem.** For a potential `q` square-integrable on `[0, ∞)`,
there is an almost everywhere strongly measurable `F : ℝ → ℂ` with `|F| < 1` almost everywhere,
with `‖F - b(T, ·)/a(T, ·)‖²_{L²(ℝ)} ≤ 4π ∫_T^∞ |q|²` for every `T ≥ 0`, and with
`∫_ℝ -log (1 - |F(x)|²) dx = π ∫₀^∞ |q|²`. The function `F` is the boundary function `q^*` of the
non-linear Fourier transform; by `TauCeti.ae_eq_diracNonlinearFourierBoundary_of_tendsto`, the
bound determines it almost everywhere. -/
theorem exists_diracNonlinearFourier_plancherel :
    ∃ F : ℝ → ℂ, AEStronglyMeasurable F ∧ (∀ᵐ x : ℝ, ‖F x‖ < 1) ∧
      (∀ T, 0 ≤ T → ∫⁻ x : ℝ, ‖F x - diracScatteringRho q T x‖ₑ ^ 2 ≤
        ENNReal.ofReal (4 * π * ∫ s in Ioi T, ‖q s‖ ^ 2)) ∧
      Integrable (fun x ↦ Real.log (1 - ‖F x‖ ^ 2)) ∧
      ∫ x, -Real.log (1 - ‖F x‖ ^ 2) = π * ∫ s in Ioi 0, ‖q s‖ ^ 2 :=
  ⟨diracNonlinearFourierBoundary q, aestronglyMeasurable_diracNonlinearFourierBoundary hq,
    ae_norm_diracNonlinearFourierBoundary_lt_one hq,
    fun _ hT ↦ lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq_le hq hT,
    by simpa using (integrable_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq hq).neg,
    integral_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq hq⟩

/-- For a square-integrable potential, a time `T ≥ 0` and `ε > 0`,
`∫ |log |a(∞, x)| - log |a(T, x)|| dx ≤ (π/2) (ε ∫₀^∞ |q|² + (1 + ε⁻¹) ∫_T^∞ |q|²)`. -/
private theorem integral_abs_log_norm_diracScatteringABoundary_sub_le {T ε : ℝ} (hT : 0 ≤ T)
    (hε : 0 < ε) :
    ∫ x, |Real.log ‖diracScatteringABoundary q x‖ - Real.log ‖diracScatteringA q T x‖| ≤
      π / 2 * (ε * (∫ s in Ioi 0, ‖q s‖ ^ 2) + (1 + ε⁻¹) * ∫ s in Ioi T, ‖q s‖ ^ 2) := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hT
  have hqT : MemLp q 2 (volume.restrict (Icc 0 T)) :=
    hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
  have hint₁ := integrable_log_norm_diracScatteringA hqT hT
  have hint₂ := integrable_log_norm_diracScatteringABoundary hq₂
  -- pointwise, `|log |a(∞)| - log |a(T)|| ≤ ε log |a(T)| + (1 + ε⁻¹) log |a₂|`
  have hpt : (fun x ↦ |Real.log ‖diracScatteringABoundary q x‖ -
        Real.log ‖diracScatteringA q T x‖|) ≤ᵐ[volume]
      fun x ↦ ε * Real.log ‖diracScatteringA q T x‖ +
        (1 + ε⁻¹) * Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖ := by
    filter_upwards [ae_abs_log_norm_diracScatteringABoundary_sub_sub_le hq hT hε,
      ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le hq₂] with x hx hL
    have h0 : 0 ≤ Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖ := by
      linarith [hL.1, hL.2]
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2, inv_pos.2 hε]
  have hle := integral_mono_ae
    ((integrable_log_norm_diracScatteringABoundary hq).sub hint₁).abs
    ((hint₁.const_mul ε).add (hint₂.const_mul (1 + ε⁻¹))) hpt
  simp only [Pi.add_apply, Pi.sub_apply] at hle
  rw [integral_add (hint₁.const_mul ε) (hint₂.const_mul _), integral_const_mul,
    integral_const_mul, integral_log_norm_diracScatteringA hqT hT] at hle
  have htail := integral_log_norm_diracScatteringABoundary_comp_add_le hq hT
  have hhead : ∫ r in (0 : ℝ)..T, ‖q r‖ ^ 2 ≤ ∫ s in Ioi 0, ‖q s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set
      (IntegrableOn.mono_set (hq.integrable_norm_pow two_ne_zero) Ioi_subset_Ici_self)
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)
  have h₁ : ε * (π / 2 * ∫ r in (0 : ℝ)..T, ‖q r‖ ^ 2) ≤
      ε * (π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2) := by
    gcongr
  have h₂ := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 1 + ε⁻¹)
  calc _ ≤ _ := hle
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

/-- **Convergence of the logarithmic moduli of truncations.** For a potential square-integrable
on `[0, ∞)`, `log |a(T, ·)| → log |a(∞, ·)|` in `L¹(ℝ)` as `T → ∞`, where `a(∞, x)` are the
boundary values of the infinite-time transmission coefficient. -/
theorem tendsto_integral_abs_log_norm_diracScatteringABoundary_sub_log_norm_diracScatteringA :
    Tendsto (fun T ↦ ∫ x, |Real.log ‖diracScatteringABoundary q x‖ -
      Real.log ‖diracScatteringA q T x‖|) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun T ↦
    ha.trans_le (integral_nonneg fun _ ↦ abs_nonneg _), fun δ hδ ↦ ?_⟩
  -- choose `ε > 0` making the head term smaller than `δ / 2`
  obtain ⟨ε, hεQ, hε⟩ : ∃ ε : ℝ, π / 2 * (ε * ∫ s in Ioi 0, ‖q s‖ ^ 2) < δ / 2 ∧ 0 < ε := by
    have hlim : Tendsto (fun ε : ℝ ↦ π / 2 * (ε * ∫ s in Ioi 0, ‖q s‖ ^ 2)) (𝓝[>] 0)
        (𝓝 (π / 2 * (0 * ∫ s in Ioi 0, ‖q s‖ ^ 2))) :=
      ((tendsto_id.mul tendsto_const_nhds).const_mul _).mono_left nhdsWithin_le_nhds
    rw [zero_mul, mul_zero] at hlim
    exact ((hlim.eventually (gt_mem_nhds (half_pos hδ))).and self_mem_nhdsWithin).exists
  -- then the tail term is eventually smaller than `δ / 2`
  have htail : Tendsto (fun T : ℝ ↦ π / 2 * ((1 + ε⁻¹) * ∫ s in Ioi T, ‖q s‖ ^ 2)) atTop
      (𝓝 (π / 2 * ((1 + ε⁻¹) * 0))) :=
    ((tendsto_integral_Ioi_zero tendsto_id).const_mul _).const_mul _
  rw [mul_zero, mul_zero] at htail
  filter_upwards [eventually_ge_atTop 0, htail.eventually (gt_mem_nhds (half_pos hδ))]
    with T hT hT'
  refine (integral_abs_log_norm_diracScatteringABoundary_sub_le hq hT hε).trans_lt ?_
  rw [mul_add]
  exact (add_lt_add hεQ hT').trans_eq (add_halves δ)

/-- For a potential square-integrable on `[0, ∞)` and `z` in the upper half-plane, the
infinite-time transmission coefficient `a_{>T}(∞, z)` of the tail `q(T + ·)` tends to `1` as
`T → ∞`. -/
theorem tendsto_diracScatteringALimit_comp_add {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun T ↦ diracScatteringALimit (fun u ↦ q (T + u)) z) atTop (𝓝 1) := by
  refine tendsto_diracScatteringALimit_of_tendsto_lpNorm ((eventually_ge_atTop 0).mono
    fun T hT ↦ hq.comp_add_left_restrict_Ici_of_nonneg hT) ?_ hz
  -- the `L²(0, ∞)` norm of the tail is `(∫_T^∞ |q|²)^{1/2}`
  have h := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_integral_Ioi_zero (f := fun s ↦ ‖q s‖ ^ 2) (μ := volume) tendsto_id)
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have htr := (measurePreserving_add_left volume T).setIntegral_preimage_emb
    (measurableEmbedding_addLeft T) (fun u ↦ ‖q u‖ ^ 2) (Ici T)
  rw [preimage_const_add_Ici, sub_self] at htr
  rw [Function.comp_apply, id, lpNorm_two_eq_sqrt_integral_norm_sq
    (hq.comp_add_left_restrict_Ici_of_nonneg hT).aestronglyMeasurable, htr,
    integral_Ici_eq_integral_Ioi]

/-- The reciprocal `a₂⁻¹` of the boundary transmission of the tail `q(T + ·)` tends to `1` in
measure for the Poisson measure `dx / (1 + x²)`, as `T → ∞`. -/
private theorem tendstoInMeasure_inv_diracScatteringABoundary_comp_add :
    TendstoInMeasure upperHalfPlanePoissonMeasure
      (fun T x ↦ (diracScatteringABoundary (fun u ↦ q (T + u)) x)⁻¹) atTop (fun _ ↦ 1) := by
  refine tendstoInMeasure_of_tendsto_integral_norm_sq ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with T hT
    have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hT
    simp only [diracScatteringABoundary_def, inv_inv]
    exact integrable_norm_upperHalfPlaneBoundaryFun_sub_sq
      (differentiableOn_inv_diracScatteringALimit hq₂)
      (norm_inv_diracScatteringALimit_le_one_of_memLp hq₂) 1
  · have hlim : Tendsto (fun T ↦ 2 * π *
        (1 - ((diracScatteringALimit (fun u ↦ q (T + u)) I)⁻¹).re)) atTop (𝓝 0) := by
      have h := ((tendsto_diracScatteringALimit_comp_add hq (z := I) (by simp)).inv₀ one_ne_zero)
      simpa using (((continuous_re.tendsto _).comp h).const_sub 1).const_mul (2 * π)
    refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with T hT
    have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hT
    simp only [diracScatteringABoundary_def, inv_inv]
    exact integral_norm_upperHalfPlaneBoundaryFun_sub_one_sq_le
      (differentiableOn_inv_diracScatteringALimit hq₂)
      (norm_inv_diracScatteringALimit_le_one_of_memLp hq₂)

/-- The boundary function `ρ₂` of the transform of the tail `q(T + ·)` tends to `0` in measure for
the Poisson measure `dx / (1 + x²)`, as `T → ∞`. -/
private theorem tendstoInMeasure_diracNonlinearFourierBoundary_comp_add :
    TendstoInMeasure upperHalfPlanePoissonMeasure
      (fun T x ↦ diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x) atTop 0 := by
  refine TendstoInMeasure.mono_ac (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_)
    upperHalfPlanePoissonMeasure_absolutelyContinuous
  have hlim : Tendsto (fun T : ℝ ↦
      ENNReal.ofReal (π * ∫ s in Ioi T, ‖q s‖ ^ 2) ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_integral_Ioi_zero (f := fun s ↦ ‖q s‖ ^ 2)
      (μ := volume) tendsto_id).const_mul π)
    rw [mul_zero, ENNReal.ofReal_zero] at h
    have h₁ := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp h
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hm := aestronglyMeasurable_diracNonlinearFourierBoundary
    (hq.comp_add_left_restrict_Ici_of_nonneg hT)
  rw [sub_zero, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp_rw [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  gcongr
  exact lintegral_eNorm_diracNonlinearFourierBoundary_comp_add_sq_le hq hT

/-- For `T ≥ 0` and almost every real `x`, with `a₂`, `ρ₂` the boundary values of the
transmission and of the transform of the tail `q(T + ·)`, one has `|ρ₂| < 1` and
`|a(T, x) / a(∞, x) - 1| (1 - |ρ₂|) ≤ |a₂⁻¹ - 1| + |ρ₂|`. -/
private theorem ae_norm_diracScatteringA_div_diracScatteringABoundary_sub_one_le {T : ℝ}
    (hT : 0 ≤ T) :
    ∀ᵐ x : ℝ, ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖ < 1 ∧
      ‖diracScatteringA q T x / diracScatteringABoundary q x - 1‖ *
          (1 - ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖) ≤
        ‖(diracScatteringABoundary (fun u ↦ q (T + u)) x)⁻¹ - 1‖ +
          ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖ := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hT
  have hI : IntegrableOn q (Icc 0 T) := hq.integrableOn_Icc_of_Ici one_le_two
  filter_upwards [ae_diracScatteringABoundary_eq_mul_one_add hq hT,
    ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq,
    ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq₂,
    ae_norm_diracNonlinearFourierBoundary_lt_one hq₂] with x hfac ha ha₂ hρ₂
  refine ⟨hρ₂, ?_⟩
  have hu := norm_exp_mul_conj_diracScatteringA_div_eq_one hI hT x
  have hρ₁ : ‖diracScatteringRho q T x‖ < 1 := norm_diracScatteringRho_lt_one hI hT (by simp)
  have ha₁ : diracScatteringA q T x ≠ 0 := diracScatteringA_ne_zero_of_im_nonneg hI hT (by simp)
  set u := exp (2 * I * (T * x)) * conj (diracScatteringA q T x) / diracScatteringA q T x
  set ρ₂ := diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x
  set ρ₁ := diracScatteringRho q T x
  set a₂ := diracScatteringABoundary (fun u ↦ q (T + u)) x
  set D := 1 + u * ρ₂ * conj ρ₁
  -- `|D - 1| = |u| |ρ₂| |ρ₁| ≤ |ρ₂|`, so `|D| ≥ 1 - |ρ₂|`
  have hD1 : ‖D - 1‖ ≤ ‖ρ₂‖ := by
    simp only [D, add_sub_cancel_left, norm_mul, hu, one_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) hρ₁.le
  have hD : 1 - ‖ρ₂‖ ≤ ‖D‖ := by
    have h := norm_sub_norm_le (1 : ℂ) D
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hD0 : D ≠ 0 := fun h ↦ ha.1 (by rw [hfac, h, mul_zero])
  -- `a(T, x) / a(∞, x) = a₂⁻¹ / D` by the concatenation law
  have hratio : diracScatteringA q T x / diracScatteringABoundary q x - 1 = (a₂⁻¹ - D) / D := by
    rw [hfac]
    field_simp [ha₂.1]
  rw [hratio, norm_div]
  calc ‖a₂⁻¹ - D‖ / ‖D‖ * (1 - ‖ρ₂‖) ≤ ‖a₂⁻¹ - D‖ / ‖D‖ * ‖D‖ := by gcongr
    _ = ‖a₂⁻¹ - D‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.2 hD0)
    _ ≤ ‖a₂⁻¹ - 1‖ + ‖D - 1‖ := by
        simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a₂⁻¹ - 1) (D - 1)
    _ ≤ _ := by linarith

/-- The ratio `a(T, ·) / a(∞, ·)` tends to `1` in measure for the Poisson measure
`dx / (1 + x²)`, as `T → ∞`. -/
private theorem tendstoInMeasure_diracScatteringA_div_diracScatteringABoundary :
    TendstoInMeasure upperHalfPlanePoissonMeasure
      (fun T x ↦ diracScatteringA q T x / diracScatteringABoundary q x) atTop (fun _ ↦ 1) := by
  have hw := tendstoInMeasure_iff_norm.1
    (tendstoInMeasure_inv_diracScatteringABoundary_comp_add hq)
  have hρ := tendstoInMeasure_iff_norm.1
    (tendstoInMeasure_diracNonlinearFourierBoundary_comp_add hq)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  -- off the sets where `|a₂⁻¹ - 1| ≥ δ` or `|ρ₂| ≥ δ`, the ratio is within `8δ/3 < ε` of `1`
  set δ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := by positivity
  have hsum := (hw δ hδ).add (hρ δ hδ)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le
    (ae_norm_diracScatteringA_div_diracScatteringABoundary_sub_one_le hq hT)] with x hx hεx
  simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hεx ⊢
  by_contra! h
  have hδ₁ : δ ≤ ε / 4 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 4 := min_le_right _ _
  have h34 : 3 / 4 ≤ 1 - ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖ := by
    linarith [h.2]
  have := mul_le_mul hεx h34 (by norm_num) (norm_nonneg _)
  linarith [hx.2, h.1, h.2]

/-- **Convergence of the transmission coefficients in measure.** For a potential
square-integrable on `[0, ∞)`, the finite-time transmission coefficients `a(T, ·)` converge on
the real line to the boundary values `a(∞, ·)` in measure as `T → ∞`, for every finite measure
`μ ≪ dx` on `ℝ`: for instance the Poisson measure `dx / (1 + x²)`, or Lebesgue measure on a
bounded interval. -/
theorem tendstoInMeasure_diracScatteringA {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) :
    TendstoInMeasure μ (fun T (x : ℝ) ↦ diracScatteringA q T x) atTop
      (diracScatteringABoundary q) := by
  refine TendstoInMeasure.mono_ac ?_
    (hμ.trans volume_absolutelyContinuous_upperHalfPlanePoissonMeasure)
  have ham : AEStronglyMeasurable (diracScatteringABoundary q) upperHalfPlanePoissonMeasure :=
    (aemeasurable_diracScatteringABoundary hq).aestronglyMeasurable.mono_ac
      upperHalfPlanePoissonMeasure_absolutelyContinuous
  have h := (tendstoInMeasure_const (diracScatteringABoundary q)).mul ham
    aestronglyMeasurable_const (tendstoInMeasure_diracScatteringA_div_diracScatteringABoundary hq)
  simp only [mul_one] at h
  refine h.congr_left fun T ↦ ?_
  filter_upwards [upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le
    (ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq)] with x hx
  exact mul_div_cancel₀ _ hx.1

/-- **Convergence of the reflection numerators in measure.** For a potential square-integrable on
`[0, ∞)`, the functions `b(T, ·)` converge on the real line to `q^* a(∞, ·)` in measure as
`T → ∞`, for every finite measure `μ ≪ dx` on `ℝ`. The limit `q^*(x) a(∞, x)` is the
nontangential boundary value `b(∞, x)` of `b(∞, ·)` at almost every `x`
(`TauCeti.ae_tendsto_nontangentialFilter_diracScatteringBLimit`). -/
theorem tendstoInMeasure_diracScatteringB {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) :
    TendstoInMeasure μ (fun T (x : ℝ) ↦ diracScatteringB q T x) atTop
      (fun x ↦ diracNonlinearFourierBoundary q x * diracScatteringABoundary q x) := by
  refine TendstoInMeasure.mono_ac ?_
    (hμ.trans volume_absolutelyContinuous_upperHalfPlanePoissonMeasure)
  have h := (tendstoInMeasure_diracScatteringRho hq upperHalfPlanePoissonMeasure_le_volume).mul
    ((aestronglyMeasurable_diracNonlinearFourierBoundary hq).mono_ac
      upperHalfPlanePoissonMeasure_absolutelyContinuous)
    ((aemeasurable_diracScatteringABoundary hq).aestronglyMeasurable.mono_ac
      upperHalfPlanePoissonMeasure_absolutelyContinuous)
    (tendstoInMeasure_diracScatteringA hq upperHalfPlanePoissonMeasure_absolutelyContinuous)
  -- for `T ≥ 0`, `ρ(T, x) a(T, x) = b(T, x)` at every real `x`
  refine h.congr_of_tendsto_measure_ne (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hI : IntegrableOn q (Icc 0 T) := hq.integrableOn_Icc_of_Ici one_le_two
  have hempty : {x : ℝ | diracScatteringRho q T x * diracScatteringA q T x ≠
      diracScatteringB q T x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun x hx ↦
      hx (diracScatteringRho_mul_diracScatteringA hI hT (by simp))
  rw [hempty, measure_empty]

end TauCeti
