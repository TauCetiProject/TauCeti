/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Concatenation.Boundary
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NonlinearFourier.Defect
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Normalized
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The non-linear Plancherel identity on the half-line and outerness

Let `q` be square-integrable on `[0, ∞)`, let `a(∞, x)` be the boundary values of its
infinite-time transmission coefficient (`TauCeti.diracScatteringABoundary`) and `q^*` the
boundary function of its non-linear Fourier transform (`TauCeti.diracNonlinearFourierBoundary`).
The non-linear Plancherel inequality `∫ log |a(∞, x)| dx ≤ (π/2) ∫₀^∞ |q|²`
(`TauCeti.integral_log_norm_diracScatteringABoundary_le`) is an equality, the boundary
defect `|a(∞, x)|² - |b(∞, x)|²` equals `1` almost everywhere, and `a(∞, ·)` is an outer function.

## Main results

* `TauCeti.integral_log_norm_diracScatteringABoundary_comp_add_le`: the Plancherel inequality
  for the tail `q(s + ·)`, `∫ log |a_{>s}(∞, x)| dx ≤ (π/2) ∫_s^∞ |q|²`.
* `TauCeti.ae_abs_log_norm_diracScatteringABoundary_sub_sub_le`: for every `ε > 0` and almost
  every `x`, the cross term of the concatenation law satisfies
  `|log |a(∞, x)| - log |a(s, x)| - log |a_{>s}(∞, x)|| ≤ ε log |a(s, x)| + ε⁻¹ log |a_{>s}(∞, x)|`.
* `TauCeti.ae_norm_diracScatteringABoundary_sq_mul_one_sub_eq_one`: for almost every `x`,
  `|a(∞, x)|² (1 - |q^*(x)|²) = 1`, that is `|a(∞, x)|² - |b(∞, x)|² = 1`, since
  `b(∞, x) = q^*(x) a(∞, x)`. Hence `-log (1 - |q^*(x)|²) = 2 log |a(∞, x)|`
  (`TauCeti.ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_eq`).
* `TauCeti.integral_log_norm_diracScatteringABoundary`: **the non-linear Plancherel identity**
  `∫_ℝ log |a(∞, x)| dx = (π/2) ∫₀^∞ |q|²`, and in terms of the non-linear Fourier transform,
  `∫_ℝ -log (1 - |q^*(x)|²) dx = π ∫₀^∞ |q|²`
  (`TauCeti.integral_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq`).
* `TauCeti.log_norm_diracScatteringALimit_eq_integral_upperHalfPlanePoissonKernel_mul`: the
  harmonic function `log |a(∞, ·)|` is the Poisson integral of its boundary values, and
  `TauCeti.eqOn_diracScatteringALimit_upperHalfPlaneOuterNormalized`: `a(∞, ·)` is the outer
  function of `log |a(∞, x)|` normalized at `i∞`.

## Implementation notes

Both results split `q` at a time `s` and use the concatenation law at the boundary
(`TauCeti.ae_diracScatteringABoundary_eq_mul_one_add`,
`TauCeti.ae_norm_diracScatteringABoundary_sq_mul_one_sub_eq`). For the defect, the boundary
defect `D` of `q` is that of the tail, so `log D ≤ 2 log |a_{>s}(∞, ·)|` almost everywhere and
`∫ log D ≤ π ∫_s^∞ |q|² → 0`; as `D ≥ 1`, this forces `D = 1`.

For the identity, write `a(∞, x) = a₂ a₁ (1 + w)` with `a₁ = a(s, x)`, `a₂` the boundary value of
the tail and `|w| = |ρ₁| |ρ₂| < 1`. Then `|log |1 + w|| ≤ -log (1 - |ρ₁| |ρ₂|)`, and for every
`ε > 0` the weighted arithmetic-geometric mean bound `Real.neg_log_one_sub_mul_le` together with
`-log (1 - |ρ₁|²) = 2 log |a₁|` and `-log (1 - |ρ₂|²) ≤ 2 log |a₂|` gives
`|log |1 + w|| ≤ ε log |a₁| + ε⁻¹ log |a₂|`, hence
`log |a(∞, x)| ≥ (1 - ε) log |a₁| + (1 - ε⁻¹) log |a₂|`. Integrating with the finite Plancherel
identity for `a₁` and the tail inequality for `a₂`, then letting `s → ∞` and `ε → 0`, gives
`∫ log |a(∞, x)| dx ≥ (π/2) ∫₀^∞ |q|²`.

Outerness follows: `log |a(∞, ·)|` is the Poisson integral of a finite measure `ν` of mass
`(π/2) ∫₀^∞ |q|²` whose density with respect to Lebesgue measure is `log |a(∞, x)|`
(`TauCeti.exists_log_norm_diracScatteringALimit_eq_upperHalfPlanePoissonIntegral`). By the
identity the measure `log |a(∞, x)| dx ≤ ν` has the same total mass as `ν`, so the two agree.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
* S. A. Denisov, *Continuous analogs of polynomials orthogonal on the unit circle and Krein
  systems*, Int. Math. Res. Surv. IMRS (2006), Art. ID 54517, Theorem 11.1: the corresponding
  identity for Krein systems.
-/

public section

open Complex MeasureTheory Set Filter
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate Real Topology

namespace TauCeti

variable {q : ℝ → ℂ}

variable (hq : MemLp q 2 (volume.restrict (Ici 0)))
include hq

/-- **The Plancherel inequality for a tail.** For a potential square-integrable on `[0, ∞)` and
`s ≥ 0`, the tail `q(s + ·)` satisfies `∫ log |a_{>s}(∞, x)| dx ≤ (π/2) ∫_s^∞ |q|²`. -/
theorem integral_log_norm_diracScatteringABoundary_comp_add_le {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.log ‖diracScatteringABoundary (fun u ↦ q (s + u)) x‖ ≤
      π / 2 * ∫ u in Ioi s, ‖q u‖ ^ 2 := by
  have h := integral_log_norm_diracScatteringABoundary_le
    (hq.comp_add_left_restrict_Ici_of_nonneg hs)
  have htr := (measurePreserving_add_left volume s).setIntegral_preimage_emb
    (measurableEmbedding_addLeft s) (fun u ↦ ‖q u‖ ^ 2) (Ioi s)
  rw [preimage_const_add_Ioi, sub_self] at htr
  rwa [htr] at h

/-- For a square-integrable potential, the logarithm of the boundary defect
`D = |a(∞, x)|² (1 - |q^*(x)|²)` satisfies `0 ≤ log D ≤ 2 log |a(∞, x)|` almost everywhere. -/
private theorem ae_log_norm_sq_mul_one_sub_le :
    ∀ᵐ x : ℝ, 0 ≤ Real.log (‖diracScatteringABoundary q x‖ ^ 2 *
        (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2)) ∧
      Real.log (‖diracScatteringABoundary q x‖ ^ 2 *
        (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2)) ≤
        2 * Real.log ‖diracScatteringABoundary q x‖ := by
  filter_upwards [ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub hq] with x hx
  refine ⟨Real.log_nonneg hx, ?_⟩
  have h2 : Real.log (‖diracScatteringABoundary q x‖ ^ 2) =
      2 * Real.log ‖diracScatteringABoundary q x‖ := by
    rw [Real.log_pow]
    norm_num
  rw [← h2]
  refine Real.log_le_log (zero_lt_one.trans_le hx) (mul_le_of_le_one_right (sq_nonneg _) ?_)
  linarith [sq_nonneg ‖diracNonlinearFourierBoundary q x‖]

/-- **The boundary defect is one.** For a potential square-integrable on `[0, ∞)` and almost
every real `x`, `|a(∞, x)|² (1 - |q^*(x)|²) = 1`. Since `b(∞, x) = q^*(x) a(∞, x)`
(`TauCeti.ae_tendsto_nontangentialFilter_diracScatteringBLimit`), this is the identity
`|a(∞, x)|² - |b(∞, x)|² = 1`. -/
theorem ae_norm_diracScatteringABoundary_sq_mul_one_sub_eq_one :
    ∀ᵐ x : ℝ, ‖diracScatteringABoundary q x‖ ^ 2 *
      (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) = 1 := by
  set D : ℝ → ℝ := fun x ↦ ‖diracScatteringABoundary q x‖ ^ 2 *
    (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2)
  have hbd := ae_log_norm_sq_mul_one_sub_le hq
  have hnn : 0 ≤ᵐ[volume] fun x ↦ Real.log (D x) := hbd.mono fun _ hx ↦ hx.1
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.log (D x)) :=
    (Real.measurable_log.comp_aemeasurable
      (((aemeasurable_diracScatteringABoundary hq).norm.pow_const 2).mul
        (aemeasurable_const.sub
          ((aestronglyMeasurable_diracNonlinearFourierBoundary hq).aemeasurable.norm.pow_const
            2)))).aestronglyMeasurable
  have hint : Integrable fun x ↦ Real.log (D x) :=
    ((integrable_log_norm_diracScatteringABoundary hq).const_mul 2).mono' hmeas
      (hbd.mono fun x hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  -- `D` is the defect of every tail, so `∫ log D` is at most `π ∫_s^∞ |q|²` for every `s ≥ 0`
  have htail (s : ℝ) (hs : 0 ≤ s) : ∫ x, Real.log (D x) ≤ π * ∫ u in Ioi s, ‖q u‖ ^ 2 := by
    have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hs
    calc ∫ x, Real.log (D x)
        ≤ ∫ x, 2 * Real.log ‖diracScatteringABoundary (fun u ↦ q (s + u)) x‖ := by
          refine integral_mono_of_nonneg hnn
            ((integrable_log_norm_diracScatteringABoundary hq₂).const_mul 2) ?_
          filter_upwards [ae_norm_diracScatteringABoundary_sq_mul_one_sub_eq hq hs,
            ae_log_norm_sq_mul_one_sub_le hq₂] with x hx hx₂
          simp only [D, hx]
          exact hx₂.2
      _ = 2 * ∫ x, Real.log ‖diracScatteringABoundary (fun u ↦ q (s + u)) x‖ :=
          integral_const_mul _ _
      _ ≤ 2 * (π / 2 * ∫ u in Ioi s, ‖q u‖ ^ 2) := by
          gcongr
          exact integral_log_norm_diracScatteringABoundary_comp_add_le hq hs
      _ = π * ∫ u in Ioi s, ‖q u‖ ^ 2 := by ring
  have hle : ∫ x, Real.log (D x) ≤ 0 := by
    have hlim : Tendsto (fun s : ℝ ↦ π * ∫ u in Ioi s, ‖q u‖ ^ 2) atTop (𝓝 (π * 0)) :=
      (tendsto_integral_Ioi_zero tendsto_id).const_mul π
    rw [mul_zero] at hlim
    exact ge_of_tendsto hlim ((eventually_ge_atTop 0).mono htail)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1
    (le_antisymm hle (integral_nonneg_of_ae hnn))
  filter_upwards [hzero, ae_one_le_norm_diracScatteringABoundary_sq_mul_one_sub hq] with x hx h1
  have hx' : Real.log (D x) = 0 := hx
  have hexp := Real.exp_log (zero_lt_one.trans_le h1 : 0 < D x)
  rw [hx', Real.exp_zero] at hexp
  exact hexp.symm

/-- For a potential square-integrable on `[0, ∞)` and almost every real `x`,
`-log (1 - |q^*(x)|²) = 2 log |a(∞, x)|`. -/
theorem ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_eq :
    ∀ᵐ x : ℝ, -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) =
      2 * Real.log ‖diracScatteringABoundary q x‖ := by
  filter_upwards [ae_norm_diracScatteringABoundary_sq_mul_one_sub_eq_one hq,
    ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq] with x hx ha
  have hD : 0 < 1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2 := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖diracScatteringABoundary q x‖)
      (not_lt.1 h)]
  have hA : 0 < ‖diracScatteringABoundary q x‖ ^ 2 := by
    have := norm_pos_iff.2 ha.1
    positivity
  have hlog := congrArg Real.log hx
  rw [Real.log_one, Real.log_mul hA.ne' hD.ne', Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **The cross term of the concatenation law.** For a square-integrable potential, a time
`s ≥ 0` and `ε > 0`, almost every real `x` satisfies
`|log |a(∞, x)| - log |a(s, x)| - log |a_{>s}(∞, x)|| ≤ ε log |a(s, x)| + ε⁻¹ log |a_{>s}(∞, x)|`,
where `a_{>s}` is the boundary transmission of the tail `q(s + ·)`. -/
theorem ae_abs_log_norm_diracScatteringABoundary_sub_sub_le {s ε : ℝ} (hs : 0 ≤ s)
    (hε : 0 < ε) :
    ∀ᵐ x : ℝ, |Real.log ‖diracScatteringABoundary q x‖ - Real.log ‖diracScatteringA q s x‖ -
        Real.log ‖diracScatteringABoundary (fun u ↦ q (s + u)) x‖| ≤
      ε * Real.log ‖diracScatteringA q s x‖ +
        ε⁻¹ * Real.log ‖diracScatteringABoundary (fun u ↦ q (s + u)) x‖ := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hs
  have hI : IntegrableOn q (Icc 0 s) := hq.integrableOn_Icc_of_Ici one_le_two
  filter_upwards [ae_diracScatteringABoundary_eq_mul_one_add hq hs,
    ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq₂,
    ae_norm_diracNonlinearFourierBoundary_lt_one hq₂,
    ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le hq₂] with x hfac ha₂ hρ₂ hL₂
  have hA₀ := diracScatteringA_ne_zero_of_im_nonneg hI hs (z := x) (by simp)
  have hu := norm_exp_mul_conj_diracScatteringA_div_eq_one hI hs x
  set a₁ := diracScatteringA q s x
  set a₂ := diracScatteringABoundary (fun u ↦ q (s + u)) x
  set u := exp (2 * I * (s * x)) * conj a₁ / a₁
  set ρ₂ := diracNonlinearFourierBoundary (fun u ↦ q (s + u)) x
  set ρ₁ := diracScatteringRho q s x
  -- `|ρ₁| < 1` and `-log (1 - |ρ₁|²) = 2 log |a₁|`
  have hρ₁ : ‖ρ₁‖ < 1 := norm_diracScatteringRho_lt_one hI hs (by simp)
  have hL₁ : -Real.log (1 - ‖ρ₁‖ ^ 2) = 2 * Real.log ‖a₁‖ := by
    rw [show ρ₁ = _ from diracScatteringRho_def q s x,
      log_one_sub_norm_diracScatteringB_div_A_sq hI hs x]
    ring
  -- the cross term `w = u ρ₂ conj ρ₁` has `|w| = |ρ₁| |ρ₂| < 1`
  have hw : ‖u * ρ₂ * conj ρ₁‖ = ‖ρ₁‖ * ‖ρ₂‖ := by
    rw [norm_mul, norm_mul, hu, one_mul, RCLike.norm_conj, mul_comm]
  have hw1 : ‖ρ₁‖ * ‖ρ₂‖ < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hρ₂.le).trans_lt hρ₁
  have h1w : 0 < 1 - ‖ρ₁‖ * ‖ρ₂‖ := sub_pos.2 hw1
  have hnorm1w : 1 - ‖ρ₁‖ * ‖ρ₂‖ ≤ ‖1 + u * ρ₂ * conj ρ₁‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(u * ρ₂ * conj ρ₁))
    rwa [norm_one, norm_neg, hw, sub_neg_eq_add] at this
  -- `|log |1 + w|| ≤ -log (1 - |ρ₁| |ρ₂|)`
  have hlog1w := abs_log_norm_one_add_le (w := u * ρ₂ * conj ρ₁) (by rwa [hw])
  rw [hw, abs_le] at hlog1w
  -- the weighted arithmetic-geometric mean bound on the cross term
  have hamgm := Real.neg_log_one_sub_mul_le (x := ‖ρ₁‖) (y := ‖ρ₂‖)
    (by rwa [abs_norm]) (by rwa [abs_norm]) hε
  have hL₂' : ε⁻¹ * -Real.log (1 - ‖ρ₂‖ ^ 2) ≤ ε⁻¹ * (2 * Real.log ‖a₂‖) :=
    mul_le_mul_of_nonneg_left hL₂.2 (inv_pos.2 hε).le
  have hsplit : Real.log ‖diracScatteringABoundary q x‖ =
      Real.log ‖a₂‖ + Real.log ‖a₁‖ + Real.log ‖1 + u * ρ₂ * conj ρ₁‖ := by
    rw [hfac, norm_mul, norm_mul,
      Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 ha₂.1) (norm_ne_zero_iff.2 hA₀))
        (h1w.trans_le hnorm1w).ne',
      Real.log_mul (norm_ne_zero_iff.2 ha₂.1) (norm_ne_zero_iff.2 hA₀)]
  rw [hL₁] at hamgm
  rw [hsplit, abs_le]
  constructor <;> linarith [hlog1w.1, hlog1w.2]

/-- **The non-linear Plancherel identity.** For a potential square-integrable on `[0, ∞)`,
`∫_ℝ log |a(∞, x)| dx = (π/2) ∫₀^∞ |q|²`. -/
theorem integral_log_norm_diracScatteringABoundary :
    ∫ x, Real.log ‖diracScatteringABoundary q x‖ = π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2 := by
  refine le_antisymm (integral_log_norm_diracScatteringABoundary_le hq) ?_
  set J := ∫ x, Real.log ‖diracScatteringABoundary q x‖
  -- for `s ≥ 0` and `0 < ε ≤ 1`, integrate the pointwise lower bound
  have hlower (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
      (1 - ε) * (π / 2 * ∫ r in (0 : ℝ)..s, ‖q r‖ ^ 2) +
        (1 - ε⁻¹) * (π / 2 * ∫ u in Ioi s, ‖q u‖ ^ 2) ≤ J := by
    have hqs : MemLp q 2 (volume.restrict (Icc 0 s)) :=
      hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
    have hint₁ := integrable_log_norm_diracScatteringA hqs hs
    have hint₂ := integrable_log_norm_diracScatteringABoundary
      (hq.comp_add_left_restrict_Ici_of_nonneg hs)
    have hmono := integral_mono_ae ((hint₁.const_mul (1 - ε)).add (hint₂.const_mul (1 - ε⁻¹)))
      (integrable_log_norm_diracScatteringABoundary hq)
      ((ae_abs_log_norm_diracScatteringABoundary_sub_sub_le hq hs hε).mono fun x hx ↦ by
        simp only [Pi.add_apply]
        linarith [(abs_le.1 hx).1])
    rw [integral_add' (hint₁.const_mul _) (hint₂.const_mul _), integral_const_mul,
      integral_const_mul, integral_log_norm_diracScatteringA hqs hs] at hmono
    have hε' : 1 - ε⁻¹ ≤ 0 := sub_nonpos.2 (one_le_inv₀ hε |>.2 hε₁)
    have htail := integral_log_norm_diracScatteringABoundary_comp_add_le hq hs
    nlinarith
  -- let `s → ∞`, then `ε → 0`
  have hE := intervalIntegral_tendsto_integral_Ioi 0
    (IntegrableOn.mono_set (hq.integrable_norm_pow two_ne_zero) Ioi_subset_Ici_self) tendsto_id
  have hT : Tendsto (fun s : ℝ ↦ ∫ u in Ioi s, ‖q u‖ ^ 2) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hbound (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
      (1 - ε) * (π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2) ≤ J := by
    have hlim := ((hE.const_mul (π / 2)).const_mul (1 - ε)).add
      ((hT.const_mul (π / 2)).const_mul (1 - ε⁻¹))
    rw [mul_zero, mul_zero, add_zero] at hlim
    exact le_of_tendsto hlim ((eventually_ge_atTop 0).mono (hlower ε hε hε₁))
  have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε) * (π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2))
      (𝓝[>] 0) (𝓝 ((1 - 0) * (π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2))) :=
    ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  rw [sub_zero, one_mul] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
  exact hbound ε hε.1 hε.2

/-- **The non-linear Plancherel identity for the non-linear Fourier transform.** For a potential
square-integrable on `[0, ∞)`, `∫_ℝ -log (1 - |q^*(x)|²) dx = π ∫₀^∞ |q|²`. -/
theorem integral_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq :
    ∫ x, -Real.log (1 - ‖diracNonlinearFourierBoundary q x‖ ^ 2) =
      π * ∫ s in Ioi 0, ‖q s‖ ^ 2 := by
  rw [integral_congr_ae (ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_eq hq),
    integral_const_mul, integral_log_norm_diracScatteringABoundary hq]
  ring

/-- **The Poisson representation of `log |a(∞, ·)|` has no singular part.** For a potential
square-integrable on `[0, ∞)` and `z` in the open upper half-plane,
`log |a(∞, z)| = ∫ P(z, x) log |a(∞, x)| dx`. -/
theorem log_norm_diracScatteringALimit_eq_integral_upperHalfPlanePoissonKernel_mul {z : ℂ}
    (hz : 0 < z.im) :
    Real.log ‖diracScatteringALimit q z‖ =
      ∫ x : ℝ, upperHalfPlanePoissonKernel z x * Real.log ‖diracScatteringABoundary q x‖ := by
  obtain ⟨ν, -, hmass, hrep, hae⟩ :=
    exists_log_norm_diracScatteringALimit_eq_upperHalfPlanePoissonIntegral hq
  have : IsFiniteMeasure ν := ⟨hmass ▸ ENNReal.ofReal_lt_top⟩
  have hint := integrable_log_norm_diracScatteringABoundary hq
  have hnn : 0 ≤ᵐ[volume] fun x ↦ Real.log ‖diracScatteringABoundary q x‖ := by
    filter_upwards [hae] with x hx
    rw [hx]
    exact ENNReal.toReal_nonneg
  -- the absolutely continuous part of `ν` carries its whole mass, by the Plancherel identity
  have hac : volume.withDensity (ν.rnDeriv volume) univ = ν univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass,
      ← integral_log_norm_diracScatteringABoundary hq, ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine lintegral_congr_ae ?_
    filter_upwards [hae, Measure.rnDeriv_lt_top ν volume] with x hx hlt
    rw [hx, ENNReal.ofReal_toReal hlt.ne]
  have hle := Measure.withDensity_rnDeriv_le ν volume
  have := isFiniteMeasure_of_le ν hle
  rw [hrep z hz, upperHalfPlanePoissonIntegral_def, ← Measure.eq_of_le_of_measure_univ_eq hle hac,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν volume)
      (Measure.rnDeriv_lt_top ν volume)]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx, smul_eq_mul, mul_comm]

/-- **Outerness of `a(∞, ·)`.** For a potential square-integrable on `[0, ∞)`, the infinite-time
transmission coefficient agrees on the open upper half-plane with the outer function of its
boundary logarithmic modulus `log |a(∞, x)|`, normalized to tend to one at `i∞`. -/
theorem eqOn_diracScatteringALimit_upperHalfPlaneOuterNormalized :
    EqOn (diracScatteringALimit q)
      (upperHalfPlaneOuterNormalized fun x ↦ Real.log ‖diracScatteringABoundary q x‖)
      upperHalfPlaneSet := by
  refine eqOn_upperHalfPlaneOuterNormalized_of_log
    (integrable_log_norm_diracScatteringABoundary hq) (differentiableOn_diracScatteringALimit hq)
    (fun z _ ↦ diracScatteringALimit_ne_zero q z)
    (fun _ hz ↦ log_norm_diracScatteringALimit_eq_integral_upperHalfPlanePoissonKernel_mul hq hz)
    (l := (atTop : Filter ℝ)) (z := fun y : ℝ ↦ (y : ℂ) * I) ?_ ?_
  · simp only [mul_I_im, ofReal_re]
    exact tendsto_id
  · refine tendsto_diracScatteringALimit_of_tendsto_im hq ?_
    simp only [mul_I_im, ofReal_re]
    exact tendsto_id

end TauCeti
