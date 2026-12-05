/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.LaplaceTransform.Watson
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.Exp.Damped

/-!
# The logarithmic variant of Watson's lemma

Under the hypotheses of Watson's lemma `Asymptotics.hasAsymptoticExpansion_laplace`, the Laplace
integral with a logarithmic factor has the generalized asymptotic expansion (DLMF 2.3.9)

`∫₀^∞ e^{-xt} q(t) log t dt ∼ ∑ (Γ′(α_s) - Γ(α_s) log x) c_s x^{-α_s}`   as `x → +∞`,

with respect to the scale `x^{-Re α_s} log x`: for every `N` the remainder after `N` terms is
`O(x^{-Re α_N} log x)` (`Asymptotics.isBigO_integral_cexp_neg_mul_mul_log_sub_sum`). The terms
are the logarithmic Gamma moments `∫₀^∞ t^{s-1} log t e^{-xt} dt = (Γ′(s) - Γ(s) log x) x^{-s}`
(`Complex.integral_cpow_mul_log_mul_exp_neg_mul_Ioi`), the derivative in `s` of the Gamma integral.
The remainder is bounded by `TauCeti.isBigO_integral_exp_neg_mul_smul_log_smul`: if
`G(t) = O(t^{a-1})` as `t → 0+`, then `∫₀^∞ e^{-xt} log t G(t) dt = O(x^{-a} log x)`.

The statements and the term computation follow
`DLMFMathlib/Analysis/Asymptotics/WatsonLog.lean` of the project
[lean-DLMF](https://github.com/bjbraams/lean-DLMF) (`integral_exp_neg_mul_rpow_sub_one_mul_log`,
`isBigO_integral_exp_mul_log_sub_sum`). That file has real exponents, assumes the logarithmically
weighted integrability and strictly increasing exponents, and absorbs the logarithm into one more
term of the expansion. Here the exponents are complex, the hypotheses are those of Watson's lemma
with `Re α_s > 0` required only for `s < N`, and the remainder is bounded directly.

## Main results

* `Complex.integral_cpow_mul_log_mul_exp_neg_mul_Ioi`: the logarithmic Gamma moment.
* `TauCeti.integral_exp_neg_mul_rpow_mul_abs_log_le`: a bound for the absolute logarithmic moment.
* `TauCeti.norm_setIntegral_Ioc_exp_neg_mul_smul_log_smul_le`: the part near `0` of a
  logarithmically weighted Laplace integral.
* `TauCeti.norm_integral_exp_neg_mul_smul_log_smul_le`: an explicit bound, split at `δ`.
* `TauCeti.isBigO_integral_exp_neg_mul_smul_log_smul`: the logarithmic remainder bound.
* `TauCeti.integrableOn_exp_neg_mul_smul_log_smul`: integrability of the logarithmically weighted
  integrand.
* `Asymptotics.isBigO_integral_cexp_neg_mul_mul_log_sub_sum`: Watson's lemma with a logarithmic
  factor (DLMF 2.3.9).

## References

* DLMF §2.3(ii), <https://dlmf.nist.gov/2.3.ii>, equation 2.3.9.
-/

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology

namespace Complex

/-- The logarithmic Gamma moment: for `Re s > 0` and `x > 0`,
`∫₀^∞ t^{s-1} log t e^{-xt} dt = (Γ′(s) - Γ(s) log x) x^{-s}`. -/
theorem integral_cpow_mul_log_mul_exp_neg_mul_Ioi {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Real.log t * exp (-(x * t)) =
      (deriv Gamma s - Gamma s * Real.log x) * (x : ℂ) ^ (-s) := by
  have hs' : -1 < (s - 1).re := by simp only [sub_re, one_re]; linarith
  have hL : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Real.log t * exp (-t)) (Ioi 0) :=
    (integrableOn_cpow_mul_log_pow_mul_exp_neg_mul_Ioi hs' (w := 1) (by simp) 1).congr_fun
      (fun t ht => by simp [ofReal_log (le_of_lt ht)]) measurableSet_Ioi
  have hE : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * exp (-t)) (Ioi 0) := by
    simpa using integrableOn_cpow_mul_exp_neg_mul_Ioi hs (w := 1) (by simp)
  have hd : deriv Gamma s = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Real.log t * exp (-t) := by
    rw [(hasDerivAt_Gamma_of_re_pos hs).deriv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    push_cast
    ring
  have hG : Gamma s = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-t) := by
    simpa using (integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs (z := 1) (by simp)).symm
  -- the substitution `u = xt`
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ => (u : ℂ) ^ (s - 1) * (Real.log u - Real.log x) * exp (-u)) 0 hx
  rw [mul_zero] at hsub
  have hf : ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * (Real.log u - Real.log x) * exp (-u) =
      deriv Gamma s - Gamma s * Real.log x := by
    simp_rw [mul_sub, sub_mul]
    rw [integral_sub hL (by simpa only [mul_right_comm] using hE.mul_const (Real.log x : ℂ)),
      hd, hG, ← integral_mul_const]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  rw [hf] at hsub
  have hlhs : ∫ t in Ioi (0 : ℝ), ((x * t : ℝ) : ℂ) ^ (s - 1) * (Real.log (x * t) - Real.log x) *
      exp (-((x * t : ℝ) : ℂ)) = (x : ℂ) ^ (s - 1) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Real.log t * exp (-(x * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [ofReal_mul, ofReal_mul_cpow hx.le, Real.log_mul hx.ne' ht.ne']
    push_cast
    ring
  rw [hlhs] at hsub
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hxs : (x : ℂ) ^ (-s) * (x : ℂ) ^ (s - 1) * x = 1 := by
    rw [← cpow_add _ _ hx₀, show -s + (s - 1) = -1 by ring, cpow_neg_one, inv_mul_cancel₀ hx₀]
  calc _ = (x : ℂ) ^ (-s) * x * ((x : ℂ) ^ (s - 1) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Real.log t * exp (-(x * t))) := by
          linear_combination (-(∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Real.log t *
            exp (-(x * t)))) * hxs
    _ = _ := by
      rw [hsub, real_smul, ofReal_inv]
      field_simp

end Complex

namespace TauCeti

/-- The absolute logarithmic Gamma moment: for `s > 0` and `x > 0`,
`∫₀^∞ e^{-xt} t^{s-1} |log t| dt ≤ x^{-s} (M + Γ(s) |log x|)` with
`M = ∫₀^∞ e^{-u} u^{s-1} |log u| du`. -/
theorem integral_exp_neg_mul_rpow_mul_abs_log_le {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (s - 1) * |Real.log t| ≤
      x ^ (-s) * ((∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (s - 1) * |Real.log u|) +
        Real.Gamma s * |Real.log x|) := by
  have hM : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (s - 1) * |Real.log u|) (Ioi 0) := by
    refine (Real.integrableOn_abs_log_pow_mul_rpow_mul_exp_neg_mul_Ioi (s := s - 1) (b := 1)
      (by linarith) one_pos 1).congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [pow_one, neg_mul, one_mul]
    ring
  have hΓ := (Real.GammaIntegral_convergent hs).mul_const |Real.log x|
  -- the substitution `u = xt`
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u) * u ^ (s - 1) * |Real.log u - Real.log x|) 0 hx
  rw [mul_zero, smul_eq_mul] at hsub
  have hlhs : ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * (x * t) ^ (s - 1) *
      |Real.log (x * t) - Real.log x| =
      x ^ (s - 1) * ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (s - 1) * |Real.log t| := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [Real.mul_rpow hx.le ht.le, Real.log_mul hx.ne' ht.ne', add_sub_cancel_left, neg_mul]
    ring
  rw [hlhs] at hsub
  have hg : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (s - 1) * |Real.log u - Real.log x| ≤
      (∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (s - 1) * |Real.log u|) +
        Real.Gamma s * |Real.log x| := by
    rw [Real.Gamma_eq_integral hs, ← integral_mul_const, ← integral_add hM hΓ]
    refine setIntegral_mono_on ((hM.add hΓ).mono' (by fun_prop) ?_) (hM.add hΓ)
      measurableSet_Ioi fun u (hu : 0 < u) => ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have h0 : 0 ≤ Real.exp (-u) * u ^ (s - 1) := by positivity
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) h0
    · have h0 : 0 ≤ Real.exp (-u) * u ^ (s - 1) := by positivity
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) h0
  have hxs : x ^ (-s) * (x ^ (s - 1) * x) = 1 := by
    rw [← Real.rpow_add_one hx.ne', ← Real.rpow_add hx, show -s + (s - 1 + 1) = 0 by ring,
      Real.rpow_zero]
  calc _ = x ^ (-s) * (x * (x ^ (s - 1) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (s - 1) * |Real.log t|)) := by
          linear_combination (-(∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (s - 1) *
            |Real.log t|)) * hxs
    _ ≤ _ := by
      rw [hsub, mul_inv_cancel_left₀ hx.ne']
      exact mul_le_mul_of_nonneg_left hg (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The part near `0` of a logarithmically weighted Laplace integral: if `‖G t‖ ≤ K t^{a-1}` on
`(0, δ]` with `a > 0` and `K ≥ 0`, then for `x > 0`,
`‖∫₀^δ e^{-xt} log t G(t) dt‖ ≤ K x^{-a} (M + Γ(a) |log x|)` with
`M = ∫₀^∞ e^{-u} u^{a-1} |log u| du`. -/
theorem norm_setIntegral_Ioc_exp_neg_mul_smul_log_smul_le {G : ℝ → E} {a x δ K : ℝ} (ha : 0 < a)
    (hx : 0 < x) (hK : 0 ≤ K) (hG : ∀ t ∈ Ioc 0 δ, ‖G t‖ ≤ K * t ^ (a - 1)) :
    ‖∫ t in Ioc 0 δ, Real.exp (-x * t) • (Real.log t • G t)‖ ≤
      K * (x ^ (-a) * ((∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1) * |Real.log u|) +
        Real.Gamma a * |Real.log x|)) := by
  have hA : IntegrableOn (fun t : ℝ => Real.exp (-x * t) * t ^ (a - 1) * |Real.log t|) (Ioi 0) :=
    (Real.integrableOn_abs_log_pow_mul_rpow_mul_exp_neg_mul_Ioi (s := a - 1) (by linarith) hx
      1).congr_fun (fun t _ => by ring) measurableSet_Ioi
  calc _ ≤ ∫ t in Ioc 0 δ, K * (Real.exp (-x * t) * t ^ (a - 1) * |Real.log t|) := by
        refine norm_integral_le_of_norm_le ((hA.mono_set Ioc_subset_Ioi_self).const_mul K) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
        calc Real.exp (-x * t) * (|Real.log t| * ‖G t‖)
            ≤ Real.exp (-x * t) * (|Real.log t| * (K * t ^ (a - 1))) := by
              gcongr
              exact hG t ht
          _ = _ := by ring
    _ ≤ ∫ t in Ioi 0, K * (Real.exp (-x * t) * t ^ (a - 1) * |Real.log t|) := by
        refine setIntegral_mono_set (hA.const_mul K) ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        positivity
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_exp_neg_mul_rpow_mul_abs_log_le ha hx) hK

/-- A bound for a logarithmically weighted Laplace integral, split at `δ ≥ 0`: if `a > 0`,
`‖G t‖ ≤ K t^{a-1}` on `(0, δ]` with `K ≥ 0`, `t ↦ e^{-σt} log t G(t)` is integrable on `(0, ∞)`
and `0 < x`, `σ ≤ x`, then `‖∫₀^∞ e^{-xt} log t G(t) dt‖` is at most
`K x^{-a} (M + Γ(a) |log x|) + e^{-(x-σ)δ} ∫_δ^∞ ‖e^{-σt} log t G(t)‖ dt` with
`M = ∫₀^∞ e^{-u} u^{a-1} |log u| du`. -/
theorem norm_integral_exp_neg_mul_smul_log_smul_le {G : ℝ → E} {a σ x δ K : ℝ} (ha : 0 < a)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hG : ∀ t ∈ Ioc 0 δ, ‖G t‖ ≤ K * t ^ (a - 1))
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • (Real.log t • G t)) (Ioi 0))
    (hx : 0 < x) (hxσ : σ ≤ x) :
    ‖∫ t in Ioi (0 : ℝ), Real.exp (-x * t) • (Real.log t • G t)‖ ≤
      K * (x ^ (-a) * ((∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1) * |Real.log u|) +
        Real.Gamma a * |Real.log x|)) + Real.exp (-(x - σ) * δ) *
          ∫ t in Ioi δ, ‖Real.exp (-σ * t) • (Real.log t • G t)‖ := by
  have hI : IntegrableOn (fun t => Real.exp (-x * t) • (Real.log t • G t)) (Ioi 0) :=
    integrable_exp_neg_mul_smul_of_le hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => le_of_lt ht) hxσ
  rw [← intervalIntegral.integral_interval_add_Ioi hI (hI.mono_set (Ioi_subset_Ioi hδ)),
    intervalIntegral.integral_of_le hδ]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_setIntegral_Ioc_exp_neg_mul_smul_log_smul_le ha hx hK hG)
    (norm_setIntegral_Ioi_exp_neg_mul_smul_le (hint.mono_set (Ioi_subset_Ioi hδ)) hxσ))

/-- **The logarithmic remainder bound.** If `G(t) = O(t^{a-1})` as `t → 0+`, then
`∫₀^∞ e^{-xt} log t G(t) dt = O(x^{-a} log x)` as `x → +∞`. If `t ↦ e^{-xt} log t G(t)` is
integrable on `(0, ∞)` for no `x`, every integral is `0` and the bound holds trivially. -/
theorem isBigO_integral_exp_neg_mul_smul_log_smul {G : ℝ → E} {a : ℝ}
    (hG : G =O[𝓝[>] 0] fun t => t ^ (a - 1)) :
    (fun x : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) • (Real.log t • G t)) =O[atTop]
      fun x => x ^ (-a) * Real.log x := by
  by_cases hex : ∃ σ, IntegrableOn (fun t => Real.exp (-σ * t) • (Real.log t • G t)) (Ioi 0)
  swap
  · simp only [not_exists] at hex
    simp only [integral_undef (hex _), isBigO_zero]
  obtain ⟨σ, hint⟩ := hex
  set A := ∫ t in Ioi (0 : ℝ), ‖Real.exp (-σ * t) • (Real.log t • G t)‖
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hlog : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  rcases le_or_gt a 0 with ha | ha
  · -- for `a ≤ 0` the integral is at most `A ≤ A x^{-a} log x`
    refine IsBigO.of_bound A ?_
    filter_upwards [eventually_ge_atTop σ, eventually_ge_atTop 1, hlog] with x hxσ hx1 hl
    have h := norm_setIntegral_Ioi_exp_neg_mul_smul_le hint hxσ
    rw [mul_zero, Real.exp_zero, one_mul] at h
    rw [Real.norm_of_nonneg (by positivity)]
    exact h.trans (le_mul_of_one_le_right hA0
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (neg_nonneg.mpr ha)) hl))
  -- for `a > 0`: the bound `‖G t‖ ≤ K t^{a-1}` on `(0, δ]`, and `e^{-δx} ≤ x^{-a}` eventually
  obtain ⟨K, hK0, hK⟩ := hG.exists_pos
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hK.bound
  have hδ0 : 0 < δ := hδ0
  have hGb (t : ℝ) (ht : t ∈ Ioc 0 δ) : ‖G t‖ ≤ K * t ^ (a - 1) := by
    simpa [abs_of_nonneg (Real.rpow_nonneg ht.1.le _)] using hδ ht
  set M := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1) * |Real.log u|
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) => by positivity
  have hexp := (isLittleO_exp_neg_mul_rpow_atTop hδ0 (-a)).bound one_pos
  refine IsBigO.of_bound (K * (M + Real.Gamma a) + Real.exp (σ * δ) * A) ?_
  filter_upwards [hexp, eventually_ge_atTop σ, eventually_gt_atTop 0, hlog] with x hxe hxσ hx0 hl
  have hxa : 0 ≤ x ^ (-a) := Real.rpow_nonneg hx0.le _
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hxa] at hxe
  rw [Real.norm_of_nonneg (mul_nonneg hxa (by linarith)), add_mul]
  refine (norm_integral_exp_neg_mul_smul_log_smul_le ha hδ0.le hK0.le hGb hint hx0 hxσ).trans
    (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by linarith : 0 ≤ Real.log x)]
    calc K * (x ^ (-a) * (M + Real.Gamma a * Real.log x))
        ≤ K * (x ^ (-a) * ((M + Real.Gamma a) * Real.log x)) := by
          gcongr
          nlinarith
      _ = _ := by ring
  -- the tail: `e^{-(x-σ)δ} = e^{σδ} e^{-δx}` and `∫_δ^∞ ≤ A`
  have hAle : ∫ t in Ioi δ, ‖Real.exp (-σ * t) • (Real.log t • G t)‖ ≤ A :=
    setIntegral_mono_set hint.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioi_subset_Ioi hδ0.le))
  rw [show -(x - σ) * δ = σ * δ + -δ * x by ring, Real.exp_add]
  calc _ ≤ Real.exp (σ * δ) * (x ^ (-a) * Real.log x) * A := by
        gcongr
        exact hxe.trans (le_mul_of_one_le_right hxa hl)
    _ = _ := by ring

/-- If `q(t) = O(t^{a-1})` as `t → 0+` with `a > 0` and `t ↦ e^{-σt} q(t)` is integrable on
`(0, ∞)`, then so is `t ↦ e^{-xt} log t q(t)` for every `x > σ`. -/
theorem integrableOn_exp_neg_mul_smul_log_smul {q : ℝ → E} {a σ x : ℝ} (ha : 0 < a)
    (hq : q =O[𝓝[>] 0] fun t => t ^ (a - 1))
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 0)) (hx : σ < x) :
    IntegrableOn (fun t => Real.exp (-x * t) • (Real.log t • q t)) (Ioi 0) := by
  -- near `0`, `log t q(t) = O(t^{a/2 - 1})`
  have hq' : (fun t => Real.log t • q t) =O[𝓝[>] 0] fun t => t ^ (a / 2 - 1) := by
    refine (((isLittleO_log_rpow_nhdsGT_zero (r := -(a / 2)) (by linarith)).isBigO).smul
      hq).trans_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_eq_mul, ← Real.rpow_add ht]
    ring_nf
  refine (integrableOn_exp_neg_mul_smul_iff (half_pos ha) hq').2 ⟨?_, ?_⟩
  · exact ((integrableOn_exp_neg_mul_smul_iff ha hq).1 hint).1.continuousOn_smul
      isOpen_Ioi.isLocallyClosed (Real.continuousOn_log.mono fun t ht => (ne_of_gt ht))
  -- on `(1, ∞)`, `e^{-(x-σ)t} log t ≤ 1/(x - σ)`
  have hd : 0 < x - σ := sub_pos.2 hx
  have h := (hint.mono_set (Ioi_subset_Ioi zero_le_one)).bdd_smul (1 / (x - σ))
    (φ := fun t => Real.exp (-(x - σ) * t) * Real.log t)
    (by fun_prop : Measurable fun t => Real.exp (-(x - σ) * t) * Real.log t).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hl : 0 ≤ Real.log t := Real.log_nonneg ht.le
      have h1 : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 := Real.add_one_le_exp ((x - σ) * t)
      have h3 : Real.exp (-(x - σ) * t) * Real.exp ((x - σ) * t) = 1 := by
        rw [← Real.exp_add, show -(x - σ) * t + (x - σ) * t = 0 by ring, Real.exp_zero]
      have h4 := Real.exp_pos (-(x - σ) * t)
      rw [Real.norm_of_nonneg (mul_nonneg h4.le hl), le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left h1 h4.le])
  refine h.congr (.of_forall fun t => ?_)
  simp only [Pi.smul_apply', smul_smul]
  congr 1
  rw [mul_right_comm, ← Real.exp_add]
  ring_nf

end TauCeti

namespace Asymptotics

open Complex

/-- **Watson's lemma with a logarithmic factor** (DLMF 2.3.9, for a general sequence of
exponents). Let `α : ℕ → ℂ`, let `t ↦ e^{-σt} q(t)` be integrable on `(0, ∞)`, and let
`q(t) - ∑_{s<M} c_s t^{α_s - 1} = O(t^{Re α_M - 1})` as `t → 0+` for every `M`, as in Watson's
lemma `Asymptotics.hasAsymptoticExpansion_laplace`. If `Re α_s > 0` for `s < N`, then, as
`x → +∞`,

`∫₀^∞ e^{-xt} q(t) log t dt - ∑_{s<N} (Γ′(α_s) - Γ(α_s) log x) c_s x^{-α_s} = O(x^{-Re α_N} log x)`.

When `Re α_s` is strictly increasing this is DLMF's generalized asymptotic expansion with respect
to the scale `x^{-Re α_s} log x`. -/
theorem isBigO_integral_cexp_neg_mul_mul_log_sub_sum {q : ℝ → ℂ} {α c : ℕ → ℂ} {σ : ℝ}
    {N : ℕ} (hα : ∀ s < N, 0 < (α s).re)
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 0))
    (hq : ∀ N, (fun t : ℝ => q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1)) :
    (fun x : ℝ => (∫ t in Ioi (0 : ℝ), cexp (-(x * t)) * q t * Real.log t) -
      ∑ s ∈ range N, (deriv Gamma (α s) - Gamma (α s) * Real.log x) * c s * (x : ℂ) ^ (-α s))
      =O[atTop] fun x => x ^ (-(α N).re) * Real.log x := by
  refine (TauCeti.isBigO_integral_exp_neg_mul_smul_log_smul (hq N)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (max σ 0)] with x hx
  have hx0 : 0 < x := (le_max_right _ _).trans_lt hx
  have hq0 : q =O[𝓝[>] 0] fun t => t ^ ((α 0).re - 1) := by simpa using hq 0
  have hql (hN : 0 < N) :
      IntegrableOn (fun t : ℝ => cexp (-(x * t)) * q t * Real.log t) (Ioi 0) :=
    (TauCeti.integrableOn_exp_neg_mul_smul_log_smul (hα 0 hN) hq0 hint
      ((le_max_left _ _).trans_lt hx)).congr_fun (fun t _ => by
        simp only [real_smul]
        push_cast
        rw [neg_mul]
        ring) measurableSet_Ioi
  have hterm (s : ℕ) (hs : s < N) : IntegrableOn
      (fun t : ℝ => cexp (-(x * t)) * (c s * (t : ℂ) ^ (α s - 1)) * Real.log t) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_cpow_mul_log_pow_mul_exp_neg_mul_Ioi (s := α s - 1)
      (w := x) (by simp only [sub_re, one_re]; linarith [hα s hs]) (by simpa using hx0) 1).const_mul
        (c s)) (fun t (ht : 0 < t) => by
          rw [pow_one, ← ofReal_log ht.le]
          ring) measurableSet_Ioi
  have hval (s : ℕ) (hs : s < N) :
      ∫ t in Ioi (0 : ℝ), cexp (-(x * t)) * (c s * (t : ℂ) ^ (α s - 1)) * Real.log t =
        (deriv Gamma (α s) - Gamma (α s) * Real.log x) * c s * (x : ℂ) ^ (-α s) := by
    calc _ = c s * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α s - 1) * Real.log t * cexp (-(x * t)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          ring
      _ = _ := by
          rw [integral_cpow_mul_log_mul_exp_neg_mul_Ioi (hα s hs) hx0]
          ring
  calc _ = ∫ t in Ioi (0 : ℝ), (cexp (-(x * t)) * q t * Real.log t -
        ∑ s ∈ range N, cexp (-(x * t)) * (c s * (t : ℂ) ^ (α s - 1)) * Real.log t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        simp only [real_smul, mul_sub, Finset.mul_sum]
        push_cast
        rw [neg_mul]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
        have hT := integrable_finsetSum (range N) fun s hs => hterm s (mem_range.1 hs)
        rw [integral_sub (hql hN) hT, integral_finsetSum _ fun s hs => hterm s (mem_range.1 hs),
          Finset.sum_congr rfl fun s hs => hval s (mem_range.1 hs)]

end Asymptotics
