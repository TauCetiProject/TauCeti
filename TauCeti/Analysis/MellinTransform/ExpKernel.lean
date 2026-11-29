/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.InvSubOne
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Mellin–Laplace exponential kernels

For `1 < Re s` and `0 < Re c`, the shifted exponential-kernel integrand
`t ↦ (t : ℂ) ^ (s - 1) * (cexp (-c * t) / (1 - cexp (-t)))` is integrable on `(0, ∞)` via the
shared scalar bound `(1 - exp (-t))⁻¹ ≤ 1 + t⁻¹` (`TauCeti.inv_one_sub_exp_neg_le`). More
generally, any parameter set `K ⊆ ℂ × ℂ` satisfying uniform real-part bounds `1 < a ≤ p.1.re`,
`p.1.re ≤ b`, and `0 < η ≤ p.2.re` (including unbounded vertical strips as well as compact subsets
of `{p : ℂ × ℂ | 1 < p.1.re ∧ 0 < p.2.re}`) admits a common integrable majorant on `(0, ∞)`
(`TauCeti.exists_integrableOn_norm_cpow_mul_exp_neg_mul_div_one_sub_exp_neg_le_of_re_bounds`,
specialized to compact subsets in
`TauCeti.exists_integrableOn_norm_cpow_mul_exp_neg_mul_div_one_sub_exp_neg_le`). On a truncated
half-line `Ioi T` with `0 < T`, the same integrand is integrable whenever `0 < Re c` (for every
`s : ℂ`) or `Re c = 0` and `Re s < 0`
(`TauCeti.integrableOn_Ioi_cpow_mul_exp_neg_mul_div_one_sub_exp_neg`).

For any measure `μ : Measure ℝ` and set `A : Set ℝ` such that `0 < t` almost everywhere on `A`
with respect to `μ` and the full integrand
`t ↦ (t : ℂ) ^ (s - 1) * (cexp ((1 - c) * t) / (cexp t - 1))` (including the factor `t ^ (s - 1)`)
is `μ`-integrable on `A`, termwise integration of the `t > 0` geometric expansion
`exp ((1 - c) * t) / (exp t - 1) = ∑_{k ≥ 0} exp (-(k + c) * t)` multiplied by `t ^ (s - 1)` gives
`TauCeti.hasSum_setIntegral_cpow_mul_exp_neg_mul`, specializing to
`TauCeti.hasSum_integral_Ioi_zero_cpow_mul_exp_neg_mul` on `(0, ∞)` (for `1 < Re s`, `0 < Re c`)
and `TauCeti.hasSum_integral_Ioi_cpow_mul_exp_neg_mul` on `(T, ∞)` (for `0 < T`, and
`0 < Re c ∨ (Re c = 0 ∧ Re s < 0)`). Specializing integrability to `c = 1` (for `1 < Re s`)
yields `TauCeti.integrableOn_cpow_div_exp_sub_one`.

## Main results

* `TauCeti.integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg`: integrability of
  `t ↦ (t : ℂ) ^ (s - 1) * (cexp (-c * t) / (1 - cexp (-t)))` on `Ioi 0` for `1 < s.re` and
  `0 < c.re`.
* `TauCeti.integrableOn_Ioi_cpow_mul_exp_neg_mul_div_one_sub_exp_neg`: tail integrability on
  `Ioi T` for `0 < T` when `0 < c.re` or `c.re = 0 ∧ s.re < 0`.
* `TauCeti.exists_integrableOn_norm_cpow_mul_exp_neg_mul_div_one_sub_exp_neg_le_of_re_bounds` and
  `TauCeti.exists_integrableOn_norm_cpow_mul_exp_neg_mul_div_one_sub_exp_neg_le`:
  parameter-uniform integrable majorant under uniform real-part bounds `1 < a ≤ p.1.re ≤ b`,
  `0 < η ≤ p.2.re` and on compact subsets of `{p : ℂ × ℂ | 1 < p.1.re ∧ 0 < p.2.re}`.
* `TauCeti.hasSum_setIntegral_cpow_mul_exp_neg_mul`: termwise integration of the `t > 0`
  expansion `t^{s−1} e^{(1−c)t}/(e^t − 1) = ∑_{k ≥ 0} t^{s−1} e^{−(k+c)t}` over any `A : Set ℝ`
  for a measure `μ : Measure ℝ` with `∀ᵐ t ∂(μ.restrict A), 0 < t` on which the full integrand
  `t ↦ (t : ℂ) ^ (s - 1) * (cexp ((1 - c) * t) / (cexp t - 1))` (including the factor
  `t ^ (s - 1)`) is `μ`-integrable.
* `TauCeti.hasSum_integral_Ioi_zero_cpow_mul_exp_neg_mul` and
  `TauCeti.hasSum_integral_Ioi_cpow_mul_exp_neg_mul`: the `(0, ∞)` (`1 < Re s`, `0 < Re c`) and
  tail `(T, ∞)` (`0 < T`, `0 < Re c ∨ (Re c = 0 ∧ Re s < 0)`) specializations.
* `TauCeti.integrableOn_cpow_div_exp_sub_one`: integrability of `t ↦ t^{s−1}/(e^t − 1)` on
  `(0, ∞)` for `1 < Re s`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- For `1 < s.re` and `0 < c.re`, the Mellin–Laplace integrand
`t ↦ (t : ℂ) ^ (s - 1) * (cexp (-c * t) / (1 - cexp (-t)))` is integrable on `Ioi 0`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg {s c : ℂ} (hs : 1 < s.re)
    (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * (cexp (-c * t) / (1 - cexp (-t)))) (Ioi 0) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : 0 < (s - 1).re := by simpa using hs
  have hdom : IntegrableOn
      (fun t : ℝ =>
        ‖(t : ℂ) ^ (s - 1) * cexp (-(c * t))‖ +
          ‖(t : ℂ) ^ ((s - 1) - 1) * cexp (-(c * t))‖) (Ioi 0) :=
    (integrableOn_cpow_mul_exp_neg_mul_Ioi hs0 hc).norm.add
      (integrableOn_cpow_mul_exp_neg_mul_Ioi hs1 hc).norm
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  calc
    ‖(t : ℂ) ^ (s - 1) * (cexp (-c * t) / (1 - cexp (-t)))‖
        = t ^ (s.re - 1) * (Real.exp (-c.re * t) / (1 - Real.exp (-t))) := by
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re,
            norm_exp_neg_mul_div_one_sub_exp_neg ht0 c]
    _ = t ^ (s.re - 1) * ((1 - Real.exp (-t))⁻¹ * Real.exp (-c.re * t)) := by
        rw [div_eq_mul_inv, mul_comm (Real.exp (-c.re * t))]
    _ ≤ t ^ (s.re - 1) * ((1 + t⁻¹) * Real.exp (-c.re * t)) := by
        gcongr
        exact inv_one_sub_exp_neg_le ht0
    _ = t ^ (s.re - 1) * Real.exp (-c.re * t) +
          t ^ ((s - 1).re - 1) * Real.exp (-c.re * t) := by
        have hpow : t ^ (s.re - 1) * t⁻¹ = t ^ ((s - 1).re - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, sub_re, one_re]
          congr 1
        calc
          t ^ (s.re - 1) * ((1 + t⁻¹) * Real.exp (-c.re * t))
              = t ^ (s.re - 1) * Real.exp (-c.re * t) +
                  (t ^ (s.re - 1) * t⁻¹) * Real.exp (-c.re * t) := by ring
          _ = _ := by rw [hpow]
    _ = ‖(t : ℂ) ^ (s - 1) * cexp (-(c * t))‖ +
          ‖(t : ℂ) ^ ((s - 1) - 1) * cexp (-(c * t))‖ := by
        rw [norm_cpow_mul_exp_neg_mul s c ht0, norm_cpow_mul_exp_neg_mul (s - 1) c ht0]

/-- For `0 < T` and either `0 < c.re` or `c.re = 0 ∧ s.re < 0`, the tail integrand
`t ↦ (t : ℂ) ^ (s - 1) * (exp (-c * t) / (1 - exp (-t)))` is integrable on `Ioi T`. -/
theorem integrableOn_Ioi_cpow_mul_exp_neg_mul_div_one_sub_exp_neg {T : ℝ} (hT : 0 < T) (s : ℂ)
    {c : ℂ} (hc : 0 < c.re ∨ (c.re = 0 ∧ s.re < 0)) :
    IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) * (exp (-c * t) / (1 - exp (-t)))) (Ioi T) := by
  have hdec : 0 < c.re ∨ (0 ≤ c.re ∧ s.re - 1 < -1) :=
    hc.imp_right fun ⟨hc0, hs0⟩ => ⟨hc0.ge, sub_lt_iff_lt_add.mpr (by simpa using hs0)⟩
  refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := s.re - 1) hT hdec).const_mul
    (1 - Real.exp (-T))⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hT.trans ht), sub_re, one_re]
  calc t ^ (s.re - 1) * ‖exp (-c * t) / (1 - exp (-t))‖
      ≤ t ^ (s.re - 1) * ((1 - Real.exp (-T))⁻¹ * Real.exp (-c.re * t)) :=
        mul_le_mul_of_nonneg_left (norm_exp_neg_mul_div_one_sub_exp_neg_le hT ht.le c)
          (Real.rpow_nonneg (hT.trans ht).le _)
    _ = (1 - Real.exp (-T))⁻¹ * (t ^ (s.re - 1) * Real.exp (-c.re * t)) := by ring

/-- On any set `K : Set (ℂ × ℂ)` with uniform real-part bounds `1 < a ≤ p.1.re ≤ b` and
`0 < η ≤ p.2.re`, the Mellin–Laplace integrand is dominated on `(0, ∞)` by a single
parameter-independent integrable function. -/
theorem exists_integrableOn_norm_cpow_mul_exp_neg_mul_div_one_sub_exp_neg_le_of_re_bounds
    {K : Set (ℂ × ℂ)} {a b η : ℝ} (ha : 1 < a) (hη : 0 < η)
    (hK : ∀ p ∈ K, a ≤ p.1.re ∧ p.1.re ≤ b ∧ η ≤ p.2.re) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ p ∈ K, ∀ t ∈ Ioi (0 : ℝ),
        ‖(t : ℂ) ^ (p.1 - 1) * (cexp (-p.2 * t) / (1 - cexp (-t)))‖ ≤ g t := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, integrableOn_zero, fun _ hp => False.elim hp⟩
  have ha' : 1 < (a : ℂ).re := by simpa using ha
  have hb' : 1 < (b : ℂ).re := by
    simpa using ha.trans_le ((hK p₀ hp₀).1.trans (hK p₀ hp₀).2.1)
  have hη' : 0 < (η : ℂ).re := by simpa using hη
  refine ⟨fun t : ℝ =>
      ‖(t : ℂ) ^ ((a : ℂ) - 1) * (cexp (-(η : ℂ) * t) / (1 - cexp (-t)))‖ +
        ‖(t : ℂ) ^ ((b : ℂ) - 1) * (cexp (-(η : ℂ) * t) / (1 - cexp (-t)))‖,
    (integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg ha' hη').norm.add
      (integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg hb' hη').norm,
    fun p hp t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  have h1e : 0 < 1 - Real.exp (-t) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  have hnorm (s c : ℂ) :
      ‖(t : ℂ) ^ (s - 1) * (cexp (-c * t) / (1 - cexp (-t)))‖ =
        t ^ (s.re - 1) * (Real.exp (-c.re * t) / (1 - Real.exp (-t))) := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re,
      norm_exp_neg_mul_div_one_sub_exp_neg ht0 c]
  obtain ⟨hpa, hpb, hpη⟩ := hK p hp
  have hexp : Real.exp (-p.2.re * t) / (1 - Real.exp (-t)) ≤
      Real.exp (-η * t) / (1 - Real.exp (-t)) := by
    gcongr
  rcases le_or_gt t 1 with ht1 | ht1
  · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    rw [hnorm p.1 p.2, hnorm a η]
    simp only [ofReal_re]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith))
      hexp (by positivity) (Real.rpow_nonneg ht0.le _)
  · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
    rw [hnorm p.1 p.2, hnorm b η]
    simp only [ofReal_re]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
      hexp (by positivity) (Real.rpow_nonneg ht0.le _)

/-- On any compact subset `K ⊆ {p : ℂ × ℂ | 1 < p.1.re ∧ 0 < p.2.re}`, the Mellin–Laplace
integrand is dominated on `(0, ∞)` by a single parameter-independent integrable function. -/
theorem exists_integrableOn_norm_cpow_mul_exp_neg_mul_div_one_sub_exp_neg_le {K : Set (ℂ × ℂ)}
    (hK : IsCompact K) (hK_sub : K ⊆ {p : ℂ × ℂ | 1 < p.1.re ∧ 0 < p.2.re}) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ p ∈ K, ∀ t ∈ Ioi (0 : ℝ),
        ‖(t : ℂ) ^ (p.1 - 1) * (cexp (-p.2 * t) / (1 - cexp (-t)))‖ ≤ g t := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, integrableOn_zero, fun _ hp => False.elim hp⟩
  obtain ⟨pa, hpa_mem, hpa⟩ :=
    hK.exists_isMinOn hKne (continuous_re.comp continuous_fst).continuousOn
  obtain ⟨pb, _, hpb⟩ :=
    hK.exists_isMaxOn hKne (continuous_re.comp continuous_fst).continuousOn
  obtain ⟨pη, hpη_mem, hpη⟩ :=
    hK.exists_isMinOn hKne (continuous_re.comp continuous_snd).continuousOn
  exact exists_integrableOn_norm_cpow_mul_exp_neg_mul_div_one_sub_exp_neg_le_of_re_bounds
    (hK_sub hpa_mem).1 (hK_sub hpη_mem).2 fun p hp => ⟨hpa hp, hpb hp, hpη hp⟩

/-- Expansion of `exp ((1 - c) * t) / (exp t - 1)` under the integral: for any measure `μ` and
set `A : Set ℝ` such that `0 < t` almost everywhere on `A` with respect to `μ` and the full
integrand `t ↦ (t : ℂ) ^ (s - 1) * (cexp ((1 - c) * t) / (cexp t - 1))` (including the factor
`t ^ (s - 1)`) is `μ`-integrable on `A`,
`∫_A t^{s−1} e^{(1−c)t}/(e^t − 1) dμ = ∑_{k ≥ 0} ∫_A t^{s−1} e^{−(k+c)t} dμ`. -/
theorem hasSum_setIntegral_cpow_mul_exp_neg_mul {μ : Measure ℝ} {s c : ℂ} {A : Set ℝ}
    (hA0 : ∀ᵐ t ∂(μ.restrict A), 0 < t)
    (hint : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) * (cexp ((1 - c) * t) / (cexp t - 1))) A μ) :
    HasSum (fun k : ℕ => ∫ t in A, (t : ℂ) ^ (s - 1) * cexp (-(((k : ℂ) + c) * t)) ∂μ)
      (∫ t in A, (t : ℂ) ^ (s - 1) * (cexp ((1 - c) * t) / (cexp t - 1)) ∂μ) := by
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ (s - 1) * (cexp ((1 - c) * t) / (cexp t - 1))
  let Fk : ℕ → ℝ → ℂ := fun k t => (t : ℂ) ^ (s - 1) * cexp (-(((k : ℂ) + c) * t))
  have hnorm_sum {t : ℝ} (ht0 : 0 < t) : HasSum (fun k : ℕ => ‖Fk k t‖) ‖F t‖ := by
    have hexp_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht0)
    have hden : ‖cexp (t : ℂ) - 1‖ = Real.exp t - 1 := by
      rw [← ofReal_exp, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg hexp_pos.le]
    have hF_norm : ‖F t‖ =
        (t ^ (s.re - 1) * Real.exp ((1 - c.re) * t)) / (Real.exp t - 1) := by
      dsimp [F]
      rw [norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, norm_exp, hden,
        mul_re, sub_re, one_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_div_assoc']
    rw [hF_norm]
    refine (Real.hasSum_mul_exp_neg_nat_succ_mul
      (t ^ (s.re - 1) * Real.exp ((1 - c.re) * t)) ht0).congr_fun fun k => ?_
    dsimp [Fk]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, norm_exp, neg_re, mul_re,
      add_re, natCast_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine hasSum_integral_of_dominated_convergence (fun k t => ‖Fk k t‖)
    (fun _ => Measurable.aestronglyMeasurable (by fun_prop))
    (fun _ => ae_of_all _ fun _ => le_rfl)
    (hA0.mono fun _ ht0 => (hnorm_sum ht0).summable)
    (hint.norm.congr (hA0.mono fun _ ht0 => (hnorm_sum ht0).tsum_eq.symm)) ?_
  filter_upwards [hA0] with t ht0
  have htsum := (hasSum_exp_neg_natCast_add_one_mul (z := t) (by simpa using ht0)).mul_left
    ((t : ℂ) ^ (s - 1) * cexp ((1 - c) * t))
  rw [mul_one_div, ← mul_div_assoc'] at htsum
  refine htsum.congr_fun fun k => ?_
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

/-- Expansion of `exp ((1 - c) * t) / (exp t - 1)` over the full half-line `(0, ∞)` for
`1 < Re s` and `0 < Re c`. -/
theorem hasSum_integral_Ioi_zero_cpow_mul_exp_neg_mul {s c : ℂ} (hs : 1 < s.re)
    (hc : 0 < c.re) :
    HasSum (fun k : ℕ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(((k : ℂ) + c) * t)))
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (cexp ((1 - c) * t) / (cexp t - 1))) :=
  hasSum_setIntegral_cpow_mul_exp_neg_mul (ae_restrict_mem measurableSet_Ioi) <|
    (integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg hs hc).congr
      (ae_of_all _ fun t => by dsimp only; rw [Complex.exp_neg_mul_div_one_sub_exp_neg])

/-- Expansion of `exp ((1 - c) * t) / (exp t - 1)` over a tail half-line `(T, ∞)` (`0 < T`)
when `0 < Re c` or `Re c = 0 ∧ Re s < 0`. -/
theorem hasSum_integral_Ioi_cpow_mul_exp_neg_mul {T : ℝ} (hT : 0 < T) (s : ℂ) {c : ℂ}
    (hc : 0 < c.re ∨ (c.re = 0 ∧ s.re < 0)) :
    HasSum (fun k : ℕ => ∫ t in Ioi T, (t : ℂ) ^ (s - 1) * cexp (-(((k : ℂ) + c) * t)))
      (∫ t in Ioi T, (t : ℂ) ^ (s - 1) * (cexp ((1 - c) * t) / (cexp t - 1))) :=
  hasSum_setIntegral_cpow_mul_exp_neg_mul
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ => hT.trans) <|
    (integrableOn_Ioi_cpow_mul_exp_neg_mul_div_one_sub_exp_neg hT s hc).congr
      (ae_of_all _ fun t => by dsimp only; rw [Complex.exp_neg_mul_div_one_sub_exp_neg])

/-- For `1 < Re s`, `t ↦ t^{s−1}/(e^t − 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_cpow_div_exp_sub_one {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) / (cexp t - 1)) (Ioi 0) := by
  refine (integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg (c := 1) hs one_pos).congr_fun
    (fun t _ => ?_) measurableSet_Ioi
  simp only [neg_one_mul, Complex.exp_neg_div_one_sub_exp_neg, ← div_eq_mul_inv]

end TauCeti

end
