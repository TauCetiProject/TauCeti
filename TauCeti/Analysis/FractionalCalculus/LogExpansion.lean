/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.FractionalIntegral
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.SubPowDivPow
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Expansion of fractional integrals with logarithms (DLMF 2.6.46)

Let `f` be locally integrable on `[0, ∞)` and continuous on `(0, ∞)`, with an expansion at `+∞` in
the powers `t^{-1}, t^{-2}, …`: `f(t) = ∑_{k<n} a_k t^{-k-1} + f_n(t)`, `f_n(t) = O(t^{-n-1})`. For
`μ > 0` and every `x > 0`, the Riemann–Liouville integral
`I^μ f(x) = Γ(μ)⁻¹ ∫₀^x (x - t)^(μ - 1) f(t) dt` is (DLMF 2.6.46)

`I^μ f(x) = ∑_{s<n} (-1)^s a_s / (s! Γ(μ + 1)) (d/dx)^(s+1) (x^μ (log x - γ - ψ(μ + 1)))
  - ∑_{s=1}^n d_s / Γ(μ + 1 - s) x^(μ - s) + x⁻ⁿ δ_n(x)`,

with `ψ` the digamma function, the constants `d_s` of DLMF 2.6.21, and the remainder `δ_n` of
DLMF 2.6.47, the same as for the expansions in `t^{-k-α}`, `0 < α < 1`, of
`TauCeti.fractionalIntegral_eq`. The integrals of `(x - t)^(μ - 1) t^{-k-1}` over `(0, x)` diverge,
so the terms of the expansion of `f` cannot be integrated one by one, and logarithms appear.

## Main results

* `TauCeti.fractionalIntegral_eq_log`: the exact identity DLMF 2.6.46 for every `x > 0`.
* `TauCeti.fractionalIntegral_cpow_mul_log`, `TauCeti.fractionalIntegral_rpow_mul_log`: the
  fractional integral of a power times the logarithm.
* `TauCeti.fractionalIntegral_log`: `I^μ(log)(x) = x^μ / Γ(μ + 1) (log x - γ - ψ(μ + 1))`.

## Implementation notes

DLMF derives 2.6.46 by convolving distributions. Here it is proved by induction on `n`, without
distributions. As for `0 < α < 1`, the step from `n` to `n + 1` is integration by parts along a
chain of antiderivatives (`TauCeti.sum_choose_mul_descPochhammer_smul_fractionalIntegral_succ`), but
the repeated integrals `f_{n+1,j}` are too singular at `0` for it. The chain used is
`f_{n,0}, …, f_{n,n}, F`, where `F(t) = f_{n+1,n+1}(t) + (-1)^n / n! log t a_n` is an antiderivative
of `f_{n,n}` that is continuous at `0`. For `j ≤ n`, `t^(n+1-j) f_{n+1,j}` and `t^(n+1-j) f_{n,j}`
differ by a constant multiple of `a_n`. These constants and the logarithm in `F` are integrated
explicitly, and by Leibniz's rule they add up to the new term of the first sum. The value `F(0)` is
`(-1)^(n+1) / n! (∫₀¹ tⁿ f_n + ∫₁^∞ tⁿ f_{n+1} + H_n a_n)`, where the harmonic number `H_n` comes
from `∫_t^1 (τ - t)ⁿ / τⁿ⁺¹ dτ = -log t - H_n + o(1)`.

The logarithmic power rule is the derivative in the exponent of the Beta integral
`TauCeti.fractionalIntegral_cpow`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.6(iii), equations (2.6.33)–(2.6.47),
  <https://dlmf.nist.gov/2.6.iii>.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>,
  `DLMF/AsymptoticApproximations/Distributional/FractionalIntegrals.lean`, has the identity as
  `riemannLiouvilleIntegral_eq_of_eq_one`, with a proof by distributional pairings that is not
  followed here.
-/

public section

open Filter Set MeasureTheory Asymptotics
open scoped Topology Nat

namespace TauCeti

/-! ### Fractional integrals of `t^β log t` -/

/-- The kernel `(x - t)^(μ - 1)` of `I^μ` on `(0, x)`, extended by `0`. -/
private noncomputable def kernel (μ x : ℝ) : ℝ → ℂ :=
  (Ioo 0 x).indicator fun t ↦ (((x - t) ^ (μ - 1) : ℝ) : ℂ)

private theorem mellin_smul_kernel (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) (w : ℂ) (h : ℝ → ℝ) :
    mellin (fun t ↦ h t • kernel μ x t) w =
      ∫ t in (0 : ℝ)..x, (x - t) ^ (μ - 1) • ((t : ℂ) ^ (w - 1) * h t) := by
  rw [mellin, intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  congr 1 with t
  by_cases ht : t ∈ Ioo 0 x
  · rw [indicator_of_mem (mem_Ioi.2 ht.1), indicator_of_mem ht, kernel, indicator_of_mem ht]
    simp only [Complex.real_smul, smul_eq_mul]
    ring
  · rw [indicator_of_notMem ht]
    refine indicator_apply_eq_zero.2 fun _ ↦ ?_
    simp [kernel, indicator_of_notMem ht]

private theorem mellin_kernel {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) {w : ℂ} (hw : 0 < w.re) :
    mellin (kernel μ x) w =
      Complex.Gamma μ * (Complex.Gamma w / Complex.Gamma (w + μ) * (x : ℂ) ^ (w + μ - 1)) := by
  have h := mellin_smul_kernel μ hx.le w fun _ ↦ 1
  have hΓ : Complex.Gamma μ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hμ)
  simp only [one_smul, Complex.ofReal_one, mul_one] at h
  rw [h, ← fractionalIntegral_cpow hμ hw hx, fractionalIntegral_def, Complex.real_smul,
    Complex.ofReal_inv, ← Complex.Gamma_ofReal, mul_inv_cancel_left₀ hΓ]

private theorem hasDerivAt_mellin_kernel {μ x : ℝ} (hμ : 0 < μ) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (mellin (kernel μ x)) (mellin (fun t ↦ Real.log t • kernel μ x t) w) w := by
  have hint : IntegrableOn (fun t ↦ (((x - t) ^ (μ - 1) : ℝ) : ℂ)) (Ioo 0 x) := by
    rcases le_or_gt x 0 with hx | hx
    · simp [Ioo_eq_empty_of_le hx]
    have h := intervalIntegrable_rpow_sub_smul_of_continuousOn hμ hx (g := fun _ ↦ (1 : ℝ))
      ((locallyIntegrable_const _).locallyIntegrableOn _) continuousOn_const
    simp only [smul_eq_mul, mul_one] at h
    exact (h.1.mono_set Ioo_subset_Ioc_self).ofReal
  refine (mellin_hasDerivAt_of_isBigO_rpow (a := w.re + 1) (b := 0) ?_ ?_ (lt_add_one _) ?_ hw).2
  · exact (hint.integrable_indicator measurableSet_Ioo).locallyIntegrable.locallyIntegrableOn _
  · refine EventuallyEq.trans_isBigO ?_ (isBigO_zero _ _)
    filter_upwards [eventually_ge_atTop x] with t ht
    exact indicator_of_notMem (fun h : t ∈ Ioo 0 x ↦ h.2.not_ge ht) _
  · rcases le_or_gt x 0 with hx | hx
    · simp only [kernel, Ioo_eq_empty_of_le hx, indicator_empty]
      exact isBigO_zero _ _
    have hc : ContinuousAt (fun t ↦ (((x - t) ^ (μ - 1) : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simpa using hx.ne')))
    simp only [neg_zero, Real.rpow_zero]
    refine ((hc.isBigO_one ℝ).mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT hx] with t ht
    rw [kernel, indicator_of_mem ht]

/-- **The logarithmic power rule**, with complex powers: for `Re w > 0`, `μ > 0` and `x > 0`,
`I^μ(t^(w - 1) log t)(x) = Γ(w) / Γ(w + μ) x^(w + μ - 1) (log x + ψ(w) - ψ(w + μ))`. -/
theorem fractionalIntegral_cpow_mul_log {μ : ℝ} (hμ : 0 < μ) {w : ℂ} (hw : 0 < w.re) {x : ℝ}
    (hx : 0 < x) :
    fractionalIntegral μ (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * Real.log t) x =
      Complex.Gamma w / Complex.Gamma (w + μ) * (x : ℂ) ^ (w + μ - 1) *
        (Real.log x + Complex.digamma w - Complex.digamma (w + μ)) := by
  have hwμ : 0 < (w + μ).re := by simpa using add_pos hw hμ
  have hne {z : ℂ} (hz : 0 < z.re) : HasDerivAt Complex.Gamma
      (Complex.Gamma z * Complex.digamma z) z := by
    have hd := (Complex.differentiableAt_Gamma z fun m hm ↦ by
      rw [hm] at hz
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).hasDerivAt
    rwa [Complex.digamma_def, logDeriv_apply,
      mul_div_cancel₀ _ (Complex.Gamma_ne_zero_of_re_pos hz)]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hΓμ : Complex.Gamma μ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hμ)
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hwμ
  have hpow : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (z + μ - 1))
      ((x : ℂ) ^ (w + μ - 1) * Complex.log x) w := by
    simpa using (((hasDerivAt_id w).add_const (μ : ℂ)).sub_const 1).const_cpow (Or.inl hx0)
  have hquot := ((hne hw).div ((hne hwμ).comp_add_const w (μ : ℂ)) hΓ).mul hpow
  have hev : mellin (kernel μ x) =ᶠ[𝓝 w] fun z ↦
      Complex.Gamma μ * (Complex.Gamma z / Complex.Gamma (z + μ) * (x : ℂ) ^ (z + μ - 1)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz
    exact mellin_kernel hμ hx hz
  have h := ((hasDerivAt_mellin_kernel (x := x) hμ hw).congr_of_eventuallyEq hev.symm).unique
    (hquot.const_mul (Complex.Gamma μ))
  rw [mellin_smul_kernel μ hx.le] at h
  rw [fractionalIntegral_def, h, Complex.real_smul, Complex.ofReal_inv, ← Complex.Gamma_ofReal,
    inv_mul_cancel_left₀ hΓμ, Complex.ofReal_log hx.le, Pi.div_apply]
  field_simp
  ring

/-- **The logarithmic power rule**: for `β > -1`, `μ > 0` and `x > 0`,
`I^μ(t^β log t)(x) = Γ(β + 1) / Γ(β + μ + 1) x^(β + μ) (log x + ψ(β + 1) - ψ(β + μ + 1))`. -/
theorem fractionalIntegral_rpow_mul_log {μ β : ℝ} (hμ : 0 < μ) (hβ : -1 < β) {x : ℝ}
    (hx : 0 < x) :
    fractionalIntegral μ (fun t ↦ t ^ β * Real.log t) x =
      Real.Gamma (β + 1) / Real.Gamma (β + μ + 1) * x ^ (β + μ) *
        (Real.log x + Real.digamma (β + 1) - Real.digamma (β + μ + 1)) := by
  have h := fractionalIntegral_cpow_mul_log hμ (w := ((β + 1 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; linarith) hx
  have hl : fractionalIntegral μ (fun t : ℝ ↦ (t : ℂ) ^ (((β + 1 : ℝ) : ℂ) - 1) * Real.log t) x =
      ((fractionalIntegral μ (fun t ↦ t ^ β * Real.log t) x : ℝ) : ℂ) := by
    rw [fractionalIntegral_def, fractionalIntegral_def, smul_eq_mul, Complex.ofReal_mul,
      ← intervalIntegral.integral_ofReal, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le hx.le fun t ht ↦ ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, add_sub_cancel_right,
      ← Complex.ofReal_cpow ht.1.le, Complex.real_smul, smul_eq_mul]
    push_cast
    rfl
  have e₁ : ((β + 1 : ℝ) : ℂ) + μ = ((β + μ + 1 : ℝ) : ℂ) := by push_cast; ring
  have e₂ : ((β + μ + 1 : ℝ) : ℂ) - 1 = ((β + μ : ℝ) : ℂ) := by push_cast; ring
  rw [hl, e₁, e₂, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.digamma_ofReal,
    Complex.digamma_ofReal, ← Complex.ofReal_cpow hx.le] at h
  exact_mod_cast h

/-- The integral defining `I^μ g(-x)` in terms of the reflection of `g`; for `x ≥ 0` the powers of
negative numbers contribute the factor `cos (π μ)`. -/
private theorem fractionalIntegral_neg_right (μ : ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    fractionalIntegral μ g (-x) =
      Real.cos (μ * Real.pi) * fractionalIntegral μ (fun t ↦ g (-t)) x := by
  have h : ∫ t in (0 : ℝ)..-x, (-x - t) ^ (μ - 1) • g t =
      Real.cos (μ * Real.pi) * ∫ t in (0 : ℝ)..x, (x - t) ^ (μ - 1) • g (-t) := by
    rw [← intervalIntegral.integral_const_mul, ← neg_zero (G := ℝ),
      ← intervalIntegral.integral_comp_neg (a := x) (b := 0), intervalIntegral.integral_symm,
      ← intervalIntegral.integral_neg, neg_zero]
    refine intervalIntegral.integral_congr_Ioo_of_le hx fun t ht ↦ ?_
    have hc : Real.cos ((μ - 1) * Real.pi) = -Real.cos (μ * Real.pi) := by
      rw [sub_one_mul, Real.cos_sub_pi]
    simp only [smul_eq_mul]
    rw [show -x - -t = -(x - t) by ring, Real.rpow_def_of_neg (neg_lt_zero.2 (sub_pos.2 ht.2)),
      Real.rpow_def_of_pos (sub_pos.2 ht.2), Real.log_neg_eq_log, hc]
    ring
  rw [fractionalIntegral_def, h, fractionalIntegral_def, smul_eq_mul, smul_eq_mul]
  ring

/-- The fractional integral of the logarithm: for `μ > 0`,
`I^μ(log)(x) = x^μ / Γ(μ + 1) (log x - γ - ψ(μ + 1))`. For `x < 0`, outside the domain of `I^μ`, the
identity holds with the conventions of `Real.rpow` and `Real.log` for negative numbers. -/
theorem fractionalIntegral_log {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    fractionalIntegral μ Real.log x = x ^ μ / Real.Gamma (μ + 1) *
      (Real.log x - Real.eulerMascheroniConstant - Real.digamma (μ + 1)) := by
  wlog hx : 0 < x generalizing x
  · rcases (not_lt.1 hx).eq_or_lt with rfl | hx
    · simp [fractionalIntegral_def, Real.zero_rpow hμ.ne']
    have h := fractionalIntegral_neg_right μ Real.log (neg_pos.2 hx).le
    simp only [neg_neg, Real.log_neg_eq_log] at h
    rw [h, this (-x) (neg_pos.2 hx), Real.rpow_def_of_neg hx,
      Real.rpow_def_of_pos (neg_pos.2 hx), Real.log_neg_eq_log]
    ring
  have h := fractionalIntegral_rpow_mul_log hμ neg_one_lt_zero hx
  simp only [Real.rpow_zero, one_mul, zero_add, Real.Gamma_one, Real.digamma_one] at h
  rw [h]
  ring

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Subtracting the power `t^{-n-1}` -/

/-- The value at `t > 0` of the repeated integral of order `n + 1` of `t^{-n-1} c`, cut off at
`1`, in terms of the integral of `(τ - t)ⁿ / τⁿ⁺¹` over `(t, 1)`. -/
private theorem repeatedIntegralAtTop_indicator_rpow_smul [CompleteSpace E] (n : ℕ) (c : E) {t : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) :
    IntegrableOn (fun τ ↦ (τ - t) ^ n • (Iic 1).indicator (fun τ ↦ τ ^ (-((n : ℝ) + 1)) • c) τ)
        (Ioi t) ∧
      repeatedIntegralAtTop ((Iic 1).indicator fun τ ↦ τ ^ (-((n : ℝ) + 1)) • c) (n + 1) t =
        ((-1) ^ (n + 1) / (n ! : ℝ) * ∫ τ in t..1, (τ - t) ^ n / τ ^ (n + 1)) • c := by
  have hfun : (fun τ ↦ (τ - t) ^ n • (Iic 1).indicator (fun τ ↦ τ ^ (-((n : ℝ) + 1)) • c) τ) =
      (Iic 1).indicator fun τ ↦ ((τ - t) ^ n * τ ^ (-((n : ℝ) + 1))) • c := by
    ext τ
    by_cases hτ : τ ∈ Iic 1 <;> simp [hτ, smul_smul]
  have hset : Iic 1 ∩ Ioi t = Ioc t 1 := by rw [inter_comm, Ioi_inter_Iic]
  have hcongr : EqOn (fun τ ↦ ((τ - t) ^ n * τ ^ (-((n : ℝ) + 1))) • c)
      (fun τ ↦ ((τ - t) ^ n / τ ^ (n + 1)) • c) (Ioc t 1) := fun τ hτ ↦ by
    simp only [Real.rpow_neg (ht.trans hτ.1).le, ← Nat.cast_add_one, Real.rpow_natCast,
      div_eq_mul_inv]
  constructor
  · rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, hset]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact ((by fun_prop : ContinuousOn (fun τ ↦ (τ - t) ^ n) (Icc t 1)).div (by fun_prop)
      fun τ hτ ↦ pow_ne_zero _ (ht.trans_le hτ.1).ne').smul continuousOn_const
  · rw [repeatedIntegralAtTop_succ, hfun, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hset,
      setIntegral_congr_fun measurableSet_Ioc hcongr, integral_smul_const, smul_smul,
      intervalIntegral.integral_of_le ht₁]

/-- **The finite part at `0`.** Let `τⁿ g(τ)` be integrable on `(0, 1]` and
`(τ - u)ⁿ h(τ)` on `(s, ∞)` for all `s > 0` and `u`, where `h(τ) = g(τ) - τ^{-n-1} c` for `τ > 0`.
Then the repeated integral of `h` of order `n + 1` from `+∞` is `-(-1)ⁿ / n! log t • c`
plus a term that tends, as `t → 0+`, to `(-1)^(n+1) / n! (∫₀¹ τⁿ g + ∫₁^∞ τⁿ h + H_n c)`. -/
private theorem tendsto_repeatedIntegralAtTop_add_log_smul [CompleteSpace E] {n : ℕ} {g h : ℝ → E}
    {c : E} (hgh : ∀ t, 0 < t → h t = g t - t ^ (-((n : ℝ) + 1)) • c)
    (h₀ : IntegrableOn (fun τ ↦ τ ^ n • g τ) (Ioc 0 1))
    (h₁ : ∀ s, 0 < s → ∀ u, IntegrableOn (fun τ ↦ (τ - u) ^ n • h τ) (Ioi s)) :
    Tendsto (fun t ↦ repeatedIntegralAtTop h (n + 1) t +
        ((-1) ^ n / (n ! : ℝ) * Real.log t) • c) (𝓝[>] 0)
      (𝓝 (((-1) ^ (n + 1) / (n ! : ℝ)) • ((∫ τ in Ioc (0 : ℝ) 1, τ ^ n • g τ) +
        (∫ τ in Ioi (1 : ℝ), τ ^ n • h τ) + (harmonic n : ℝ) • c))) := by
  -- `p` is `g` on `(0, 1]` and `h` on `(1, ∞)`
  set q : ℝ → E := (Iic 1).indicator fun τ ↦ τ ^ (-((n : ℝ) + 1)) • c with hq
  set p : ℝ → E := fun τ ↦ h τ + q τ
  have hp₀ : EqOn (fun τ ↦ τ ^ n • g τ) (fun τ ↦ τ ^ n • p τ) (Ioc 0 1) := fun τ hτ ↦ by
    simp only [p, hq, indicator_of_mem (mem_Iic.2 hτ.2), hgh τ hτ.1, sub_add_cancel]
  have hp₁ : EqOn (fun τ ↦ τ ^ n • h τ) (fun τ ↦ τ ^ n • p τ) (Ioi 1) := fun τ hτ ↦ by
    simp only [p, hq, indicator_of_notMem (notMem_Iic.2 hτ), add_zero]
  have hu := Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)
  have hi₀ := h₀.congr_fun hp₀ measurableSet_Ioc
  have hi₁ : IntegrableOn (fun τ ↦ τ ^ n • p τ) (Ioi 1) := IntegrableOn.congr_fun
    (by simpa only [sub_zero] using h₁ 1 one_pos 0) hp₁ measurableSet_Ioi
  have hpi : IntegrableOn (fun τ ↦ τ ^ n • p τ) (Ioi 0) := hu ▸ hi₀.union hi₁
  have hsplit : ∫ τ in Ioi (0 : ℝ), τ ^ n • p τ =
      (∫ τ in Ioc (0 : ℝ) 1, τ ^ n • g τ) + ∫ τ in Ioi (1 : ℝ), τ ^ n • h τ := by
    rw [← hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₀ hi₁,
      ← setIntegral_congr_fun measurableSet_Ioc hp₀, ← setIntegral_congr_fun measurableSet_Ioi hp₁]
  have hlim : Tendsto (repeatedIntegralAtTop p (n + 1)) (𝓝[>] 0)
      (𝓝 (((-1) ^ (n + 1) / (n ! : ℝ)) • ((∫ τ in Ioc (0 : ℝ) 1, τ ^ n • g τ) +
        ∫ τ in Ioi (1 : ℝ), τ ^ n • h τ))) := by
    have hc := (continuousWithinAt_pow_smul_repeatedIntegralAtTop (g := p) (k := 0) (j := n)
      (by simpa only [pow_zero, one_mul] using hpi)).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
    simp only [pow_zero, one_smul] at hc
    rw [repeatedIntegralAtTop_succ] at hc
    simp only [sub_zero] at hc
    rwa [hsplit] at hc
  have hlog := ((tendsto_integral_sub_pow_div_pow_succ_add_log n one_pos).const_mul
    ((-1) ^ n / (n ! : ℝ))).smul_const c
  refine ((hlim.add hlog).congr' ?_).trans_eq ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    obtain ⟨hqi, hqv⟩ := repeatedIntegralAtTop_indicator_rpow_smul n c ht.1 ht.2.le
    rw [← hq] at hqi hqv
    have hpt : IntegrableOn (fun τ ↦ (τ - t) ^ n • p τ) (Ioi t) :=
      ((h₁ t ht.1 t).add hqi).congr_fun (fun τ _ ↦ (smul_add _ _ _).symm) measurableSet_Ioi
    have hsub := repeatedIntegralAtTop_sub hpt hqi
    simp only [p, add_sub_cancel_right] at hsub
    rw [hsub, hqv, pow_succ]
    module
  · congr 1
    rw [Real.log_one, pow_succ]
    module

/-- For `j ≤ n` and `t > 0`, `t^(n + 1 - j)` times the repeated integral of order `j` of
`τ^{-n-1} c` is the constant `(-1)^j (n - j)! / n! c`. -/
private theorem pow_smul_repeatedIntegralAtTop_rpow_neg_smul [CompleteSpace E] {n j : ℕ} (c : E)
    (hj : j ≤ n) {t : ℝ} (ht : 0 < t) :
    t ^ (n + 1 - j) • repeatedIntegralAtTop (fun τ ↦ τ ^ (-((n : ℝ) + 1)) • c) j t =
      ((-1) ^ j * ((n - j)! : ℝ) / (n ! : ℝ)) • c := by
  rw [repeatedIntegralAtTop_rpow_smul one_pos n c hj ht, smul_smul]
  congr 1
  have he : (j : ℝ) - n - 1 = -((n + 1 - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (hj.trans n.le_succ)]
    push_cast
    ring
  have hs : (-1 : ℝ) ^ (n - j) = (-1) ^ n * (-1) ^ j := by
    rw [← pow_add, ← Nat.sub_add_cancel hj, add_assoc, pow_add, Nat.add_sub_cancel, ← two_mul,
      Even.neg_one_pow (even_two_mul j), mul_one]
  rw [he, Real.rpow_neg ht.le, Real.rpow_natCast, descPochhammer_eval_neg_one,
    descPochhammer_eval_neg_one, hs]
  have : t ^ (n + 1 - j) ≠ 0 := pow_ne_zero _ ht.ne'
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- The coefficients of `c` collected by the induction step sum to a derivative of
`t^μ (log t - γ - ψ(μ + 1))`. -/
private theorem sum_choose_mul_descPochhammer_mul_log {μ : ℝ} (hμ : 0 < μ) (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * (descPochhammer ℝ j).eval μ *
          ((-1) ^ j * ((n - j)! : ℝ) / (n ! : ℝ) * (x ^ μ / Real.Gamma (μ + 1))) +
        (descPochhammer ℝ (n + 1)).eval μ *
          ((-1) ^ n / (n ! : ℝ) * fractionalIntegral μ Real.log x) =
      x ^ (n + 1) * ((-1) ^ n / ((n ! : ℝ) * Real.Gamma (μ + 1)) * iteratedDeriv (n + 1) (fun t ↦
        t ^ μ * (Real.log t - Real.eulerMascheroniConstant - Real.digamma (μ + 1))) x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [fractionalIntegral_def, Real.zero_rpow hμ.ne']
  simp only [sub_sub _ Real.eulerMascheroniConstant]
  simp only [sub_eq_add_neg (Real.log _)]
  rw [Real.iteratedDeriv_succ_rpow_mul_log_add_const _ _ _ hx, fractionalIntegral_log hμ]
  have hpow : x ^ μ = x ^ (n + 1) * x ^ (μ - (n + 1)) := by
    rw [mul_comm, ← Real.rpow_add_natCast hx]
    push_cast
    rw [sub_add_cancel]
  have hsum : ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * (descPochhammer ℝ j).eval μ *
        ((-1) ^ j * ((n - j)! : ℝ) / (n ! : ℝ) * (x ^ μ / Real.Gamma (μ + 1))) =
      (-1) ^ n / ((n ! : ℝ) * Real.Gamma (μ + 1)) * x ^ μ *
        ∑ j ∈ Finset.range (n + 1), (n + 1).choose j * (descPochhammer ℝ j).eval μ *
          ((-1) ^ (n - j) * (n - j)!) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hs : (-1 : ℝ) ^ (j + r) * (-1) ^ r = (-1) ^ j := by
      rw [pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    rw [Nat.add_sub_cancel_left, ← hs]
    field_simp
  rw [hsum, hpow]
  field_simp
  ring

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {a : ℕ → E}

/-! ### The induction step -/

/-- The remainder `f_m(t) = f(t) - ∑_{k<m} a_k t^{-k-1}`. -/
private noncomputable def rem (f : ℝ → E) (a : ℕ → E) (m : ℕ) (t : ℝ) : E :=
  f t - ∑ k ∈ Finset.range m, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k

/-- `f_m` in the form of the statements for general `α`, at `α = 1`. -/
private theorem rem_eq (m : ℕ) : rem f a m =
    fun t : ℝ ↦ f t - ∑ k ∈ Finset.range m, (t : ℂ) ^ (-((k : ℂ) + ((1 : ℝ) : ℂ))) • a k := by
  ext t
  rw [rem, Complex.ofReal_one]

private theorem rem_succ (m : ℕ) (t : ℝ) :
    rem f a (m + 1) t = rem f a m t - t ^ (-((m : ℝ) + 1)) • a m := by
  have h : ((t ^ (-((m : ℝ) + 1)) : ℝ) : ℂ) = (t : ℂ) ^ (-((m : ℂ) + 1)) := by
    have h₁ : -((m : ℝ) + 1) = ((-(m + 1) : ℤ) : ℝ) := by push_cast; ring
    have h₂ : -((m : ℂ) + 1) = ((-(m + 1) : ℤ) : ℂ) := by push_cast; ring
    rw [h₁, h₂, Real.rpow_intCast, Complex.cpow_intCast, Complex.ofReal_zpow]
  rw [← Complex.coe_smul, h, rem, rem, Finset.sum_range_succ, sub_add_eq_sub_sub]

private theorem continuousOn_rem (hfc : ContinuousOn f (Ioi 0)) (m : ℕ) :
    ContinuousOn (rem f a m) (Ioi 0) := by
  induction m with
  | zero => exact hfc.congr fun t _ ↦ by simp [rem]
  | succ m ih =>
    refine (ih.sub ((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).smul
      continuousOn_const)).congr fun t _ ↦ rem_succ m t

private theorem integrableOn_Ioc_pow_smul_rem (hf : LocallyIntegrableOn f (Ici 0)) (m : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ m • rem f a m τ) (Ioc 0 1) := by
  simpa only [rem, Complex.ofReal_one, ← Complex.ofReal_pow, Complex.coe_smul] using
    ((hf.integrableOn_Ioc_of_Ici 1).pow_smul_Ioc m).pow_smul_sub_sum_Ioc (α := 1) (a := a) (j := m)
      (by linarith)

private theorem integrableOn_Ioi_sub_pow_smul_rem (hf : LocallyIntegrableOn f (Ioi 0)) {m : ℕ}
    (hn : rem f a m =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-((m : ℂ) + 1))) {i : ℕ} (hi : i < m) {s : ℝ}
    (hs : 0 < s) (u : ℝ) : IntegrableOn (fun τ ↦ (τ - u) ^ i • rem f a m τ) (Ioi s) := by
  have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  -- `f_m - f = 0 - ∑_{k<m} a_k t^{-k-1}` is the remainder of the function `0`
  have hloc : LocallyIntegrableOn (rem f a m) (Ioi 0) := by
    refine (hf.add ((continuousOn_rem (f := 0) (a := a) continuousOn_const m).locallyIntegrableOn
      measurableSet_Ioi)).congr (ae_of_all _ fun t ↦ ?_)
    simp only [rem, Pi.add_apply, Pi.zero_apply]
    abel
  exact integrableOn_Ioi_sub_pow_smul hloc (b := m + 1)
    (hn.trans_ofReal_cpow_rpow (eventually_gt_atTop 0) (by simp)) (by linarith) hs u

private theorem isBigO_rem_of_succ {n : ℕ}
    (hn : rem f a (n + 1) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + 1))) :
    rem f a n =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-((n : ℂ) + 1)) := by
  rw [rem_eq] at hn ⊢
  rw [← Complex.ofReal_one] at hn ⊢
  exact isBigO_sub_sum_of_succ hn

private theorem integrableOn_Ioi_min_one_pow_mul_pow_smul_rem (hf : LocallyIntegrableOn f (Ici 0))
    {m : ℕ} (hn : rem f a m =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-((m : ℂ) + 1))) {j : ℕ} (hj : j < m) :
    IntegrableOn (fun τ ↦ (min 1 τ ^ (m - j) * τ ^ j) • rem f a m τ) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine ((integrableOn_Ioc_pow_smul_rem (a := a) hf m).congr_fun (fun τ hτ ↦ ?_)
    measurableSet_Ioc).union ((integrableOn_Ioi_sub_pow_smul_rem
      (hf.mono_set Ioi_subset_Ici_self) hn hj one_pos 0).congr_fun
      (fun τ (hτ : 1 < τ) ↦ ?_) measurableSet_Ioi)
  · simp only [min_eq_right hτ.2, ← pow_add, Nat.sub_add_cancel hj.le]
  · simp only [min_eq_left hτ.le, one_pow, one_mul, sub_zero]

/-- For `j ≤ n` and `t > 0`, passing from the remainder `f_n = rem f a n` to `f_{n+1}` subtracts a
constant from `t^(n + 1 - j)` times the repeated integral of order `j`. -/
private theorem pow_smul_repeatedIntegralAtTop_rem_succ [CompleteSpace E]
    (hf : LocallyIntegrableOn f (Ioi 0)) {n : ℕ}
    (hn : rem f a (n + 1) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + 1))) {j : ℕ}
    (hj : j ≤ n) {t : ℝ} (ht : 0 < t) :
    t ^ (n + 1 - j) • repeatedIntegralAtTop (rem f a (n + 1)) j t =
      t ^ (n + 1 - j) • repeatedIntegralAtTop (rem f a n) j t -
        ((-1) ^ j * ((n - j)! : ℝ) / (n ! : ℝ)) • a n := by
  rw [← pow_smul_repeatedIntegralAtTop_rpow_neg_smul (a n) hj ht, ← smul_sub]
  congr 1
  rcases j with _ | j
  · simpa only [repeatedIntegralAtTop_zero] using rem_succ n t
  have h₁ := integrableOn_Ioi_sub_pow_smul_rem hf (isBigO_rem_of_succ hn) hj ht t
  have h₂ := integrableOn_Ioi_sub_pow_smul_rem hf hn (hj.trans n.lt_succ_self.le) ht t
  have hpow : ∀ τ ∈ Ici t, τ ^ (-((n : ℝ) + 1)) • a n = rem f a n τ - rem f a (n + 1) τ :=
    fun τ _ ↦ by rw [rem_succ, sub_sub_cancel]
  rw [repeatedIntegralAtTop_congr hpow, repeatedIntegralAtTop_sub h₁ h₂, sub_sub_cancel]

/-- The antiderivative at the end of the chain of the induction step: the repeated integral of
`f_{n+1}` of order `n + 1` with its logarithm at `0` removed. Its derivative is the repeated
integral of `f_n` of order `n`. -/
private theorem hasDerivAt_repeatedIntegralAtTop_add_log_smul [CompleteSpace E]
    (hfc : ContinuousOn f (Ioi 0)) {n : ℕ}
    (hn : rem f a (n + 1) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + 1)))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ repeatedIntegralAtTop (rem f a (n + 1)) (n + 1) t +
      ((-1) ^ n / (n ! : ℝ) * Real.log t) • a n) (repeatedIntegralAtTop (rem f a n) n t) t := by
  have hf := hfc.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  refine ((hasDerivAt_repeatedIntegralAtTop (continuousOn_rem hfc (n + 1))
    (fun i hi s hs ↦ integrableOn_Ioi_sub_pow_smul_rem hf hn (Nat.lt_succ_of_le hi) hs s)
    ht).add (((Real.hasDerivAt_log ht.ne').const_mul _).smul_const (a n))).congr_deriv ?_
  have h := pow_smul_repeatedIntegralAtTop_rem_succ hf hn le_rfl ht
  rw [Nat.add_sub_cancel_left, pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    mul_one] at h
  refine (smul_right_injective E ht.ne') ?_
  simp only [smul_add, h, smul_smul]
  rw [mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one, sub_add_cancel]

/-- The value at `0` of the antiderivative at the end of the chain of the induction step. -/
private theorem tendsto_repeatedIntegralAtTop_rem_add_log_smul [CompleteSpace E]
    (hf : LocallyIntegrableOn f (Ici 0)) {n : ℕ}
    (hn : rem f a (n + 1) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + 1))) :
    Tendsto (fun t ↦ repeatedIntegralAtTop (rem f a (n + 1)) (n + 1) t +
        ((-1) ^ n / (n ! : ℝ) * Real.log t) • a n) (𝓝[>] 0)
      (𝓝 (((-1) ^ (n + 1) / (n ! : ℝ)) •
        (mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) (n + 1) ((n : ℂ) + 1) +
          (harmonic n : ℝ) • a n))) := by
  rw [mellinContAtTop_natCast_add_one_eq_integral_add
    ((hf.integrableOn_Ioc_of_Ici 1).pow_smul_Ioc n)]
  simp only [← Complex.ofReal_pow, Complex.coe_smul]
  exact tendsto_repeatedIntegralAtTop_add_log_smul (fun t _ ↦ rem_succ (a := a) n t)
    (integrableOn_Ioc_pow_smul_rem hf n)
    fun s hs u ↦ integrableOn_Ioi_sub_pow_smul_rem (hf.mono_set Ioi_subset_Ici_self) hn
      n.lt_succ_self hs u

/-- The sum `δ_m(x) = ∑_{j ≤ m} C(m, j) μ^{(j)} I^μ(t^(m - j) f_{m,j})(x)` of DLMF 2.6.47. -/
private noncomputable def delta (μ : ℝ) (f : ℝ → E) (a : ℕ → E) (m : ℕ) (x : ℝ) : E :=
  ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℝ) * (descPochhammer ℝ j).eval μ) •
    fractionalIntegral μ (fun t ↦ t ^ (m - j) • repeatedIntegralAtTop (rem f a m) j t) x

private theorem intervalIntegrable_rem {μ : ℝ} (hμ : 0 < μ) (hf : LocallyIntegrableOn f (Ici 0))
    (hfc : ContinuousOn f (Ioi 0)) (m j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t ↦ (x - t) ^ (μ - 1) • t ^ (m - j) •
      repeatedIntegralAtTop (rem f a m) j t) volume 0 x := by
  rw [rem_eq]
  exact intervalIntegrable_rpow_sub_smul_pow_smul_repeatedIntegralAtTop hμ one_lt_two hf hfc m j hx

/-- The chain of antiderivatives of the induction step: the repeated integrals of `f_n` up to order
`n`, and at order `n + 1` that of `f_{n+1}` with its logarithm at `0` removed and with its limit as
value at `0`. -/
private noncomputable def chain (f : ℝ → E) (a : ℕ → E) (n : ℕ) : ℕ → ℝ → E :=
  Function.update (repeatedIntegralAtTop (rem f a n)) (n + 1) (Function.update
    (fun t ↦ repeatedIntegralAtTop (rem f a (n + 1)) (n + 1) t +
      ((-1) ^ n / (n ! : ℝ) * Real.log t) • a n) 0
    (((-1) ^ (n + 1) / (n ! : ℝ)) •
      (mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) (n + 1) ((n : ℂ) + 1) + (harmonic n : ℝ) • a n)))

private theorem chain_of_le {n j : ℕ} (hj : j ≤ n) :
    chain f a n j = repeatedIntegralAtTop (rem f a n) j :=
  Function.update_of_ne (Nat.lt_succ_of_le hj).ne _ _

private theorem chain_succ (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    chain f a n (n + 1) t = repeatedIntegralAtTop (rem f a (n + 1)) (n + 1) t +
      ((-1) ^ n / (n ! : ℝ) * Real.log t) • a n := by
  rw [chain, Function.update_self, Function.update_of_ne ht]

private theorem chain_succ_zero (n : ℕ) : chain f a n (n + 1) 0 =
    ((-1) ^ (n + 1) / (n ! : ℝ)) •
      (mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) (n + 1) ((n : ℂ) + 1) +
        (harmonic n : ℝ) • a n) := by
  rw [chain, Function.update_self, Function.update_self]

private theorem hasDerivAt_chain [CompleteSpace E] (hfc : ContinuousOn f (Ioi 0)) {n : ℕ}
    (hn : rem f a (n + 1) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + 1))) {j : ℕ}
    (hj : j ≤ n) {t : ℝ} (ht : 0 < t) : HasDerivAt (chain f a n (j + 1)) (chain f a n j t) t := by
  rw [chain_of_le hj]
  rcases hj.lt_or_eq with hj | rfl
  · rw [chain_of_le hj]
    exact hasDerivAt_repeatedIntegralAtTop (continuousOn_rem hfc n)
      (fun i hi s hs ↦ integrableOn_Ioi_sub_pow_smul_rem
        (hfc.locallyIntegrableOn measurableSet_Ioi) (isBigO_rem_of_succ hn) (hi.trans_lt hj) hs s)
      ht
  · refine (hasDerivAt_repeatedIntegralAtTop_add_log_smul hfc hn ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact chain_succ j (ne_of_gt hs)

/-- The boundary terms of the integration by parts along the chain are continuous on `[0, ∞)`, and
the terms of order `n + 1` converge. -/
private theorem continuousOn_chain_and_intervalIntegrable_chain [CompleteSpace E] {μ : ℝ}
    (hμ : 0 < μ) (hf : LocallyIntegrableOn f (Ici 0)) (hfc : ContinuousOn f (Ioi 0)) {n : ℕ}
    (hn : rem f a (n + 1) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + 1))) {x : ℝ}
    (hx : 0 < x) :
    (∀ j ≤ n, ContinuousOn (fun t ↦ t ^ (n - j) • chain f a n (j + 1) t) (Ici 0)) ∧
      ∀ j ≤ n + 1, IntervalIntegrable
        (fun t ↦ (x - t) ^ (μ - 1) • t ^ (n + 1 - j) • chain f a n j t) volume 0 x := by
  have hcont : ∀ j ≤ n, ContinuousOn (fun t ↦ t ^ (n - j) • chain f a n (j + 1) t) (Ici 0) := by
    intro j hj t ht
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht0
    · rcases hj.lt_or_eq with hj | rfl
      · rw [chain_of_le hj]
        exact continuousWithinAt_pow_smul_repeatedIntegralAtTop
          (integrableOn_Ioi_min_one_pow_mul_pow_smul_rem hf (isBigO_rem_of_succ hn) hj)
      · simp only [Nat.sub_self, pow_zero, one_smul, chain, Function.update_self]
        rw [continuousWithinAt_update_same, Ici_sdiff_left]
        exact tendsto_repeatedIntegralAtTop_rem_add_log_smul hf hn
    · exact ((continuous_pow _).continuousAt.smul
        (hasDerivAt_chain hfc hn hj ht0).continuousAt).continuousWithinAt
  refine ⟨hcont, fun j hj ↦ ?_⟩
  rcases hj.lt_or_eq with hj | rfl
  · have hj : j ≤ n := Nat.lt_succ_iff.mp hj
    refine ((intervalIntegrable_rem (a := a) hμ hf hfc n j hx.le).continuousOn_smul
      (continuousOn_id (s := uIcc 0 x))).congr fun t _ ↦ ?_
    simp only [chain_of_le hj, Nat.sub_add_comm hj, pow_succ', id, mul_smul,
      smul_comm t ((x - t) ^ (μ - 1))]
  · have hc := hcont n le_rfl
    simp only [Nat.sub_self] at hc ⊢
    exact intervalIntegrable_rpow_sub_smul_of_continuousOn hμ hx
      (hc.locallyIntegrableOn measurableSet_Ici) (hc.mono Ioi_subset_Ici_self)

/-- Integration by parts along the chain: the sum of order `n + 1` is `x δ_n(x)` plus the boundary
term at `0`. -/
private theorem sum_fractionalIntegral_chain [CompleteSpace E] {μ : ℝ} (hμ : 0 < μ)
    (hf : LocallyIntegrableOn f (Ici 0)) (hfc : ContinuousOn f (Ioi 0)) {n : ℕ}
    (hn : rem f a (n + 1) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + 1))) {x : ℝ}
    (hx : 0 < x) :
    ∑ j ∈ Finset.range (n + 2), (((n + 1).choose j : ℝ) * (descPochhammer ℝ j).eval μ) •
        fractionalIntegral μ (fun t ↦ t ^ (n + 1 - j) • chain f a n j t) x =
      x • delta μ f a n x + ((Real.Gamma μ)⁻¹ * (descPochhammer ℝ n).eval (μ - 1) * x ^ μ) •
        ((-1) ^ (n + 1) / (n ! : ℝ)) •
          (mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) (n + 1) ((n : ℂ) + 1) +
            (harmonic n : ℝ) • a n) := by
  obtain ⟨hcont, hint⟩ := continuousOn_chain_and_intervalIntegrable_chain hμ hf hfc hn hx
  rw [sum_choose_mul_descPochhammer_smul_fractionalIntegral_succ hμ hx
    (fun j hj t ht ↦ hasDerivAt_chain hfc hn hj ht.1)
    (fun j hj ↦ (hcont j hj).mono Icc_subset_Ici_self) hint
    (fun j hj ↦ by simpa only [chain_of_le hj] using intervalIntegrable_rem hμ hf hfc n j hx.le),
    chain_succ_zero, delta]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [chain_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- The induction step for `TauCeti.fractionalIntegral_eq_log`. -/
private theorem delta_succ [CompleteSpace E] {μ : ℝ} (hμ : 0 < μ)
    (hf : LocallyIntegrableOn f (Ici 0)) (hfc : ContinuousOn f (Ioi 0)) {n : ℕ}
    (hn : rem f a (n + 1) =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-(((n + 1 : ℕ) : ℂ) + 1))) {x : ℝ}
    (hx : 0 < x) :
    delta μ f a (n + 1) x = x • delta μ f a n x +
      ((Real.Gamma μ)⁻¹ * (descPochhammer ℝ n).eval (μ - 1) * x ^ μ) •
        ((-1) ^ (n + 1) / (n ! : ℝ)) •
          (mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) (n + 1) ((n : ℂ) + 1) +
            (harmonic n : ℝ) • a n) -
      (x ^ (n + 1) * ((-1) ^ n / ((n ! : ℝ) * Real.Gamma (μ + 1)) * iteratedDeriv (n + 1)
        (fun t ↦ t ^ μ * (Real.log t - Real.eulerMascheroniConstant - Real.digamma (μ + 1))) x)) •
          a n := by
  have hint := (continuousOn_chain_and_intervalIntegrable_chain hμ hf hfc hn hx).2
  -- the terms of `δ_{n+1}` are those of the chain minus multiples of `a_n`
  have hterm : ∀ j ∈ Finset.range (n + 1), fractionalIntegral μ (fun t ↦ t ^ (n + 1 - j) •
        repeatedIntegralAtTop (rem f a (n + 1)) j t) x =
      fractionalIntegral μ (fun t ↦ t ^ (n + 1 - j) • chain f a n j t) x -
        ((-1) ^ j * ((n - j)! : ℝ) / (n ! : ℝ) * (x ^ μ / Real.Gamma (μ + 1))) • a n := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_comm, mul_smul, ← fractionalIntegral_const hμ, ← fractionalIntegral_sub
      (hint j (hjn.trans n.le_succ)) (intervalIntegrable_rpow_sub_smul_of_continuousOn hμ hx
        ((locallyIntegrable_const _).locallyIntegrableOn _) continuousOn_const),
      chain_of_le hjn]
    exact fractionalIntegral_congr hx.le fun t ht ↦
      pow_smul_repeatedIntegralAtTop_rem_succ (hf.mono_set Ioi_subset_Ici_self) hn hjn ht.1
  have hlog : IntervalIntegrable
      (fun t ↦ (x - t) ^ (μ - 1) • (((-1) ^ n / (n ! : ℝ)) • Real.log t) • a n) volume 0 x := by
    refine intervalIntegrable_rpow_sub_smul hμ (half_pos hx) (half_lt_self hx) ?_ ?_
    · exact ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := x / 2)).1.smul
        ((-1) ^ n / (n ! : ℝ))).smul_const (a n)
    · exact ((Real.continuousOn_log.mono fun t (ht : t ∈ Icc (x / 2) x) ↦
        ((half_pos hx).trans_le ht.1).ne').const_smul ((-1) ^ n / (n ! : ℝ))).smul
          continuousOn_const
  have hlast : fractionalIntegral μ (fun t ↦ t ^ (n + 1 - (n + 1)) •
        repeatedIntegralAtTop (rem f a (n + 1)) (n + 1) t) x =
      fractionalIntegral μ (fun t ↦ t ^ (n + 1 - (n + 1)) • chain f a n (n + 1) t) x -
        ((-1) ^ n / (n ! : ℝ) * fractionalIntegral μ Real.log x) • a n := by
    rw [← smul_eq_mul, ← fractionalIntegral_smul, ← fractionalIntegral_smul_const,
      ← fractionalIntegral_sub (hint (n + 1) le_rfl) hlog]
    refine fractionalIntegral_congr hx.le fun t ht ↦ ?_
    simp only [Nat.sub_self, pow_zero, one_smul, chain_succ n ht.1.ne', smul_eq_mul,
      add_sub_cancel_right]
  rw [← sum_choose_mul_descPochhammer_mul_log hμ n x, delta,
    ← sum_fractionalIntegral_chain hμ hf hfc hn hx,
    Finset.sum_range_succ, hlast, Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj],
    Finset.sum_range_succ (fun j ↦
      (_ : ℝ) • fractionalIntegral μ (fun t ↦ _ • chain _ _ n j t) x)]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, Nat.choose_self,
    Nat.cast_one, one_mul]
  module

/-! ### The expansion -/

/-- The expansion in the form proved by induction. -/
private theorem fractionalIntegral_eq_log_aux [CompleteSpace E] {μ : ℝ} (hμ : 0 < μ)
    (hf : LocallyIntegrableOn f (Ici 0)) (hfc : ContinuousOn f (Ioi 0)) {n : ℕ}
    (hn : rem f a n =O[atTop] fun t : ℝ ↦ (t : ℂ) ^ (-((n : ℂ) + 1))) {x : ℝ} (hx : 0 < x) :
    fractionalIntegral μ f x =
      ∑ s ∈ Finset.range n, ((-1) ^ s / ((s ! : ℝ) * Real.Gamma (μ + 1)) *
          iteratedDeriv (s + 1) (fun t ↦ t ^ μ *
            (Real.log t - Real.eulerMascheroniConstant - Real.digamma (μ + 1))) x) • a s +
        ∑ s ∈ Finset.range n, ((-1) ^ s / (s ! : ℝ) * (Real.Gamma (μ - s))⁻¹ * x ^ (μ - s - 1)) •
          (mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) n ((s : ℂ) + 1) + (harmonic s : ℝ) • a s) +
        (x ^ n)⁻¹ • delta μ f a n x := by
  induction n with
  | zero =>
    simp [delta, rem]
  | succ n ih =>
    have hn' := isBigO_rem_of_succ hn
    have hM : ∑ s ∈ Finset.range n,
        ((-1) ^ s / (s ! : ℝ) * (Real.Gamma (μ - s))⁻¹ * x ^ (μ - s - 1)) •
          (mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) (n + 1) ((s : ℂ) + 1) +
            (harmonic s : ℝ) • a s) =
        ∑ s ∈ Finset.range n,
          ((-1) ^ s / (s ! : ℝ) * (Real.Gamma (μ - s))⁻¹ * x ^ (μ - s - 1)) •
            (mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) n ((s : ℂ) + 1) +
              (harmonic s : ℝ) • a s) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have h := mellinContAtTop_succ_natCast_add_one (α := 1) (a := a) one_pos
          (hf.mono_set Ioi_subset_Ici_self) (by simpa only [rem_eq, Complex.ofReal_one] using hn')
          (Finset.mem_range.mp hs)
        rw [Complex.ofReal_one] at h
        rw [h]
    have hpow : x ^ (μ - n - 1) = x ^ μ / x ^ (n + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hx]
      push_cast
      ring_nf
    rw [ih hn', Finset.sum_range_succ, Finset.sum_range_succ, hM, delta_succ hμ hf hfc hn hx,
      Real.inv_Gamma_sub_natCast μ n, hpow]
    match_scalars <;> field_simp <;> ring

/-- **Expansion of fractional integrals** (DLMF 2.6.46, `α = 1`). Let `μ > 0`, and let `f` be
locally integrable on `[0, ∞)` and continuous on `(0, ∞)`, with
`f(t) - ∑_{k<n} a_k t^{-k-1} = O(t^{-n-1})` as `t → +∞`. Then for every `x > 0`

`I^μ f(x) = ∑_{s<n} (-1)^s a_s / (s! Γ(μ + 1)) (d/dx)^(s+1) (x^μ (log x - γ - ψ(μ + 1)))
  + ∑_{s<n} (-1)^s / s! (𝓜f(s + 1) + H_s a_s) / Γ(μ - s) x^(μ - s - 1) + x⁻ⁿ δ_n(x)`,

`δ_n(x) = ∑_{j ≤ n} C(n, j) Γ(μ + 1) / Γ(μ + 1 - j) I^μ(t^(n - j) f_{n,j})(x)` (DLMF 2.6.47),

where `f_n(t) = f(t) - ∑_{k<n} a_k t^{-k-1}`, `f_{n,j}` is its `j`-th repeated integral from `+∞`
(`TauCeti.repeatedIntegralAtTop`), `H_s` is the harmonic number, and `𝓜f(s + 1)` stands for
`mellinContAtTop f a (k ↦ k + 1) n (s + 1)`, the finite part of the continued Mellin transform at
its candidate pole `s + 1` (`TauCeti.tendsto_mellinContAtTop_natCast_add_one_add_inv_smul`). In the
notation of DLMF 2.6.21, `d_{s+1} = (-1)^(s+1) / s! (𝓜f(s + 1) + H_s a_s)`, so the second sum is
`-∑_{s=1}^n d_s / Γ(μ + 1 - s) x^(μ - s)`. The derivatives are evaluated in
`Real.iteratedDeriv_succ_rpow_mul_log_add_const`. Reciprocal Gamma factors are `(Real.Gamma _)⁻¹`,
which vanish at the poles, so the identity holds for every `μ > 0`, integers included. The integrals
on both sides converge absolutely (`TauCeti.intervalIntegrable_rpow_sub_smul_of_continuousOn` and
`TauCeti.intervalIntegrable_rpow_sub_smul_pow_smul_repeatedIntegralAtTop`). -/
theorem fractionalIntegral_eq_log [CompleteSpace E] {μ : ℝ} (hμ : 0 < μ)
    (hf : LocallyIntegrableOn f (Ici 0)) (hfc : ContinuousOn f (Ioi 0)) {n : ℕ}
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-((n : ℂ) + 1)))
    {x : ℝ} (hx : 0 < x) :
    fractionalIntegral μ f x =
      ∑ s ∈ Finset.range n, ((-1) ^ s / ((s ! : ℝ) * Real.Gamma (μ + 1)) *
          iteratedDeriv (s + 1) (fun t ↦ t ^ μ *
            (Real.log t - Real.eulerMascheroniConstant - Real.digamma (μ + 1))) x) • a s +
        ∑ s ∈ Finset.range n, ((-1) ^ s / (s ! : ℝ) * (Real.Gamma (μ - s))⁻¹ * x ^ (μ - s - 1)) •
          (mellinContAtTop f a (fun k ↦ (k : ℂ) + 1) n ((s : ℂ) + 1) + (harmonic s : ℝ) • a s) +
        (x ^ n)⁻¹ • ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * Real.Gamma (μ + 1) * (Real.Gamma (μ + 1 - j))⁻¹) •
            fractionalIntegral μ (fun t ↦ t ^ (n - j) • repeatedIntegralAtTop
              (fun t ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k) j t) x := by
  have hΓ : Real.Gamma (μ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hrem : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-((k : ℂ) + 1)) • a k) =
      rem f a n := funext fun t ↦ by rw [rem]
  rw [hrem] at hn ⊢
  rw [fractionalIntegral_eq_log_aux hμ hf hfc hn hx, delta]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.inv_Gamma_sub_natCast (μ + 1) j, add_sub_cancel_right]
  field_simp

end Complex

end TauCeti
