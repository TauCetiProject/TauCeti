/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Scaled, split and subtracted Euler integrals

Four transforms of Euler's integral `Γ(z) = ∫₀^∞ t^{z-1} e^{-t} dt` (DLMF 5.9.1–5.9.5):

* the scaled integral `∫₀^∞ exp(-z t^μ) t^{ν-1} dt = μ⁻¹ Γ(ν/μ) z^{-ν/μ}` for real `μ > 0`,
  `Re ν > 0`, `Re z > 0` (DLMF 5.9.1), from the complex-rate Gamma integral by `u = t^μ`;
* the two-sided integral `∫_ℝ |t|^{2z-1} e^{-ct²} dt = c^{-z} Γ(z)` (DLMF 5.9.3);
* Prym's decomposition `Γ(z) = ∫₁^∞ t^{z-1} e^{-t} dt + ∑ₖ (-1)ᵏ/((z + k) k!)` for `z` off the
  poles (DLMF 5.9.4): for `Re z > 0` this is Euler's integral split at `1` with the exponential
  series integrated termwise on `(0, 1]`; both terms satisfy `F(z + 1) = z F(z)` up to the
  constant `e⁻¹` with opposite signs, so the sum obeys the recursion of `Γ`;
* the Cauchy–Saalschütz integral `Γ(z) = ∫₀^∞ t^{z-1} (e^{-t} - ∑_{k ≤ n} (-t)ᵏ/k!) dt` in the
  strip `-n - 1 < Re z < -n` (DLMF 5.9.5), from Prym's decomposition: on `(1, ∞)` each power
  `t^{z+k-1}`, `k ≤ n`, integrates to `-1/(z + k)`, and on `(0, 1]` the tail of the exponential
  series integrates to the remaining terms of Prym's series.

## Main results

* `TauCeti.integral_comp_abs_eq_two_smul`: `∫ f |x| dx = 2 • ∫₀^∞ f`, for vector-valued `f`.
* `Complex.integral_Ioi_exp_neg_mul_rpow`: DLMF 5.9.1.
* `Complex.integral_abs_cpow_mul_exp_neg_sq`: DLMF 5.9.3.
* `Complex.summable_neg_one_pow_div_add_mul_factorial`,
  `Complex.integrableOn_cpow_mul_exp_neg_Ioi_one`: the two parts of Prym's decomposition
  converge for every `z`.
* `Complex.integral_Ioi_one_cpow_mul_exp_neg_add_one`,
  `Complex.mul_tsum_neg_one_pow_div_add_mul_factorial`: the two parts of Prym's decomposition
  satisfy the recursion of `Γ` up to `±e⁻¹`.
* `Complex.Gamma_eq_integral_Ioi_one_add_tsum`: Prym's decomposition, DLMF 5.9.4.
* `Complex.Gamma_eq_integral_exp_sub_taylor`: the Cauchy–Saalschütz integral, DLMF 5.9.5.

## References

* NIST Digital Library of Mathematical Functions, §5.9, <https://dlmf.nist.gov/5.9>.
* N. M. Temme, *Special Functions*, Wiley, 1996, §3.2.1, p. 43 and §3.2.2, pp. 44–45.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., 1927, §12.21, p. 243.

The proofs are adapted from B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>
(`DLMF/Gamma/IntegralRepresentations/PrymAndOscillatory.lean` and `HankelAndGaussian.lean`).
-/

public section

noncomputable section

open MeasureTheory Set Filter

open scoped Topology Nat

namespace TauCeti

/-- The integral over `ℝ` of `x ↦ f |x|` is twice the integral of `f` over `(0, ∞)`, for a
function `f` with values in any real Banach space (Mathlib's `integral_comp_abs` is the
real-valued case). -/
theorem integral_comp_abs_eq_two_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} : ∫ x, f |x| = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
  have eq : ∫ x in Ioi (0 : ℝ), f |x| = ∫ x in Ioi (0 : ℝ), f x :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => by rw [abs_of_pos hx]
  by_cases hf : IntegrableOn (fun x => f |x|) (Ioi 0)
  · have int_Iic : IntegrableOn (fun x => f |x|) (Iic 0) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact hf
    calc ∫ x, f |x| = (∫ x in Iic 0, f |x|) + ∫ x in Ioi 0, f |x| := by
          rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi int_Iic hf,
            Iic_union_Ioi, Measure.restrict_univ]
      _ = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
          rw [two_smul, eq, ← neg_zero, ← integral_comp_neg_Iic, neg_zero]
          congr 1
          exact setIntegral_congr_fun measurableSet_Iic fun x (hx : x ≤ 0) => by
            rw [abs_of_nonpos hx]
  · rw [← eq, integral_undef hf, integral_undef fun h => hf h.integrableOn, smul_zero]

end TauCeti

namespace Complex

/-- **The scaled Euler integral** (DLMF 5.9.1): for real `μ > 0`, `Re ν > 0` and `Re z > 0`,
`∫₀^∞ exp(-z t^μ) t^{ν-1} dt = μ⁻¹ Γ(ν/μ) z^{-ν/μ}`. -/
theorem integral_Ioi_exp_neg_mul_rpow {μ : ℝ} (hμ : 0 < μ) {ν z : ℂ} (hν : 0 < ν.re)
    (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), exp (-z * (t : ℂ) ^ (μ : ℂ)) * (t : ℂ) ^ (ν - 1) =
      1 / μ * Gamma (ν / μ) * z ^ (-(ν / μ)) := by
  have hνμ : 0 < (ν / μ).re := by rw [div_ofReal_re]; exact div_pos hν hμ
  have hμ0 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  rw [mul_assoc, ← integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hνμ hz,
    ← integral_comp_rpow_Ioi_of_pos hμ
      (g := fun y : ℝ => (y : ℂ) ^ (ν / μ - 1) * exp (-(z * y))), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hlog : (log (t : ℂ) * μ).im = 0 := by rw [← ofReal_log ht.le, ← ofReal_mul, ofReal_im]
  -- `(t^μ)^{ν/μ - 1} = t^{ν - μ}` and `t^{μ-1} t^{ν-μ} = t^{ν-1}`
  have hpow : ((t ^ μ : ℝ) : ℂ) ^ (ν / μ - 1) = (t : ℂ) ^ (ν - μ) := by
    rw [ofReal_cpow ht.le, ← cpow_mul _ (by rw [hlog]; linarith [Real.pi_pos])
      (by rw [hlog]; exact Real.pi_pos.le)]
    congr 1
    field_simp
  have hadd : (t : ℂ) ^ ((μ - 1 : ℝ) : ℂ) * (t : ℂ) ^ (ν - μ) = (t : ℂ) ^ (ν - 1) := by
    rw [← cpow_add _ _ ht0]
    push_cast
    ring_nf
  rw [real_smul, hpow, ofReal_mul, ofReal_cpow ht.le, ofReal_cpow ht.le, ← hadd]
  field_simp

/-- **The two-sided Gaussian Euler integral** (DLMF 5.9.3): for real `c > 0` and `Re z > 0`,
`∫_ℝ |t|^{2z-1} e^{-ct²} dt = c^{-z} Γ(z)`. -/
theorem integral_abs_cpow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ, ((|t| : ℝ) : ℂ) ^ (2 * z - 1) * Real.exp (-c * t ^ 2) = (c : ℂ) ^ (-z) * Gamma z := by
  have h := integral_Ioi_exp_neg_mul_rpow two_pos (ν := 2 * z) (z := c) (by simpa using hz)
    (by simpa using hc)
  rw [show 2 * z / ((2 : ℝ) : ℂ) = z by push_cast; ring] at h
  have habs := TauCeti.integral_comp_abs_eq_two_smul
    (f := fun y : ℝ => (y : ℂ) ^ (2 * z - 1) * (Real.exp (-c * y ^ 2) : ℂ))
  simp only [sq_abs] at habs
  rw [habs,
    setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ =>
      exp (-c * (t : ℂ) ^ ((2 : ℝ) : ℂ)) * (t : ℂ) ^ (2 * z - 1)) fun t _ => by
        simp only [ofReal_exp, ofReal_mul, ofReal_neg, ofReal_pow, ofReal_ofNat, cpow_ofNat]
        ring,
    h, real_smul]
  push_cast
  ring

/-! ### Prym's decomposition -/

/-- Prym's series `∑ₖ (-1)ᵏ/((z + k) k!)` converges for every `z` (with the junk value `0` for
the term `k = -z` when `z` is a nonpositive integer). -/
theorem summable_neg_one_pow_div_add_mul_factorial (z : ℂ) :
    Summable fun k : ℕ => (-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ)) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k => 1 ^ k / (k ! : ℝ))
    (Real.summable_pow_div_factorial 1) ?_
  filter_upwards [eventually_ge_atTop (⌈‖z‖⌉₊ + 1)] with k hk
  have hk' : ‖z‖ + 1 ≤ k := by
    have h₁ := Nat.le_ceil ‖z‖
    have h₂ : ((⌈‖z‖⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h₂
    linarith
  have h1 : 1 ≤ ‖z + k‖ := by
    have := norm_sub_norm_le (k : ℂ) (-z)
    rw [norm_neg, norm_natCast, sub_neg_eq_add, add_comm] at this
    linarith
  have hf : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_natCast,
    div_le_div_iff₀ (by positivity) hf]
  nlinarith

/-- The upper part `t ↦ t^{z-1} e^{-t}` of Euler's integral is integrable on `(1, ∞)` for every
`z`. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi_one (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * Real.exp (-t)) (Ioi 1) := by
  have hG := (Real.GammaIntegral_convergent (lt_max_of_lt_right one_pos : 0 < max z.re 1)).mono_set
    (Ioi_subset_Ioi zero_le_one)
  refine hG.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  · refine ContinuousOn.aestronglyMeasurable (fun t (ht : 1 < t) => ?_) measurableSet_Ioi
    exact ((continuousAt_ofReal_cpow_const t (z - 1) (Or.inr (by positivity))).mul
      (by fun_prop : Continuous fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)).continuousAt)
      |>.continuousWithinAt
  · have ht' : (1 : ℝ) < t := ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht'), norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, sub_re, one_re, mul_comm]
    gcongr
    · exact ht'.le
    · exact le_max_left _ _

/-- The recursion of the upper part of Euler's integral: for every `z`,
`∫₁^∞ t^z e^{-t} dt = e⁻¹ + z ∫₁^∞ t^{z-1} e^{-t} dt`, by parts. -/
theorem integral_Ioi_one_cpow_mul_exp_neg_add_one (z : ℂ) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z + 1 - 1) * Real.exp (-t) =
      Real.exp (-1) + z * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * Real.exp (-t) := by
  have hu (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (t : ℂ) ^ (z - 1)) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).cpow_const (c := z)
      (by simpa using zero_lt_one.trans ht)).comp_ofReal
  have hv (t : ℝ) (_ : t ∈ Ioi (1 : ℝ)) :
      HasDerivAt (fun t : ℝ => -((Real.exp (-t) : ℝ) : ℂ)) ((Real.exp (-t) : ℝ) : ℂ) t := by
    refine (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).ofReal_comp.neg).congr_deriv ?_
    simp
  have hc : ContinuousAt (fun t : ℝ => (t : ℂ) ^ z * -((Real.exp (-t) : ℝ) : ℂ)) 1 :=
    (continuousAt_ofReal_cpow_const 1 z (Or.inr one_ne_zero)).mul (by fun_prop)
  have hinfty : Tendsto (fun t : ℝ => (t : ℂ) ^ z * -((Real.exp (-t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero z.re 1 one_pos).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv
    (IntegrableOn.congr_fun (integrableOn_cpow_mul_exp_neg_Ioi_one (z + 1))
      (fun t _ => by simp) measurableSet_Ioi)
    (IntegrableOn.congr_fun ((integrableOn_cpow_mul_exp_neg_Ioi_one z).const_mul (-z))
      (fun t _ => by simp only [Pi.mul_apply]; ring) measurableSet_Ioi)
    (hc.tendsto.mono_left nhdsWithin_le_nhds) hinfty
  rw [add_sub_cancel_right, h, ofReal_one, one_cpow, one_mul, sub_neg_eq_add, zero_add,
    ← integral_const_mul, sub_eq_add_neg, ← integral_neg]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring

/-- The recursion of Prym's series `S(z) = ∑ₖ (-1)ᵏ/((z + k) k!)`: `z S(z) = e⁻¹ + S(z + 1)` for
`z ∉ {0, -1, -2, …}`. -/
theorem mul_tsum_neg_one_pow_div_add_mul_factorial {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    z * ∑' k : ℕ, (-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ)) =
      Real.exp (-1) + ∑' k : ℕ, (-1 : ℂ) ^ k / ((z + 1 + k) * (k ! : ℂ)) := by
  have hzk (k : ℕ) : z + k ≠ 0 := fun h => hz k (eq_neg_of_add_eq_zero_left h)
  have hexp : HasSum (fun k : ℕ => (-1 : ℂ) ^ k / (k ! : ℂ)) (Real.exp (-1)) := by
    rw [ofReal_exp, ofReal_neg, ofReal_one, exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℂ)
  set g : ℕ → ℂ := fun k => (-1 : ℂ) ^ k * k / ((z + k) * (k ! : ℂ)) with hg
  have hsplit (k : ℕ) :
      z * ((-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ))) = (-1 : ℂ) ^ k / (k ! : ℂ) - g k := by
    have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have := hzk k
    simp only [hg]
    field_simp
    ring
  have hgs : Summable g := by
    have h1 := (summable_neg_one_pow_div_add_mul_factorial z).mul_left z
    simp_rw [hsplit] at h1
    simpa using hexp.summable.sub h1
  have hg0 (j : ℕ) : g (j + 1) = -((-1 : ℂ) ^ j / ((z + 1 + j) * (j ! : ℂ))) := by
    have hf : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hzj : z + 1 + j ≠ 0 := by
      have := hzk (j + 1); push_cast at this; rwa [add_assoc, add_comm (1 : ℂ)]
    simp only [hg, Nat.factorial_succ]
    push_cast
    rw [show z + (j + 1) = z + 1 + j by ring]
    field_simp
    ring
  have hgsum : ∑' k, g k = -∑' k : ℕ, (-1 : ℂ) ^ k / ((z + 1 + k) * (k ! : ℂ)) := by
    rw [hgs.tsum_eq_zero_add, ← tsum_neg]
    simp only [hg, Nat.cast_zero, mul_zero, zero_div, zero_add]
    exact tsum_congr hg0
  rw [← tsum_mul_left]
  simp_rw [hsplit]
  rw [hexp.summable.tsum_sub hgs, hexp.tsum_eq, hgsum, sub_neg_eq_add]

/-- The `k`-th term `(-1)ᵏ t^{z+k-1}/k!` of the expansion of `t^{z-1} e^{-t}` is integrable on
`(0, 1]` with integral `(-1)ᵏ/((z + k) k!)` and integral of the norm `1/(k! Re(z + k))`, for
`Re (z + k) > 0`. -/
private theorem integral_prym_term {z : ℂ} {k : ℕ} (hk : 0 < (z + k).re) :
    IntegrableOn (fun t : ℝ => (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1)) (Ioc 0 1) ∧
      ∫ t in Ioc (0 : ℝ) 1, (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1) =
        (-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ)) ∧
      ∫ t in Ioc (0 : ℝ) 1, ‖(-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1)‖ =
        1 / (k ! * (z + k).re) := by
  have hre : -1 < (z + k - 1).re := by simp only [sub_re, one_re]; linarith
  have hk' : 0 < z.re + k := by simpa using hk
  have hzk : z + k ≠ 0 := fun h => by rw [h, zero_re] at hk; exact lt_irrefl _ hk
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) hre).const_mul
      ((-1 : ℂ) ^ k / (k ! : ℂ))
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl hre), sub_add_cancel, ofReal_one, one_cpow, ofReal_zero,
      zero_cpow hzk, sub_zero]
    field_simp
  · rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t => 1 / (k ! : ℝ) * t ^ (z.re + k - 1))
        fun t ht => by
          rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_natCast,
            norm_cpow_eq_rpow_re_of_pos ht.1]
          simp,
      integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
      Real.zero_rpow hk'.ne', sub_zero]
    simp only [add_re, natCast_re]
    field_simp

/-- Termwise integration of the tail `∑_{k ≥ m} (-1)ᵏ t^{z+k-1}/k!` over `(0, 1]`, for
`Re z + m > 0`. -/
private theorem integral_tsum_prym_term {z : ℂ} {m : ℕ} (hm : 0 < z.re + m) :
    ∫ t in Ioc (0 : ℝ) 1, ∑' j : ℕ,
        (-1 : ℂ) ^ (j + m) / (j + m)! * (t : ℂ) ^ (z + ((j + m : ℕ) : ℂ) - 1) =
      ∑' j : ℕ, (-1 : ℂ) ^ (j + m) / ((z + (j + m : ℕ)) * (j + m)!) := by
  have hk (j : ℕ) : 0 < (z + (j + m : ℕ)).re := by
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    simp only [add_re, natCast_re, Nat.cast_add]
    linarith
  have hsum : Summable fun j : ℕ => ∫ t in Ioc (0 : ℝ) 1,
      ‖(-1 : ℂ) ^ (j + m) / (j + m)! * (t : ℂ) ^ (z + (j + m : ℕ) - 1)‖ := by
    simp_rw [(integral_prym_term (hk _)).2.2]
    refine Summable.of_nonneg_of_le (fun j => by have := hk j; positivity) (fun j => ?_)
      ((Real.summable_pow_div_factorial 1).mul_left (1 / (z.re + m)))
    have hf' : (j ! : ℝ) ≤ (j + m)! := by exact_mod_cast Nat.factorial_le (Nat.le_add_right j m)
    have hre : z.re + m ≤ (z + (j + m : ℕ)).re := by
      have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      simp only [add_re, natCast_re, Nat.cast_add]
      linarith
    rw [one_pow, div_mul_div_comm, one_mul, one_div_le_one_div (by have := hk j; positivity)
      (by positivity)]
    nlinarith [mul_le_mul hf' hre hm.le (by positivity : (0 : ℝ) ≤ (j + m)!)]
  rw [← integral_tsum_of_summable_integral_norm (fun j => (integral_prym_term (hk j)).1) hsum]
  exact tsum_congr fun j => by simpa using (integral_prym_term (hk j)).2.1

/-- The exponential series times a power: `t^{z-1} e^{-t} = ∑ₖ (-1)ᵏ t^{z+k-1}/k!` for `t > 0`
and every `z`. -/
theorem hasSum_cpow_mul_exp_neg (z : ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1))
      ((t : ℂ) ^ (z - 1) * Real.exp (-t)) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hexp : HasSum (fun k : ℕ => (-(t : ℂ)) ^ k / (k ! : ℂ)) (Real.exp (-t)) := by
    rw [ofReal_exp, ofReal_neg, exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  convert hexp.mul_left ((t : ℂ) ^ (z - 1)) using 1
  funext k
  rw [show z + k - 1 = (z - 1) + k by ring, cpow_add _ _ ht0, cpow_natCast, neg_pow]
  ring

/-- Prym's decomposition for `Re z > 0`: Euler's integral split at `1`. -/
private theorem Gamma_eq_integral_Ioi_one_add_tsum_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Gamma z = (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * Real.exp (-t)) +
      ∑' k : ℕ, (-1) ^ k / ((z + k) * (k ! : ℂ)) := by
  have hint := GammaIntegral_convergent hz
  rw [Gamma_eq_integral hz, GammaIntegral, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)), add_comm]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by push_cast; ring
  have h := integral_tsum_prym_term (z := z) (m := 0) (by simpa using hz)
  simp only [add_zero] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [(hasSum_cpow_mul_exp_neg z ht.1).tsum_eq]
  push_cast
  ring

/-- **Prym's decomposition** (DLMF 5.9.4): for `z ∉ {0, -1, -2, …}`, `t ↦ t^{z-1} e^{-t}` is
integrable on `(1, ∞)` and `Γ(z) = ∫₁^∞ t^{z-1} e^{-t} dt + ∑ₖ (-1)ᵏ/((z + k) k!)`. -/
theorem Gamma_eq_integral_Ioi_one_add_tsum {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * Real.exp (-t)) (Ioi 1) ∧
    Gamma z =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * Real.exp (-t)) +
        ∑' k : ℕ, (-1) ^ k / ((z + k) * k.factorial) := by
  refine ⟨integrableOn_cpow_mul_exp_neg_Ioi_one z, ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-z.re)
  induction n generalizing z with
  | zero => exact Gamma_eq_integral_Ioi_one_add_tsum_of_re_pos (by simpa using hn)
  | succ n ih =>
    have hz1 (m : ℕ) : z + 1 ≠ -m := fun h => hz (m + 1) (by push_cast; linear_combination h)
    have h1 := ih hz1 (by simp only [add_re, one_re]; push_cast at hn; linarith)
    have hz0 : z ≠ 0 := by simpa using hz 0
    have hG := Gamma_add_one z hz0
    rw [h1, integral_Ioi_one_cpow_mul_exp_neg_add_one] at hG
    refine mul_left_cancel₀ hz0 ?_
    rw [← hG, mul_add, mul_tsum_neg_one_pow_div_add_mul_factorial hz]
    ring

/-- On `(0, 1]` the subtracted integrand `t^{z-1} (e^{-t} - ∑_{k ≤ n} (-t)ᵏ/k!)` is bounded by a
multiple of `t^{Re z + n}`, hence integrable for `Re z > -n - 1`. -/
private theorem integrableOn_Ioc_cpow_mul_exp_sub_taylor {n : ℕ} {z : ℂ}
    (hlo : -((n : ℝ) + 1) < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ))) (Ioc 0 1) := by
  set C : ℝ := ((n + 1 : ℕ).succ : ℝ) / ((n + 1)! * (n + 1 : ℕ))
  have hrpow : IntegrableOn (fun t : ℝ => C * t ^ (z.re + n)) (Ioc 0 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < z.re + n)).const_mul C
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
  refine hrpow.mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
    fun t ht => ?_))
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
    exact ((continuousAt_ofReal_cpow_const t (z - 1) (Or.inr ht.1.ne')).mul
      (by fun_prop)).continuousWithinAt
  have ht0 : 0 < t := ht.1
  have hb := Real.exp_bound (x := -t) (by rw [abs_neg, abs_of_pos ht0]; exact ht.2)
    (n := n + 1) (Nat.succ_pos n)
  rw [abs_neg, abs_of_pos ht0] at hb
  rw [← ofReal_sub, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, norm_real, Real.norm_eq_abs]
  calc t ^ (z - 1).re * |Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), (-t) ^ k / k !|
      ≤ t ^ (z - 1).re * (t ^ (n + 1) * C) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * t ^ (z.re + n) := by
        rw [sub_re, one_re, Real.rpow_add ht0, Real.rpow_sub_one ht0.ne', Real.rpow_natCast]
        field_simp
        ring

/-- For `t > 0`, the subtracted integrand is `t^{z-1} e^{-t}` minus the first `n + 1` terms
`(-1)ᵏ t^{z+k-1}/k!` of its series. -/
private theorem cpow_mul_exp_sub_taylor_eq (n : ℕ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (z - 1) * (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ)) =
      (t : ℂ) ^ (z - 1) * Real.exp (-t) -
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  simp only [ofReal_sum, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show z + k - 1 = (z - 1) + k by ring, cpow_add _ _ ht0, cpow_natCast]
  push_cast
  ring

/-- On `(1, ∞)`, for `Re z < -n`, the subtracted integrand is integrable with integral
`∫₁^∞ t^{z-1} e^{-t} dt + ∑_{k ≤ n} (-1)ᵏ/((z + k) k!)`. -/
private theorem integral_Ioi_one_cpow_mul_exp_sub_taylor {n : ℕ} {z : ℂ} (hhi : z.re < -n) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ))) (Ioi 1) ∧
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ)) =
        (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * Real.exp (-t)) +
          ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ)) := by
  have hpow (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      IntegrableOn (fun t : ℝ => (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1)) (Ioi 1) ∧
      ∫ t in Ioi (1 : ℝ), (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1) =
        -((-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ))) := by
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hre : (z + k - 1).re < -1 := by simp only [sub_re, add_re, natCast_re, one_re]; linarith
    have hzk : z + k ≠ 0 := fun h => by
      have := congrArg re h; simp only [add_re, natCast_re, zero_re] at this; linarith
    have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    refine ⟨(integrableOn_Ioi_cpow_of_lt hre zero_lt_one).const_mul _, ?_⟩
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre zero_lt_one, sub_add_cancel, ofReal_one,
      one_cpow]
    field_simp
  have heq : EqOn (fun t : ℝ => (t : ℂ) ^ (z - 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ)))
      (fun t => (t : ℂ) ^ (z - 1) * Real.exp (-t) -
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1)) (Ioi 1) :=
    fun t (ht : 1 < t) => cpow_mul_exp_sub_taylor_eq n z (by linarith)
  have hsum := integrable_finsetSum _ fun k hk => (hpow k hk).1
  refine ⟨((integrableOn_cpow_mul_exp_neg_Ioi_one z).sub hsum).congr_fun heq.symm
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub
    (integrableOn_cpow_mul_exp_neg_Ioi_one z) hsum, integral_finsetSum _ fun k hk => (hpow k hk).1,
    Finset.sum_congr rfl fun k hk => (hpow k hk).2, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- **The Cauchy–Saalschütz integral** (DLMF 5.9.5): for `n : ℕ` and `-n - 1 < Re z < -n`,
`Γ(z) = ∫₀^∞ t^{z-1} (e^{-t} - ∑_{k ≤ n} (-t)ᵏ/k!) dt`. -/
theorem Gamma_eq_integral_exp_sub_taylor {n : ℕ} {z : ℂ} (hlo : -((n : ℝ) + 1) < z.re)
    (hhi : z.re < -n) :
    Gamma z =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) *
        (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ)) := by
  have hz (m : ℕ) : z ≠ -m := by
    rintro rfl
    simp only [neg_re, natCast_re] at hlo hhi
    have h1 : n < m := by exact_mod_cast neg_lt_neg_iff.1 hhi
    have h2 : (m : ℝ) < n + 1 := by linarith
    have h2' : m < n + 1 := by exact_mod_cast h2
    omega
  have hm : 0 < z.re + (n + 1 : ℕ) := by push_cast; linarith
  -- on `(0, 1]` the integrand is the tail of the series of `t^{z-1} e^{-t}`
  have htail : EqOn (fun t : ℝ => (t : ℂ) ^ (z - 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ)))
      (fun t => ∑' j : ℕ, (-1 : ℂ) ^ (j + (n + 1)) / (j + (n + 1))! *
        (t : ℂ) ^ (z + ((j + (n + 1) : ℕ) : ℂ) - 1)) (Ioc 0 1) := by
    intro t ht
    have h := hasSum_cpow_mul_exp_neg z ht.1
    dsimp only
    rw [cpow_mul_exp_sub_taylor_eq n z ht.1, ← h.tsum_eq,
      ← h.summable.sum_add_tsum_nat_add (n + 1)]
    ring
  rw [(Gamma_eq_integral_Ioi_one_add_tsum hz).2, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableOn_Ioc_cpow_mul_exp_sub_taylor hlo)
      (integral_Ioi_one_cpow_mul_exp_sub_taylor hhi).1,
    setIntegral_congr_fun measurableSet_Ioc htail, integral_tsum_prym_term hm,
    (integral_Ioi_one_cpow_mul_exp_sub_taylor hhi).2,
    ← (summable_neg_one_pow_div_add_mul_factorial z).sum_add_tsum_nat_add (n + 1)]
  push_cast
  ring

end Complex
