/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.Probability.Distributions.Gamma.StopLoss

/-!
# Maxima of squared standard Gaussian moduli

Let `ν` be a standard Gaussian law over `𝕜 = ℝ` or `ℂ`
(`MeasureTheory.Measure.IsStandardGaussianLaw`). Its squared modulus is a gamma law whose shape
and rate both equal `(1 + ‖I‖) / 2`: the
chi-squared law with one degree of freedom over `ℝ` and the exponential law of rate one over `ℂ`.
Both have shape at most one and rate at least `1 / 2`, so the expected excess of `‖g‖²` over a
level `s ≥ 0` is at most `exp (-s / 2)`.

Summing these excesses over `N` variables at the level `s = 2 log N` bounds the expected maximum:
`E maxᵢ ‖gᵢ‖² ≤ 2 log N + 1`, whatever the joint law of the `gᵢ`. In the sup-normed space
`ι → 𝕜`, a copy of `ℓ∞` of dimension `N`, the coordinate vectors therefore have Gaussian random
norm at most `√(2 log N + 1)` at moment two, which is at most `√(2 log (2N))`. This is the upper
estimate against which a uniform bound for Gaussian random sums is tested on finite `ℓ∞` blocks.

## Main results

* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_le`:
  `E (‖g‖² - s)⁺ ≤ exp (-s / 2)` for `s ≥ 0`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_sup'_norm_sq_le`:
  `E maxᵢ ‖gᵢ‖² ≤ 2 log N + 1`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_two_pi_single_le`: the coordinate vectors
  of `ι → 𝕜` have Gaussian random norm at most `√(2 log N + 1)` at moment two.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

/-- **Excess of a squared standard Gaussian modulus.** For `s ≥ 0`, the expected excess of
`‖g‖²` over `s` is at most `exp (-s / 2)`. -/
theorem IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_le (hν : IsStandardGaussianLaw ν)
    {s : ℝ} (hs : 0 ≤ s) : ∫ z, max (‖z‖ ^ 2 - s) 0 ∂ν ≤ exp (-(s / 2)) := by
  set c : ℝ := (1 + ‖(RCLike.I : 𝕜)‖) / 2 with hc_def
  have hc : 1 / 2 ≤ c ∧ c ≤ 1 := by
    rw [hc_def, RCLike.norm_I]
    split_ifs <;> norm_num
  rw [← integral_map (φ := fun z : 𝕜 ↦ ‖z‖ ^ 2) (f := fun x : ℝ ↦ max (x - s) 0)
    (by fun_prop) (by fun_prop), hν.map_norm_sq]
  calc ∫ x, max (x - s) 0 ∂gammaMeasure c c
      ≤ exp (-(c * s)) * (c / c) :=
        integral_max_sub_zero_gammaMeasure_le (by linarith) hc.2 (by linarith) hs
    _ ≤ exp (-(s / 2)) := by
        rw [div_self (by linarith), mul_one]
        gcongr
        nlinarith

/-- **Expected maximum of squared standard Gaussian moduli.** If each of `g₁, …, g_N` has a
standard Gaussian law over `𝕜`, then `E maxᵢ ‖gᵢ‖² ≤ 2 log N + 1`. No independence is
assumed. Only indices in the nonempty finite set `s` need the specified law. -/
theorem IsStandardGaussianLaw.integral_sup'_norm_sq_le {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {s : Finset ι} (hν : IsStandardGaussianLaw ν) (hs : s.Nonempty)
    {g : ι → Ω → 𝕜} (hg : ∀ i ∈ s, HasLaw (g i) ν P) :
    ∫ ω, s.sup' hs (fun i ↦ ‖g i ω‖ ^ 2) ∂P ≤ 2 * log s.card + 1 := by
  have := hν.isProbabilityMeasure
  have := (hg hs.choose hs.choose_spec).isProbabilityMeasure
  have hN : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hint (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ ‖g i ω‖ ^ 2) P :=
    (hg i hi).integrable_comp (f := fun z : 𝕜 ↦ ‖z‖ ^ 2)
      (hν.memLp_id ENNReal.ofNat_ne_top).norm.integrable_sq
  -- Each excess over `2 log N` contributes at most `exp (-log N) = 1 / N`.
  have hexcess (i : ι) (hi : i ∈ s) :
      ∫ ω, max (‖g i ω‖ ^ 2 - 2 * log s.card) 0 ∂P ≤ (s.card : ℝ)⁻¹ := by
    have h := (hg i hi).integral_comp (f := fun z : 𝕜 ↦ max (‖z‖ ^ 2 - 2 * log s.card) 0)
      (by fun_prop)
    simp only [Function.comp_def] at h
    rw [h]
    refine (hν.integral_max_norm_sq_sub_zero_le (by positivity)).trans_eq ?_
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_neg, Real.exp_log hN]
  refine (integral_sup'_le_add_sum_integral_max_sub_zero hs hint (2 * log s.card)).trans ?_
  gcongr
  calc ∑ i ∈ s, ∫ ω, max (‖g i ω‖ ^ 2 - 2 * log s.card) 0 ∂P
      ≤ ∑ _i ∈ s, (s.card : ℝ)⁻¹ := Finset.sum_le_sum hexcess
    _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']

/-- **Gaussian random norm of the `ℓ∞` coordinate vectors.** In the sup-normed space `ι → 𝕜`, the
coordinate vectors have Gaussian random norm at most `√(2 log N + 1)` at moment two, where
`N` is the number of coordinates. -/
theorem IsStandardGaussianLaw.lawNorm_two_pi_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hν : IsStandardGaussianLaw ν) :
    ν.lawNorm 2 (fun i : ι ↦ (Pi.single i (1 : 𝕜) : ι → 𝕜)) ≤
      ENNReal.ofReal √(2 * log (Fintype.card ι) + 1) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  have := hν.isProbabilityMeasure
  set x : ι → ι → 𝕜 := fun i ↦ Pi.single i 1
  have hsum (z : ι → 𝕜) : ∑ i, z i • x i = z := (pi_eq_sum_univ' z).symm
  have hmem := (hν.memLp_id (p := 2) ENNReal.ofNat_ne_top).sum_smul_pi x
  -- The squared sup norm is the maximum of the squared coordinates.
  have hle (z : ι → 𝕜) :
      ‖∑ i, z i • x i‖ ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖z i‖ ^ 2) := by
    obtain ⟨i, hi⟩ := Pi.exists_norm_apply_eq_norm z
    rw [hsum, ← hi]
    exact Finset.le_sup' (fun i ↦ ‖z i‖ ^ 2) (Finset.mem_univ i)
  have hmax := hν.integral_sup'_norm_sq_le (P := Measure.pi fun _ : ι ↦ ν)
    Finset.univ_nonempty (g := fun i z ↦ z i)
    fun i _ ↦ (measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw
  simp only [Finset.card_univ] at hmax
  have hint : ∫ z, ‖∑ i, z i • x i‖ ^ 2 ∂Measure.pi (fun _ : ι ↦ ν) ≤
      2 * log (Fintype.card ι) + 1 :=
    (integral_mono hmem.norm.integrable_sq
      (integrable_finset_sup' Finset.univ_nonempty fun i _ ↦
        ((measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw.integrable_comp
          (f := fun w : 𝕜 ↦ ‖w‖ ^ 2) (hν.memLp_id ENNReal.ofNat_ne_top).norm.integrable_sq))
      hle).trans hmax
  rw [lawNorm_def, hmem.eLpNorm_two_eq_ofReal_sqrt_integral]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hint)

end MeasureTheory.Measure
