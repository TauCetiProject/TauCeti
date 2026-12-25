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
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.Probability.Distributions.Gamma.Maximum
import TauCeti.Probability.Distributions.Gamma.StopLoss

/-!
# Maxima of squared standard Gaussian moduli

Let `ν` be a standard Gaussian law over `𝕜 = ℝ` or `ℂ`
(`MeasureTheory.Measure.IsStandardGaussianLaw`). Its squared modulus is a gamma law whose shape
and rate both equal `(1 + ‖I‖) / 2`: the
chi-squared law with one degree of freedom over `ℝ` and the exponential law of rate one over `ℂ`.
Both have shape at most one and rate at least `1 / 2`, so the expected excess of `‖g‖²` over a
level `s ≥ 0` is at most `exp (-s / 2)`.

Writing `c = (1 + ‖I‖) / 2`, the gamma maximum bound at the level `s = log N / c` gives
`E maxᵢ ‖gᵢ‖² ≤ log N / c + 1`, whatever the joint law of the `gᵢ`. This is `2 log N + 1`
over `ℝ` and `log N + 1` over `ℂ`. The `L²` norm of the largest modulus, and the Gaussian random
norm of the coordinate vectors in the sup-normed space `ι → 𝕜`, are at most the square root of
this bound. These estimates control the single Gaussian maximum in comparisons with maxima of
Gaussian products on finite `ℓ∞` blocks.

## Main results

* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_le`:
  `E (‖g‖² - s)⁺ ≤ exp (-s / 2)` for `s ≥ 0`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_sup'_norm_sq_le`:
  `E maxᵢ ‖gᵢ‖² ≤ log N / ((1 + ‖I‖) / 2) + 1`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.eLpNorm_sup'_norm_two_le`: the `L²` norm of the
  largest modulus is at most the square root of the squared-maximum bound.
* `MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_two_pi_single_le`: the coordinate vectors
  of `ι → 𝕜` satisfy the same `L²` bound under the product law.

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
standard Gaussian law over `𝕜`, then `E maxᵢ ‖gᵢ‖² ≤ log N / ((1 + ‖I‖) / 2) + 1`.
This is `2 log N + 1` over `ℝ` and `log N + 1` over `ℂ`. No independence is assumed.
Only indices in the nonempty finite set `s` need the specified law. -/
theorem IsStandardGaussianLaw.integral_sup'_norm_sq_le {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {s : Finset ι} (hν : IsStandardGaussianLaw ν) (hs : s.Nonempty)
    {g : ι → Ω → 𝕜} (hg : ∀ i ∈ s, HasLaw (g i) ν P) :
    ∫ ω, s.sup' hs (fun i ↦ ‖g i ω‖ ^ 2) ∂P ≤
      log s.card / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1 := by
  set c : ℝ := (1 + ‖(RCLike.I : 𝕜)‖) / 2 with hc_def
  have hc : 0 < c ∧ c ≤ 1 := by
    rw [hc_def, RCLike.norm_I]
    split_ifs <;> norm_num
  have hsq (i : ι) (hi : i ∈ s) :
      HasLaw (fun ω ↦ ‖g i ω‖ ^ 2) (gammaMeasure c c) P := by
    simpa only [hν.map_norm_sq, Function.comp_def] using
      (hasLaw_map (by fun_prop : Measurable fun z : 𝕜 ↦ ‖z‖ ^ 2).aemeasurable).comp (hg i hi)
  simpa only [add_div, div_self hc.1.ne'] using
    integral_sup'_le_log_card_add_shape_div_of_hasLaw_gammaMeasure hc.1 hc.2 hc.1 hs hsq

/-- The `L²` norm of the largest modulus of `N ≥ 1` standard Gaussian variables is at most
`√(log N / ((1 + ‖I‖) / 2) + 1)`, even for dependent variables. This specializes to
`√(2 log N + 1)` over `ℝ` and `√(log N + 1)` over `ℂ`. -/
theorem IsStandardGaussianLaw.eLpNorm_sup'_norm_two_le {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {s : Finset ι} (hν : IsStandardGaussianLaw ν) (hs : s.Nonempty)
    {g : ι → Ω → 𝕜} (hg : ∀ i ∈ s, HasLaw (g i) ν P) :
    eLpNorm (fun ω ↦ s.sup' hs (fun i ↦ ‖g i ω‖)) 2 P ≤
      ENNReal.ofReal (√(log s.card / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1)) := by
  let M (ω : Ω) := s.sup' hs (fun i ↦ ‖g i ω‖)
  have hM : MemLp M 2 P := by
    have h := memLp_finset_sup' hs fun i hi ↦
      ((hg i hi).memLp (hν.memLp_id (p := 2) ENNReal.ofNat_ne_top)).norm
    apply (memLp_congr_ae _).mp h
    filter_upwards [] with ω
    exact Finset.sup'_apply hs (fun i ω ↦ ‖g i ω‖) ω
  have hsq (ω : Ω) : M ω ^ 2 = s.sup' hs (fun i ↦ ‖g i ω‖ ^ 2) := by
    have : Nonempty (s : Set ι) := hs.to_set.to_subtype
    -- Express each finite supremum as a supremum over its finite index subtype.
    simpa only [M, Finset.sup'_eq_csSup_image, Set.image_eq_range, sSup_range] using
      (Real.iSup_pow (fun i : (s : Set ι) ↦ norm_nonneg (g i ω)) 2)
  rw [hM.eLpNorm_two_eq_ofReal_sqrt_integral]
  simp only [Real.norm_eq_abs, sq_abs, hsq]
  exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (hν.integral_sup'_norm_sq_le hs hg))

/-- **Gaussian random norm of the `ℓ∞` coordinate vectors.** In the sup-normed space `ι → 𝕜`, the
coordinate vectors have Gaussian random norm at most `√(log N / ((1 + ‖I‖) / 2) + 1)` at
moment two, where `N` is the number of coordinates. -/
theorem IsStandardGaussianLaw.lawNorm_two_pi_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hν : IsStandardGaussianLaw ν) :
    ν.lawNorm 2 (fun i : ι ↦ (Pi.single i (1 : 𝕜) : ι → 𝕜)) ≤
      ENNReal.ofReal √(log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1) := by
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
      log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1 :=
    (integral_mono hmem.norm.integrable_sq
      (integrable_finset_sup' Finset.univ_nonempty fun i _ ↦
        ((measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw.integrable_comp
          (f := fun w : 𝕜 ↦ ‖w‖ ^ 2) (hν.memLp_id ENNReal.ofNat_ne_top).norm.integrable_sq))
      hle).trans hmax
  rw [lawNorm_def, hmem.eLpNorm_two_eq_ofReal_sqrt_integral]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hint)

end MeasureTheory.Measure
