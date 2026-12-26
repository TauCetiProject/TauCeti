/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.Probability.Distributions.Gamma.Maximum
import TauCeti.Probability.Distributions.Gamma.StopLoss
import TauCeti.Probability.Distributions.Gaussian.Maximum

/-!
# Maxima of standard Gaussian moduli and of their products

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

In the other direction, for `N` independent pairs of independent standard Gaussians over `𝕜`, the
expected largest product modulus is at least `log N / (2e (1 + ‖I‖))`. The real part of `√(1 + ‖I‖)`
times a standard Gaussian coefficient is a standard real Gaussian, so this follows from the real
estimate `ProbabilityTheory.iIndepFun.log_card_div_le_integral_sup'_abs_mul_gaussianReal`.

## Main results

* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_le`:
  `E (‖g‖² - s)⁺ ≤ exp (-s / 2)` for `s ≥ 0`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_sup'_norm_sq_le`:
  `E maxᵢ ‖gᵢ‖² ≤ log N / ((1 + ‖I‖) / 2) + 1`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.eLpNorm_sup'_norm_two_le`: the `L²` norm of the
  largest modulus is at most the square root of the squared-maximum bound.
* `MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_two_pi_single_le`: the coordinate vectors
  of `ι → 𝕜` satisfy the same `L²` bound under the product law.
* `MeasureTheory.Measure.IsStandardGaussianLaw.log_card_div_le_integral_sup'_norm_mul`:
  `E maxᵢ ‖Zᵢ.1 Zᵢ.2‖ ≥ log N / (2e (1 + ‖I‖))` for independent pairs `Zᵢ` of law `ν ⊗ ν`.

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
  have hle (z : ι → 𝕜) :
      ‖∑ i, z i • x i‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖z i‖) := by
    obtain ⟨i, hi⟩ := Pi.exists_norm_apply_eq_norm z
    rw [hsum, ← hi]
    exact Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_univ i)
  have hmax := hν.eLpNorm_sup'_norm_two_le (P := Measure.pi fun _ : ι ↦ ν)
    Finset.univ_nonempty (g := fun i z ↦ z i)
    fun i _ ↦ (measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw
  simp only [Finset.card_univ] at hmax
  rw [lawNorm_def]
  exact (eLpNorm_mono_real hmem.aestronglyMeasurable hle).trans hmax

/-- **Maxima of products of standard Gaussians.** If `N ≥ 1` independent pairs `Zᵢ` each have
law `ν ⊗ ν` for a standard Gaussian law `ν` over `𝕜`, then the expected largest product modulus
`E maxᵢ ‖Zᵢ.1 Zᵢ.2‖` is at least `log N / (2e (1 + ‖I‖))`. This is `log N / (2e)` over `ℝ` and
`log N / (4e)` over `ℂ`. -/
theorem IsStandardGaussianLaw.log_card_div_le_integral_sup'_norm_mul {Ω ι : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι] [Nonempty ι]
    (hν : IsStandardGaussianLaw ν) {Z : ι → Ω → 𝕜 × 𝕜} (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) (ν.prod ν) P) :
    log (Fintype.card ι) / (2 * exp 1 * (1 + ‖(RCLike.I : 𝕜)‖)) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(Z i ω).1 * (Z i ω).2‖) ∂P := by
  have := hν.isProbabilityMeasure
  set k : ℝ := 1 + ‖(RCLike.I : 𝕜)‖
  have hk : 1 ≤ k := le_add_of_nonneg_right (norm_nonneg _)
  -- The real part of `√k z` is a standard real Gaussian under `ν`.
  set φ : 𝕜 → ℝ := fun z ↦ RCLike.re ((√k : 𝕜) * z)
  have hφ : MeasurePreserving φ ν (gaussianReal 0 1) := ⟨by fun_prop, hν.map_re_sqrt_mul⟩
  -- The real projections of the pairs are independent pairs of independent standard Gaussians.
  have hreal := (hindep.comp (fun _ ↦ Prod.map φ φ) fun _ ↦ hφ.measurable.prodMap hφ.measurable)
    |>.log_card_div_le_integral_sup'_abs_mul_gaussianReal fun i ↦ (hφ.prod hφ).comp_hasLaw (hlaw i)
  -- Each real product is at most `k` times the modulus of the original product.
  have hpt (a b : 𝕜) : |φ a * φ b| ≤ k * ‖a * b‖ := by
    have ha := RCLike.abs_re_le_norm ((√k : 𝕜) * a)
    have hb := RCLike.abs_re_le_norm ((√k : 𝕜) * b)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg k)] at ha hb
    calc |φ a * φ b| = |φ a| * |φ b| := abs_mul _ _
      _ ≤ (√k * ‖a‖) * (√k * ‖b‖) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = k * ‖a * b‖ := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (by linarith), norm_mul]
  -- The maximum of the original product moduli is integrable.
  have hpair : Integrable (fun p : 𝕜 × 𝕜 ↦ ‖p.1 * p.2‖) (ν.prod ν) := by
    have hi := ((hν.memLp_id (p := 1) ENNReal.one_ne_top).integrable le_rfl).norm
    simpa only [norm_mul, id_eq] using hi.mul_prod hi
  have hint : Integrable
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(Z i ω).1 * (Z i ω).2‖)) P := by
    have h := memLp_finset_sup' (p := 1) Finset.univ_nonempty
      fun i _ ↦ memLp_one_iff_integrable.2 ((hlaw i).integrable_comp hpair)
    refine memLp_one_iff_integrable.1 ((memLp_congr_ae (.of_forall fun ω ↦ ?_)).1 h)
    exact Finset.sup'_apply _ _ ω
  calc log (Fintype.card ι) / (2 * exp 1 * k) = log (Fintype.card ι) / (2 * exp 1) / k := by
        rw [div_div]
    _ ≤ (∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ |(Prod.map φ φ (Z i ω)).1 * (Prod.map φ φ (Z i ω)).2|) ∂P) / k := by
        gcongr
        simpa only [Function.comp_apply] using hreal
    _ = ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ |(Prod.map φ φ (Z i ω)).1 * (Prod.map φ φ (Z i ω)).2|) / k ∂P :=
        (integral_div k _).symm
    _ ≤ _ := by
        refine integral_mono_of_nonneg (.of_forall fun ω ↦ ?_) hint (.of_forall fun ω ↦ ?_)
        · exact div_nonneg ((abs_nonneg _).trans (Finset.le_sup'
            (fun i ↦ |(Prod.map φ φ (Z i ω)).1 * (Prod.map φ φ (Z i ω)).2|)
            (Finset.mem_univ (Classical.arbitrary ι)))) (by linarith)
        · rw [div_le_iff₀ (by linarith)]
          refine Finset.sup'_le _ _ fun i _ ↦ (hpt _ _).trans ?_
          rw [mul_comm]
          gcongr
          exact Finset.le_sup' (fun i ↦ ‖(Z i ω).1 * (Z i ω).2‖) (Finset.mem_univ i)

end MeasureTheory.Measure
