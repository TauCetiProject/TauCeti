/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.StopLoss
import TauCeti.Probability.Distributions.Gaussian.Maximum
import TauCeti.Probability.Distributions.Relations

/-!
# Maxima of standard Gaussian moduli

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

For independent coordinates the matching lower estimate is
`√(log N) / 2 ≤ E maxᵢ ‖gᵢ‖`, over either scalar field. Thus the Gaussian random norm of the
coordinate vectors is at least `√(log N) / 2` at every moment `1 ≤ p ≤ ∞`. For `N ≥ 1`,
unit coefficients give norm one on these vectors, so a reverse Gaussian comparison cannot have a
constant independent of the number of coordinates.

## Main results

* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_le`:
  `E (‖g‖² - s)⁺ ≤ exp (-s / 2)` for `s ≥ 0`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_sup'_norm_sq_le`:
  `E maxᵢ ‖gᵢ‖² ≤ 2 log N + 1`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_two_pi_single_le`: the coordinate vectors
  of `ι → 𝕜` have Gaussian random norm at most `√(2 log N + 1)` at moment two.

* `MeasureTheory.Measure.IsStandardGaussianLaw.sqrt_log_card_div_two_le_integral_sup'_norm`:
  the lower estimate for independent Gaussian coordinates.
* `MeasureTheory.Measure.IsStandardGaussianLaw.sqrt_log_card_div_two_le_lawNorm_pi_single`:
  the lower random-norm estimate for the coordinate vectors at every moment at least one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Example 6.1.18, p. 12, and Proposition 7.5.18, pp. 142–144.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal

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

/-- The expected maximum of circular Gaussian moduli is at least half the square root
of the logarithm of the number of coordinates. -/
private theorem sqrt_log_card_div_two_le_integral_sup'_norm_of_im_I_eq_one
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {g : ι → Ω → 𝕜} (hν : IsStandardGaussianLaw ν)
    (hI : RCLike.im (RCLike.I : 𝕜) = 1) (hi : iIndepFun g P)
    (hg : ∀ i, HasLaw (g i) ν P) :
    √(Real.log (Fintype.card ι)) / 2 ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i ω‖) ∂P := by
  have := hν.isProbabilityMeasure
  have := (hg (Classical.arbitrary ι)).isProbabilityMeasure
  let N : ℝ := Fintype.card ι
  let t := √(Real.log N)
  have hN : 0 < N := by simpa only [N, Nat.cast_pos] using Fintype.card_pos (α := ι)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = Real.log N := Real.sq_sqrt (Real.log_nonneg (by
    simpa only [N, Nat.one_le_cast] using
      (Nat.succ_le_of_lt (Fintype.card_pos (α := ι)))))
  have hnormI : ‖(RCLike.I : 𝕜)‖ = 1 := RCLike.norm_I_of_ne_zero (by
    intro h0; simp [h0] at hI)
  have hsq : ν.map (fun z ↦ ‖z‖ ^ 2) = expMeasure 1 := by
    rw [hν.map_norm_sq, hnormI, expMeasure]
    norm_num
  have htail : (ν.map norm).real (Set.Ioi t) = N⁻¹ := by
    have heq : norm ⁻¹' Set.Ioi t = (fun z : 𝕜 ↦ ‖z‖ ^ 2) ⁻¹' Set.Ioi (t ^ 2) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi]
      exact (sq_lt_sq₀ ht (norm_nonneg _)).symm
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, heq,
      ← map_measureReal_apply (by fun_prop) measurableSet_Ioi, hsq,
      measureReal_Ioi_expMeasure (by norm_num), ite_eq_left (sq_nonneg _), one_mul,
      ht2, Real.exp_neg, Real.exp_log hN]
  let M := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i ω‖)
  have hint : Integrable M P := integrable_finset_sup' _ fun i _ ↦
    ((hg i).integrable ((hν.memLp_id (p := 1) ENNReal.one_ne_top).integrable le_rfl)).norm
  have hprob : P.real {ω | M ω ≤ t} ≤ 1 / 2 := by
    calc _ ≤ Real.exp (-(N * (ν.map norm).real (Set.Ioi t))) :=
        (hi.comp (fun _ ↦ norm) fun _ ↦ measurable_norm).measureReal_setOf_max_le_iid_le_exp
          (fun i ↦ (hasLaw_map measurable_norm.aemeasurable).comp (hg i)) t
      _ = Real.exp (-1) := by rw [htail, mul_inv_cancel₀ hN.ne']
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
  have h := TauCeti.MeasureTheory.mul_one_sub_le_integral_of_measureReal_le (M := M)
    (.of_forall fun ω ↦ (norm_nonneg (g (Classical.arbitrary ι) ω)).trans
      (Finset.le_sup' (fun i : ι ↦ ‖g i ω‖) (Finset.mem_univ _))) hint ht hprob
  dsimp only [t, N, M] at h
  linarith only [h]

/-- **Lower Gaussian maximum estimate.** For independent standard Gaussian coordinates
in either scalar field, the expected largest modulus is at least `√(log N) / 2`. -/
theorem IsStandardGaussianLaw.sqrt_log_card_div_two_le_integral_sup'_norm
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {g : ι → Ω → 𝕜} (hν : IsStandardGaussianLaw ν)
    (hi : iIndepFun g P) (hg : ∀ i, HasLaw (g i) ν P) :
    √(Real.log (Fintype.card ι)) / 2 ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i ω‖) ∂P := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have := hν.isProbabilityMeasure
    have hproj : ν.map RCLike.re = gaussianReal 0 1 := by
      simpa [hI] using isStandardGaussianLaw_iff.1 hν 1
    have hreal (i : ι) : HasLaw (fun ω ↦ RCLike.re (g i ω)) (gaussianReal 0 1) P := by
      rw [← hproj]
      exact (hasLaw_map (by fun_prop)).comp (hg i)
    refine (sqrt_log_card_div_le_integral_sup'_abs
      (hi.comp (fun _ ↦ RCLike.re) fun _ ↦ by fun_prop) hreal).trans ?_
    apply integral_mono
      (integrable_finset_sup' _ fun i _ ↦ ((hreal i).integrable IsGaussian.integrable_id).abs)
      (integrable_finset_sup' _ fun i _ ↦
        ((hg i).integrable ((hν.memLp_id (p := 1) ENNReal.one_ne_top).integrable le_rfl)).norm)
    intro ω
    exact Finset.sup'_mono_fun fun i _ ↦ RCLike.abs_re_le_norm (g i ω)
  · exact sqrt_log_card_div_two_le_integral_sup'_norm_of_im_I_eq_one hν hI hi hg

/-- **Gaussian random norm of the coordinate vectors, lower estimate.** For every
`1 ≤ p ≤ ∞`, the `N` coordinate vectors of the scalar supremum space have Gaussian random
norm at least `√(log N) / 2`. In particular they satisfy the bound `√(log N / 5)`. -/
theorem IsStandardGaussianLaw.sqrt_log_card_div_two_le_lawNorm_pi_single
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hν : IsStandardGaussianLaw ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.ofReal (√(Real.log (Fintype.card ι)) / 2) ≤
      ν.lawNorm p (fun i : ι ↦ (Pi.single i (1 : 𝕜) : ι → 𝕜)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have := hν.isProbabilityMeasure
  let x : ι → ι → 𝕜 := fun i ↦ Pi.single i 1
  have hsum (z : ι → 𝕜) : ∑ i, z i • x i = z := (pi_eq_sum_univ' z).symm
  have hmem := (hν.memLp_id (p := 1) ENNReal.one_ne_top).sum_smul_pi x
  refine le_trans ?_ (ν.lawNorm_mono_exponent hp x)
  rw [lawNorm_def, (hmem.integrable le_rfl).eLpNorm_one_eq_ofReal_integral_norm]
  apply ENNReal.ofReal_le_ofReal
  have h := hν.sqrt_log_card_div_two_le_integral_sup'_norm (iIndepFun_pi (X := fun _ ↦ id)
    fun _ ↦ aemeasurable_id) (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw)
  refine h.trans (integral_mono
    (integrable_finset_sup' _ fun i _ ↦
      ((measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw.integrable
      ((hν.memLp_id (p := 1) ENNReal.one_ne_top).integrable le_rfl)).norm)
    (hmem.integrable le_rfl).norm fun z ↦ ?_)
  rw [hsum]
  exact Finset.sup'_le _ _ fun i _ ↦ norm_le_pi_norm z i

end MeasureTheory.Measure
