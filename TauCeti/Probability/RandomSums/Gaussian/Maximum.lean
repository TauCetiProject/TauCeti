/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Algebra.Order.Field.SquareGap
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.Probability.Distributions.Gamma.Maximum
import TauCeti.Probability.Distributions.Gamma.StopLoss
import TauCeti.Probability.Distributions.Gaussian.Maximum
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Tail
import TauCeti.Probability.Distributions.Relations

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

For independent coordinates the matching lower estimate is
`√(log N) / 2 ≤ E maxᵢ ‖gᵢ‖`, over either scalar field. Thus the Gaussian random norm of the
coordinate vectors is at least `√(log N) / 2` at every moment `1 ≤ p ≤ ∞`. For `N ≥ 1`,
unit coefficients give norm one on these vectors, so a reverse Gaussian comparison cannot have a
constant independent of the number of coordinates.

For `N` independent pairs of independent standard Gaussians over `𝕜`, the
expected largest product modulus is at least `log N / (2e (1 + ‖I‖))`. The real part of `√(1 + ‖I‖)`
times a standard Gaussian coefficient is a standard real Gaussian, so this follows from the real
estimate `ProbabilityTheory.iIndepFun.log_card_div_le_integral_sup'_abs_mul_gaussianReal`.

## Main results

* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_max_norm_sq_sub_zero_le`:
  `E (‖g‖² - s)⁺ ≤ exp (-s / 2)` for `s ≥ 0`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.eLpNorm_excess_two_le`:
  the `L²` norm of `(‖g‖ - t)⁺` is at most `exp (-t² / 4)` for `t ≥ 0`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.integral_sup'_norm_sq_le`:
  `E maxᵢ ‖gᵢ‖² ≤ log N / ((1 + ‖I‖) / 2) + 1`.
* `MeasureTheory.Measure.IsStandardGaussianLaw.eLpNorm_sup'_norm_two_le`: the `L²` norm of the
  largest modulus is at most the square root of the squared-maximum bound.
* `MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_two_pi_single_le`: the coordinate vectors
  of `ι → 𝕜` satisfy the same `L²` bound under the product law.
* `MeasureTheory.Measure.IsStandardGaussianLaw.sqrt_log_card_div_two_le_integral_sup'_norm`:
  the lower estimate for independent Gaussian coordinates.
* `MeasureTheory.Measure.IsStandardGaussianLaw.sqrt_log_card_div_two_le_lawNorm_pi_single`:
  the lower random-norm estimate for the coordinate vectors at every moment at least one.
* `MeasureTheory.Measure.IsStandardGaussianLaw.log_card_div_le_integral_sup'_norm_mul`:
  `E maxᵢ ‖Zᵢ.1 Zᵢ.2‖ ≥ log N / (2e (1 + ‖I‖))` for independent pairs `Zᵢ` of law `ν ⊗ ν`.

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

/-- The excess of a standard real or circular complex Gaussian modulus above a nonnegative
threshold `t` has `L²` norm at most `exp (-t² / 4)`. -/
theorem IsStandardGaussianLaw.eLpNorm_excess_two_le (hν : IsStandardGaussianLaw ν)
    {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun z ↦ max (‖z‖ - t) 0) 2 ν ≤ ENNReal.ofReal (exp (-t ^ 2 / 4)) := by
  have := hν.isProbabilityMeasure
  have hid := hν.memLp_id (p := 2) ENNReal.ofNat_ne_top
  have hm : MemLp (fun z ↦ max (‖z‖ - t) 0) 2 ν :=
    (hid.norm.sub (memLp_const t)).pos_part
  have hi : Integrable (fun z ↦ max (‖z‖ ^ 2 - t ^ 2) 0) ν :=
    (hid.norm.integrable_sq.sub (integrable_const _)).pos_part
  rw [hm.eLpNorm_two_eq_ofReal_sqrt_integral, show -t ^ 2 / 4 = -(t ^ 2 / 2) / 2 by ring,
    exp_half]
  refine ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (le_trans ?_
    (hν.integral_max_norm_sq_sub_zero_le (sq_nonneg t))))
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hi (.of_forall fun z ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  rcases le_total ‖z‖ t with hz | hz
  · rw [max_eq_right (sub_nonpos.mpr hz), zero_pow two_ne_zero]
    exact le_max_right _ _
  · rw [max_eq_left (sub_nonneg.mpr hz)]
    exact le_max_of_le_left (sub_sq_le_sq_sub_sq ht hz)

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
  let N : ℝ := Fintype.card ι
  let t := √(Real.log N)
  have hN : 0 < N := by simpa only [N, Nat.cast_pos] using Fintype.card_pos (α := ι)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = Real.log N := Real.sq_sqrt (Real.log_nonneg (by
    simpa only [N, Nat.one_le_cast] using
      (Nat.succ_le_of_lt (Fintype.card_pos (α := ι)))))
  -- A standard Gaussian law over a complex field is the circular law, read through an isometry.
  have htail : (ν.map norm).real (Set.Ioi t) = N⁻¹ := by
    let e := RCLike.complexLinearIsometryEquiv hI
    have hmap : ν.map norm = properComplexGaussianScalar.map norm := by
      rw [← hν.map_complexLinearIsometryEquiv hI,
        Measure.map_map measurable_norm e.continuous.measurable]
      exact congrArg ν.map (funext fun z ↦ (e.norm_map z).symm)
    rw [hmap, map_measureReal_apply measurable_norm measurableSet_Ioi]
    exact (measureReal_norm_gt_properComplexGaussianScalar ht).trans (by
      rw [ht2, Real.exp_neg, Real.exp_log hN])
  have hint := (hν.memLp_id (p := 1) ENNReal.one_ne_top).integrable le_rfl
  have h := (hi.comp (fun _ ↦ norm) fun _ ↦ measurable_norm)
    |>.mul_one_sub_exp_neg_le_integral_sup'_iid
      (fun i ↦ (hasLaw_map measurable_norm.aemeasurable).comp (hg i))
      (fun _ ↦ .of_forall fun _ ↦ norm_nonneg _) (fun i ↦ ((hg i).integrable hint).norm)
      ht (a := 1) (by rw [htail, mul_inv_cancel₀ hN.ne'])
  calc t / 2 = t * (1 / 2) := by ring
    _ ≤ t * (1 - Real.exp (-1)) := by
        gcongr
        linarith [Real.exp_neg_one_lt_half]
    _ ≤ _ := h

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
