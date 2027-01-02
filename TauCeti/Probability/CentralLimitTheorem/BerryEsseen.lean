/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ThirdMoment
import TauCeti.Probability.Cdf.Esseen
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Hermite.FourierStieltjes
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Moments.AbsThird

/-!
# The Berry–Esseen theorem

Let `X₁, …, Xₙ` be independent real random variables with finite third moments, `B > 0` the sum of
their variances and `Γ` the sum of their third absolute central moments. The distribution function
of the standardized sum `∑ (Xᵢ - E Xᵢ) / √B` differs from that of `N(0, 1)` by at most
`7 Γ / B ^ (3 / 2)` at every point (`TauCeti.abs_measureReal_sum_div_sqrt_sub_cdf_gaussianReal_le`).
For identically distributed variables the bound is `7 ρ / (σ³ √n)`.

The proof is Esseen's. Let the variables be standardized, so that `B = 1`. For `L = Γ` the
characteristic function `f` of the sum satisfies
`‖f(t) - exp (-t² / 2)‖ ≤ L |t|³ exp (-t² / 2 + 3 L |t|³ / 8)` for every `t`
(`TauCeti.norm_charFun_sum_sub_exp_le`), which is at most `L |t|³ exp (-t² / 4)` for
`|t| ≤ T = 2 / (3 L)`. The smoothing inequality with this `T` gives the bound
`(4 / √π + 36 / (π √(2 π))) L ≤ 7 L`.

The constant `7` is not optimal. For random signs the bound `C ρ / (σ³ √n)` is false for
`C < 1 / √(2 π)` (`TauCeti.Probability.kolmogorovDist_rademacher_sum_ge`).

## Main results

* `TauCeti.norm_charFun_sum_sub_exp_le`: the Gaussian approximation of the characteristic function
  of a sum of independent centred variables.
* `TauCeti.abs_measureReal_sum_div_sqrt_sub_cdf_gaussianReal_le`: the Berry–Esseen theorem for
  independent variables.
* `MeasureTheory.MemLp.abs_measureReal_sum_div_sqrt_card_sub_cdf_gaussianReal_le`: the
  Berry–Esseen theorem for identically distributed variables.

## References

* R. N. Bhattacharya, R. Ranga Rao, *Normal Approximation and Asymptotic Expansions*, Wiley, 1976,
  Theorem 12.4.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Chapter V, Theorem 3.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.4.17.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Compare the characteristic and Gaussian products after scaling by common majorants. -/
private theorem norm_prod_sub_exp_le {ι : Type*} [Fintype ι] {f : ι → ℂ} {a d : ι → ℝ}
    (hf : ∀ i, ‖f i‖ ≤ Real.exp (-(a i) / 2 + 3 / 8 * d i))
    (hfg : ∀ i, ‖f i - Real.exp (-(a i) / 2)‖ ≤ d i * Real.exp (-(a i) / 2 + 3 / 8 * d i)) :
    ‖∏ i, f i - Real.exp (-(∑ i, a i) / 2)‖ ≤
      (∑ i, d i) * Real.exp (-(∑ i, a i) / 2 + 3 / 8 * ∑ i, d i) := by
  let M i := Real.exp (-(a i) / 2 + 3 / 8 * d i)
  let g (i : ι) : ℂ := Real.exp (-(a i) / 2)
  have hM (i) : 0 < M i := Real.exp_pos _
  have hn (i) : ‖(M i : ℂ)‖ = M i := Complex.norm_of_nonneg (hM i).le
  have hg (i) : ‖g i‖ ≤ M i := by
    have hd : 0 ≤ d i := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hfg i)) (hM i)
    unfold g
    rw [Complex.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity))
  have key : ‖∏ i, f i - ∏ i, g i‖ ≤ (∑ i, d i) * ∏ i, M i := by
    have h := (norm_prod_sub_prod_le_sum_norm_sub Finset.univ
      (a := fun i ↦ f i / M i) (b := fun i ↦ g i / M i)
      (fun i _ ↦ by rw [norm_div, hn, div_le_one (hM i)]; exact hf i)
      (fun i _ ↦ by rw [norm_div, hn, div_le_one (hM i)]; exact hg i)).trans
        (Finset.sum_le_sum fun i _ ↦ by
          rw [← sub_div, norm_div, hn, div_le_iff₀ (hM i)]
          exact hfg i)
    simpa only [Finset.prod_div_distrib, ← sub_div, norm_div, norm_prod, hn,
      div_le_iff₀ (Finset.prod_pos fun i _ ↦ hM i)] using h
  simpa only [g, M, ← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_neg_distrib] using key

/-- **Gaussian approximation of the characteristic function of a sum.** Let the `X i` be independent
centred random variables with finite third moments, `B` the sum of their second moments and `L` the
sum of their third absolute moments. For every real `t` the characteristic function of `∑ i, X i`
at `t` differs from `exp (-B t² / 2)` by at most `L |t|³ exp (-B t² / 2 + 3 L |t|³ / 8)`. -/
theorem norm_charFun_sum_sub_exp_le {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 3 P) (hind : iIndepFun X P) (h0 : ∀ i, P[X i] = 0) (t : ℝ) :
    ‖charFun (P.map fun ω ↦ ∑ i, X i ω) t -
        Real.exp (-(t ^ 2 * ∑ i, ∫ ω, X i ω ^ 2 ∂P) / 2)‖ ≤
      |t| ^ 3 * (∑ i, ∫ ω, |X i ω| ^ 3 ∂P) *
        Real.exp (-(t ^ 2 * ∑ i, ∫ ω, X i ω ^ 2 ∂P) / 2 +
          3 / 8 * (|t| ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P)) := by
  have := hind.isProbabilityMeasure
  have hm (i) : AEMeasurable (X i) P := (hX i).aestronglyMeasurable.aemeasurable
  have hprob (i) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i)).2 ‹_›
  have hmem (i) : MemLp id 3 (P.map (X i)) :=
    (memLp_map_measure_iff (by fun_prop) (hm i)).2 (hX i)
  have hmean (i) : ∫ x, x ∂P.map (X i) = 0 := by rw [integral_map (hm i) (by fun_prop), h0 i]
  have h2 (i) : ∫ x, x ^ 2 ∂P.map (X i) = ∫ ω, X i ω ^ 2 ∂P := integral_map (hm i) (by fun_prop)
  have h3 (i) : ∫ x, |x| ^ 3 ∂P.map (X i) = ∫ ω, |X i ω| ^ 3 ∂P :=
    integral_map (hm i) (by fun_prop)
  rw [hind.charFun_map_fun_sum_eq_prod hm, Finset.prod_apply]
  simp only [Finset.mul_sum _ _ (t ^ 2), Finset.mul_sum _ _ (|t| ^ 3)]
  apply norm_prod_sub_exp_le
  · intro i
    simpa only [h2, h3] using (hmem i).norm_charFun_le_exp_cube (hmean i) t
  · intro i
    simpa only [h2, h3] using (hmem i).norm_charFun_sub_exp_le_cube_mul_exp (hmean i) t

/-- The numerical estimate in the proof of the Berry–Esseen theorem. -/
private theorem berryEsseen_constant_le {L : ℝ} (hL : 0 ≤ L) :
    π⁻¹ * (L * (4 * √π)) + 24 * (√(2 * π))⁻¹ / (π * (2 / (3 * L))) ≤ 7 * L := by
  obtain rfl | hL := hL.eq_or_lt
  · simp
  have hπ := Real.pi_gt_d2
  have hs : 1.77 ≤ √π := Real.le_sqrt_of_sq_le (by linarith)
  have hq : 2.5 ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith)
  have h1 : π⁻¹ * (L * (4 * √π)) = L * (4 / √π) := by
    nth_rw 1 [← Real.sq_sqrt Real.pi_pos.le]
    field_simp
  have h2 : 24 * (√(2 * π))⁻¹ / (π * (2 / (3 * L))) = L * (36 / (π * √(2 * π))) := by
    field_simp
    norm_num
  have h3 : 4 / √π ≤ 4 / 1.77 := by gcongr
  have h4 : 36 / (π * √(2 * π)) ≤ 36 / (3.14 * 2.5) := by gcongr
  rw [h1, h2, ← mul_add, mul_comm 7 L]
  exact mul_le_mul_of_nonneg_left ((add_le_add h3 h4).trans (by norm_num)) hL.le

/-- The Fourier integral in the smoothing inequality: if `f` is within
`|t|³ L exp (-t² / 2 + 3 |t|³ L / 8)` of `exp (-t² / 2)`, then `∫ ‖f(t) - exp (-t² / 2)‖ / |t|` over
`|t| ≤ 2 / (3 L)` is at most `4 √π L`. -/
private theorem integral_norm_sub_exp_div_le {f g : ℝ → ℂ} {L : ℝ}
    (hfg : ∀ t, ‖f t - g t‖ ≤ |t| ^ 3 * L * Real.exp (-t ^ 2 / 2 + 3 / 8 * (|t| ^ 3 * L))) :
    ∫ t in -(2 / (3 * L))..(2 / (3 * L)), ‖f t - g t‖ / |t| ≤ L * (4 * √π) := by
  have hL : 0 ≤ L := by
    have h := (norm_nonneg _).trans (hfg 1)
    simpa using (nonneg_of_mul_nonneg_left h (Real.exp_pos _))
  obtain rfl | hL := hL.eq_or_lt
  · simp
  by_cases hint : IntervalIntegrable (fun t ↦ ‖f t - g t‖ / |t|) volume
      (-(2 / (3 * L))) (2 / (3 * L))
  case neg =>
    rw [intervalIntegral.integral_undef hint]
    positivity
  have hT : 0 < 2 / (3 * L) := by positivity
  have hG : Integrable fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 / 4) * t ^ 2) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := 2)
      (by norm_num)
  have hval : ∫ t : ℝ, t ^ 2 * Real.exp (-(1 / 4) * t ^ 2) = 4 * √π := by
    rw [integral_sq_mul_exp_neg_mul_sq, show π / (1 / 4) = 2 ^ 2 * π by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    ring
  calc _ ≤ ∫ t in -(2 / (3 * L))..(2 / (3 * L)),
        L * (t ^ 2 * Real.exp (-(1 / 4) * t ^ 2)) := by
        refine intervalIntegral.integral_mono_on (by linarith) hint
          (hG.const_mul L).intervalIntegrable fun t ht ↦ ?_
        refine div_le_of_le_mul₀ (abs_nonneg t) (by positivity) ((hfg t).trans ?_)
        have htL : |t| * L ≤ 2 / 3 := by
          calc |t| * L ≤ 2 / (3 * L) * L := by gcongr; exact abs_le.2 ht
            _ = 2 / 3 := by field_simp
        have hexp : -t ^ 2 / 2 + 3 / 8 * (|t| ^ 3 * L) ≤ -(1 / 4) * t ^ 2 := by
          rw [← sq_abs t]
          nlinarith [mul_le_mul_of_nonneg_left htL (sq_nonneg |t|)]
        calc _ ≤ |t| ^ 3 * L * Real.exp (-(1 / 4) * t ^ 2) := by gcongr
          _ = _ := by rw [← sq_abs t]; ring
    _ ≤ ∫ t, L * (t ^ 2 * Real.exp (-(1 / 4) * t ^ 2)) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_le_integral (hG.const_mul L) (ae_of_all _ fun t ↦ by positivity)
    _ = _ := by rw [integral_const_mul, hval]

/-- The Berry–Esseen theorem for centred variables whose variances have sum `1`. -/
private theorem abs_cdf_map_sum_sub_cdf_gaussianReal_le {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 3 P) (hind : iIndepFun X P) (h0 : ∀ i, P[X i] = 0)
    (h1 : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) (x : ℝ) :
    |cdf (P.map fun ω ↦ ∑ i, X i ω) x - cdf (gaussianReal 0 1) x| ≤
      7 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  have := hind.isProbabilityMeasure
  have hchar := norm_charFun_sum_sub_exp_le hX hind h0
  rw [h1] at hchar
  have hL : 0 < ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    refine Finset.sum_pos' (fun j _ ↦ by positivity) ⟨i, Finset.mem_univ i, ?_⟩
    have hi0 := (integral_nonneg fun ω ↦ sq_nonneg (X i ω)).lt_of_ne' hi
    exact (pow_pos (Real.sqrt_pos.2 hi0) 3).trans_le (hX i).sqrt_integral_sq_pow_three_le
  set L := ∑ i, ∫ ω, |X i ω| ^ 3 ∂P
  have hsum : MemLp (fun ω ↦ ∑ i, X i ω) 3 P := memLp_finsetSum _ fun i _ ↦ hX i
  have hm : AEMeasurable (fun ω ↦ ∑ i, X i ω) P := hsum.aestronglyMeasurable.aemeasurable
  have := (Measure.isProbabilityMeasure_map_iff hm).2 ‹_›
  have hid3 : MemLp id 3 (P.map fun ω ↦ ∑ i, X i ω) :=
    (memLp_map_measure_iff (by fun_prop) hm).2 hsum
  have hid := hid3.integrable (by norm_num)
  have hg1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hgx : Integrable fun x ↦ x * gaussianPDFReal 0 1 x := by
    simpa using integrable_eval_mul_gaussianPDFReal 0 1 Polynomial.X
  have hgm (y : ℝ) : |gaussianPDFReal 0 1 y| ≤ (√(2 * π))⁻¹ := by
    rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 y)]
    simpa [gaussianPDFReal] using Probability.gaussianPDFReal_le_self 0 1 y
  have hsmooth := Probability.abs_cdf_sub_integral_le_smoothing _ hid (gaussianPDFReal 0 1) hg1
    hgx _ (ae_of_all _ hgm) (2 / (3 * L)) (by positivity) x
  have hint := integral_norm_sub_exp_div_le (L := L)
    (f := charFun (P.map fun ω ↦ ∑ i, X i ω)) (g := fourierStieltjes (gaussianPDFReal 0 1))
    (fun t ↦ by
      simpa [fourierStieltjes_gaussianPDFReal 0 one_ne_zero, neg_div] using hchar t)
  rw [cdf_eq_real (gaussianReal 0 1),
    Probability.measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero]
  refine hsmooth.trans (le_trans ?_ (berryEsseen_constant_le hL.le))
  gcongr

/-- **The Berry–Esseen theorem for independent variables.** Let the `X i` be finitely many
independent random variables with finite third moments and `B > 0` the sum of their variances. The
distribution function of `(∑ i, (X i - E X i)) / √B` differs from the standard normal one by at
most `7 (∑ i, E |X i - E X i|³) / B ^ (3 / 2)` at every point. -/
theorem abs_measureReal_sum_div_sqrt_sub_cdf_gaussianReal_le {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 3 P) (hind : iIndepFun X P)
    (hB : 0 < ∑ i, Var[X i; P]) (x : ℝ) :
    |P.real {ω | (∑ i, (X i ω - P[X i])) / √(∑ i, Var[X i; P]) ≤ x} -
        cdf (gaussianReal 0 1) x| ≤
      7 * (∑ i, ∫ ω, |X i ω - P[X i]| ^ 3 ∂P) / (∑ i, Var[X i; P]) ^ ((3 : ℝ) / 2) := by
  have := hind.isProbabilityMeasure
  set B := ∑ i, Var[X i; P]
  have hs : 0 < √B := Real.sqrt_pos.2 hB
  let Y (i : ι) (ω : Ω) : ℝ := (X i ω - P[X i]) / √B
  have hY (i) : MemLp (Y i) 3 P := by
    simpa only [Y, div_eq_mul_inv, Pi.sub_apply] using ((hX i).sub (memLp_const _)).mul_const (√B)⁻¹
  have hφ (i) : Measurable fun y : ℝ ↦ (y - P[X i]) / √B := by fun_prop
  have hYind : iIndepFun Y P := hind.comp _ hφ
  have hY0 (i) : P[Y i] = 0 := by
    simp [Y, integral_div, integral_sub ((hX i).integrable (by norm_num)) (integrable_const _)]
  have hY2 (i) : ∫ ω, Y i ω ^ 2 ∂P = Var[X i; P] / B := by
    simp only [Y, div_pow, Real.sq_sqrt hB.le, integral_div]
    rw [variance_eq_integral (hX i).aestronglyMeasurable.aemeasurable]
  have hY3 (i) : ∫ ω, |Y i ω| ^ 3 ∂P = (∫ ω, |X i ω - P[X i]| ^ 3 ∂P) / √B ^ 3 := by
    simp only [Y, abs_div, abs_of_pos hs, div_pow, integral_div]
  have h1 : ∑ i, ∫ ω, Y i ω ^ 2 ∂P = 1 := by
    simp only [hY2, ← Finset.sum_div]
    exact div_self hB.ne'
  have hm : AEMeasurable (fun ω ↦ ∑ i, Y i ω) P :=
    (memLp_finsetSum _ fun i _ ↦ hY i).aestronglyMeasurable.aemeasurable
  have h := abs_cdf_map_sum_sub_cdf_gaussianReal_le hY hYind hY0 h1 x
  have := (Measure.isProbabilityMeasure_map_iff hm).2 ‹_›
  rw [cdf_eq_real (P.map _), map_measureReal_apply_of_aemeasurable hm measurableSet_Iic] at h
  simp only [hY3, ← Finset.sum_div, ← mul_div_assoc] at h
  rw [Real.rpow_div_two_eq_sqrt 3 hB.le, Real.rpow_ofNat]
  simpa only [Y, ← Finset.sum_div, Set.preimage, mem_Iic] using h

/-- **The Berry–Esseen theorem for identically distributed variables.** Let the `X i`, `i ∈ ι`, be
independent with the law of a random variable `Z` with a finite third moment and variance
`σ² > 0`, and let `n > 0` be the number of indices. The distribution function of
`(∑ i, (X i - E Z)) / (σ √n)` differs from the standard normal one by at most
`7 E |Z - E Z|³ / (σ³ √n)` at every point. -/
theorem _root_.MeasureTheory.MemLp.abs_measureReal_sum_div_sqrt_card_sub_cdf_gaussianReal_le
    {ι : Type*} [Fintype ι]
    [Nonempty ι] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {X : ι → Ω → ℝ}
    {Z : Ω' → ℝ} (hZ : MemLp Z 3 P') (hident : ∀ i, IdentDistrib (X i) Z P P')
    (hind : iIndepFun X P) (hσ : 0 < Var[Z; P']) (x : ℝ) :
    |P.real {ω | (∑ i, (X i ω - P'[Z])) / (√Var[Z; P'] * √(Fintype.card ι)) ≤ x} -
        cdf (gaussianReal 0 1) x| ≤
      7 * (∫ ω, |Z ω - P'[Z]| ^ 3 ∂P') / (√Var[Z; P'] ^ 3 * √(Fintype.card ι)) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hmean (i) : P[X i] = P'[Z] := (hident i).integral_eq
  have hφ : Measurable fun y : ℝ ↦ |y - P'[Z]| ^ 3 := by fun_prop
  have hthird (i) : ∫ ω, |X i ω - P'[Z]| ^ 3 ∂P = ∫ ω, |Z ω - P'[Z]| ^ 3 ∂P' :=
    ((hident i).comp hφ).integral_eq
  have h := abs_measureReal_sum_div_sqrt_sub_cdf_gaussianReal_le
    (fun i ↦ (hident i).memLp_iff.2 hZ) hind
    (by simp [(hident _).variance_eq, hσ, Fintype.card_pos]) x
  simp only [hmean, hthird, (hident _).variance_eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  rw [mul_comm (Fintype.card ι : ℝ) Var[Z; P'], Real.sqrt_mul hσ.le] at h
  refine h.trans_eq ?_
  have hpow : (Var[Z; P'] * Fintype.card ι) ^ ((3 : ℝ) / 2) =
      √Var[Z; P'] ^ 3 * (√(Fintype.card ι) * Fintype.card ι) := by
    rw [Real.rpow_div_two_eq_sqrt 3 (by positivity), Real.rpow_ofNat, Real.sqrt_mul hσ.le, mul_pow,
      pow_succ' √(Fintype.card ι : ℝ), Real.sq_sqrt hn.le]
  rw [hpow]
  field_simp

end TauCeti
