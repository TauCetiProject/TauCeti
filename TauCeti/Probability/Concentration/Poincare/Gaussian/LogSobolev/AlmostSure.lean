/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# Almost sure Gaussian concentration of Lipschitz functions

Let `G n` be an array of independent standard Gaussian coordinates for each `n`, with any coupling
across `n`, and let `F n` be a function of the array that is `c / √(n + 1)`-Lipschitz for the
Euclidean norm. Gaussian concentration
(`ProbabilityTheory.HasLaw.measureReal_abs_sub_integral_ge_le_of_lipschitzWith_pi`) bounds the
probability that `F n (G n)` deviates from its mean by at least `ε` by
`2 exp (-ε² (n + 1) / (2 c²))`.
These tails are summable in `n`, so by the Borel–Cantelli lemma
(`TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top`) `F n (G n)` is almost surely
asymptotic to its mean. This is the scale of the GOE and GUE, whose spectral statistics are
`N^(-1/2)`-Lipschitz functions of the Gaussian array.

## Main results

* `TauCeti.Probability.ae_tendsto_sub_integral_of_lipschitzWith`: for arrays of independent
  standard Gaussians, with any coupling across `n`, a sequence of `c / √(n + 1)`-Lipschitz
  real functions of the arrays is almost surely asymptotic to its mean.
* `TauCeti.Probability.ae_tendsto_sub_integral_of_lipschitzWith_complex`: the same for complex
  functions.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Almost sure Gaussian concentration at the scale `n^(-1/2)`.** Let each array `G n`, indexed
by a finite type `ι n`, have independent standard Gaussian coordinates, with any coupling across
`n`, and let each `F n` be `c / √(n + 1)`-Lipschitz for the Euclidean norm. Then almost surely
`F n (G n)` minus its mean tends to `0`. -/
theorem ae_tendsto_sub_integral_of_lipschitzWith {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {G : ∀ n, Ω → ι n → ℝ} (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {c : ℝ≥0} {F : ∀ n, EuclideanSpace ℝ (ι n) → ℝ}
    (hF : ∀ n : ℕ, LipschitzWith (c / NNReal.sqrt (n + 1)) (F n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n (WithLp.toLp 2 (G n ω)) -
      ∫ ω', F n (WithLp.toLp 2 (G n ω')) ∂P) atTop (𝓝 0) := by
  have := (hG 0).isProbabilityMeasure
  refine TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top (g := 0) fun ε hε ↦ ?_
  set a : ℝ := ε ^ 2 / (2 * ((c : ℝ) + 1) ^ 2) with ha_def
  have ha : 0 < a := by positivity
  -- With the Lipschitz constants weakened to `(c + 1) / √(n + 1)`, Gaussian concentration bounds
  -- the `n`-th deviation probability by `2 exp (-a (n + 1))`, a geometric sequence.
  have hbound (n : ℕ) : P {ω | ε ≤ dist (F n (WithLp.toLp 2 (G n ω)) -
      ∫ ω', F n (WithLp.toLp 2 (G n ω')) ∂P) ((0 : Ω → ℝ) ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-a) * Real.exp (-a) ^ n) := by
    have hK : LipschitzWith ((c + 1) / NNReal.sqrt (n + 1)) (F n) :=
      (hF n).weaken (by gcongr; exact le_self_add)
    have h := (hG n).measureReal_abs_sub_integral_ge_le_of_lipschitzWith_pi hK hε.le
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
    rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2
    push_cast
    rw [div_pow, Real.sq_sqrt (by positivity), ha_def]
    field_simp
    ring
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ha))).mul_left _).tsum_ofReal_ne_top

/-- The complex-valued form of `TauCeti.Probability.ae_tendsto_sub_integral_of_lipschitzWith`: if
each `F n` is a `c / √(n + 1)`-Lipschitz complex function on the Euclidean space of the array `G n`
of independent standard Gaussian coordinates, with any coupling across `n`, then almost surely
`F n (G n)` minus its mean tends to `0`. -/
theorem ae_tendsto_sub_integral_of_lipschitzWith_complex {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {G : ∀ n, Ω → ι n → ℝ} (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {c : ℝ≥0} {F : ∀ n, EuclideanSpace ℝ (ι n) → ℂ}
    (hF : ∀ n : ℕ, LipschitzWith (c / NNReal.sqrt (n + 1)) (F n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n (WithLp.toLp 2 (G n ω)) -
      ∫ ω', F n (WithLp.toLp 2 (G n ω')) ∂P) atTop (𝓝 0) := by
  -- A Lipschitz function is integrable under the standard Gaussian law of the array.
  have hint (n : ℕ) : Integrable (fun ω ↦ F n (WithLp.toLp 2 (G n ω))) P :=
    (HasLaw.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩ (hG n)).integrable_comp
      (IsGaussian.integrable_of_lipschitzWith (hF n))
  have hre := ae_tendsto_sub_integral_of_lipschitzWith hG (F := fun n x ↦ (F n x).re)
    fun n ↦ lipschitzWith_iff_norm_sub_le.2 fun x y ↦ by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (lipschitzWith_iff_norm_sub_le.1 (hF n) x y)
  have him := ae_tendsto_sub_integral_of_lipschitzWith hG (F := fun n x ↦ (F n x).im)
    fun n ↦ lipschitzWith_iff_norm_sub_le.2 fun x y ↦ by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (lipschitzWith_iff_norm_sub_le.1 (hF n) x y)
  filter_upwards [hre, him] with ω hr hi
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ Complex.norm_le_abs_re_add_abs_im _) ?_
  simpa only [← RCLike.re_to_complex, ← RCLike.im_to_complex, map_sub, integral_re (hint _),
    integral_im (hint _), abs_zero, add_zero] using hr.abs.add hi.abs

end TauCeti.Probability
