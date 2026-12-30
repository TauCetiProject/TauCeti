/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Moments.Tail.Basic
import TauCeti.Probability.StrongLaw

/-!
# Quadratic expansion of sums of logarithms over a sample

Let `x 1, …, x n` be independent with law `P`, and let `W n` be real functions of size `n^{-1/2}`
in `L²(P)`: `√n W n → g` in `L²(P)`, where `∫ g dP = 0`. The logarithm of the product
`∏ i, (1 + W n (x i) / 2) ^ 2` is a sum of `n` terms `2 log (1 + W n / 2) = W n - W n ^ 2 / 4 + …`,
in which the linear and the quadratic term both contribute at order one:

* `∑ i, W n (x i)` is `n^{-1/2} ∑ i, g (x i)` plus the limit of the means `n ∫ W n dP`, by
  Chebyshev's inequality;
* `∑ i, W n (x i) ^ 2 → ∫ g² dP`, by Markov's inequality and the weak law of large numbers for `g²`;
* the remainders sum to `o(1)`: `n P(|W n| > δ) → 0` for every `δ > 0`, and for `|W n| ≤ δ ≤ 1` the
  remainder is at most `δ W n ^ 2`.

With `1 + W n / 2` the square root of a likelihood ratio, this is the analytic part of Le Cam's
theorem that experiments differentiable in quadratic mean are locally asymptotically normal. The
factor `1 / 2` and the square are the normalization of that application.

## Main results

* `TauCeti.tendstoInProbability_sum_two_mul_log_one_add_sub`: the expansion.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, proof of
  Theorem 7.2, pp. 94–95.
* B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
  `CKSD/Asymptotics/LAN/LeCam.lean`, a formalization for positive densities, whose
  decomposition into linear part, quadratic part and Taylor remainder is followed here.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {W : ℕ → X → ℝ} {g : X → ℝ}

/-- The second-order Taylor bound for `2 log (1 + w / 2)` at `w = 0`. -/
private theorem abs_two_mul_log_sub_le {δ w : ℝ} (hδ : δ ≤ 1) (hw : |w| ≤ δ) :
    |2 * Real.log (1 + w / 2) - w + w ^ 2 / 4| ≤ δ * w ^ 2 := by
  have h2 : |-(w / 2)| = |w| / 2 := by rw [abs_neg, abs_div, abs_two]
  have h := Real.abs_log_sub_add_sum_range_le (x := -(w / 2)) (by rw [h2]; linarith) 2
  rw [h2] at h
  have hle : (|w| / 2) ^ (2 + 1) / (1 - |w| / 2) ≤ |w| ^ 3 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg w) 3]
  have heq : 2 * Real.log (1 + w / 2) - w + w ^ 2 / 4 =
      2 * ((∑ i ∈ Finset.range 2, (-(w / 2)) ^ (i + 1) / (i + 1)) + Real.log (1 - -(w / 2))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add]
    push_cast
    ring
  rw [heq, abs_mul, abs_two]
  have h3 : |w| ^ 3 ≤ δ * w ^ 2 := by
    rw [pow_succ', ← sq_abs w]
    gcongr
  have h4 : 0 ≤ |w| ^ 3 := by positivity
  linarith [h.trans hle]

/-- The weak law of large numbers for samples of size `n`, for real statistics. -/
private theorem tendstoInProbability_inv_mul_sum {s : X → ℝ} (hs : Integrable s P) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (n : ℝ)⁻¹ * ∑ i, s (x i)) atTop (∫ x, s x ∂P) := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦
    Probability.tendsto_measure_le_dist_of_hasLaw_pi_of_ae_tendsto_infinitePi
      (μ := fun _ : ℕ ↦ P) (ι := fun n ↦ Fin n) (f := fun _ ↦ Fin.val)
      (F := fun (n : ℕ) x ↦ (n : ℝ)⁻¹ * ∑ i, s (x i)) (fun _ ↦ Fin.val_injective)
      (fun _ ↦ ProbabilityTheory.HasLaw.id) (fun n ↦ ?_) ?_ hε
  · exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hs.aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ i)).const_mul _
  · filter_upwards [Probability.strong_law_ae_infinitePi P hs] with ω hω
    simpa only [Fin.sum_univ_eq_sum_range fun i ↦ s (ω i), smul_eq_mul] using hω

omit [IsProbabilityMeasure P] in
/-- Eventually `√n W n - g`, hence `W n`, is square integrable. -/
private theorem eventually_memLp
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0))
    (hg : MemLp g 2 P) : ∀ᶠ n in atTop, MemLp (W n) 2 P := by
  filter_upwards [hlim.eventually_lt_const ENNReal.zero_lt_top, eventually_gt_atTop 0] with n hn h0
  have hn' : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 h0)).ne'
  have h := (((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hn).add hg).const_mul (√(n : ℝ))⁻¹
  refine h.ae_eq (.of_forall fun x ↦ ?_)
  simp [inv_mul_cancel_left₀ hn']

/-- The function `g` has mean zero: `∫ g` is the limit of `√n ∫ W n = n^{-1/2} (n ∫ W n)`. -/
private theorem integral_eq_zero_of_tendsto {c : ℝ} (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0))
    (hmean : Tendsto (fun n : ℕ ↦ n * ∫ x, W n x ∂P) atTop (𝓝 c)) : ∫ x, g x ∂P = 0 := by
  have hW : ∀ᶠ n : ℕ in atTop, Integrable (fun x ↦ √n * W n x) P :=
    (eventually_memLp hlim hg).mono fun n hn ↦ (hn.integrable one_le_two).const_mul _
  have hL1 : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h0 := (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul hmean
  rw [zero_mul] at h0
  refine tendsto_nhds_unique (tendsto_integral_of_L1' g hW hL1)
    (h0.congr fun n ↦ ?_)
  rw [integral_const_mul, ← mul_assoc]
  simp [← div_eq_inv_mul]

/-- The linear part of the expansion: the sums of `W n` are those of `g / √n`, up to a constant. -/
private theorem tendstoInProbability_sum_sub {c : ℝ} (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0))
    (hmean : Tendsto (fun n : ℕ ↦ n * ∫ x, W n x ∂P) atTop (𝓝 c)) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, W n (x i) - (√n)⁻¹ * ∑ i, g (x i)) atTop c := by
  have hg0 := integral_eq_zero_of_tendsto hg hlim hmean
  refine .of_tendsto_center hmean fun ε hε ↦ ?_
  have hb : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P ^ 2 /
      ENNReal.ofReal ε ^ 2) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.div_const (ENNReal.Tendsto.pow (n := 2) hlim)
      (b := ENNReal.ofReal ε ^ 2) (.inr (pow_ne_zero 2 (ENNReal.ofReal_pos.2 hε).ne'))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_memLp hlim hg, eventually_gt_atTop 0] with n hW h0
  have hn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 h0)
  have hint : ∫ x, (W n x - (√n)⁻¹ * g x) ∂P = ∫ x, W n x ∂P := by
    rw [integral_sub (hW.integrable one_le_two) ((hg.integrable one_le_two).const_mul _),
      integral_const_mul, hg0, mul_zero, sub_zero]
  have h := measure_pi_le_abs_sum_sub_integral_le (ι := Fin n) (ν := P)
    (fun x ↦ W n x - (√n)⁻¹ * g x) hε
  have hnorm : (n : ℝ≥0∞) * eLpNorm (fun x ↦ W n x - (√n)⁻¹ * g x) 2 P ^ 2 =
      eLpNorm ((fun x ↦ √n * W n x) - g) 2 P ^ 2 := by
    have : ((fun x ↦ √n * W n x) - g) = √(n : ℝ) • fun x ↦ W n x - (√n)⁻¹ * g x := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [this, eLpNorm_const_smul, mul_pow, Real.eNorm_of_nonneg hn.le,
      ← ENNReal.ofReal_pow hn.le, Real.sq_sqrt n.cast_nonneg, ENNReal.ofReal_natCast]
  rw [hint, Fintype.card_fin, hnorm] at h
  refine le_of_eq_of_le (congrArg _ (Set.ext fun x ↦ ?_)) h
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The quadratic part of the expansion: `∑ i, W n (x i) ^ 2 → ∫ g ^ 2` in probability. -/
private theorem tendstoInProbability_sum_sq (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0)) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, W n (x i) ^ 2) atTop (∫ x, g x ^ 2 ∂P) := by
  have hsq := tendsto_eLpNorm_norm_sq_sub hg hlim
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hdiff : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, (W n (x i) ^ 2 - (n : ℝ)⁻¹ * g (x i) ^ 2)) atTop (0 : ℝ) := by
    refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
    have hb := ENNReal.Tendsto.div_const hsq
      (b := ENNReal.ofReal ε) (.inr (ENNReal.ofReal_pos.2 hε).ne')
    rw [ENNReal.zero_div] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n h0
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    have h := measure_pi_le_abs_sum_le_eLpNorm_one (ι := Fin n) (ν := P)
      (fun x ↦ W n x ^ 2 - (n : ℝ)⁻¹ * g x ^ 2) hε
    have hnorm : (n : ℝ≥0∞) * eLpNorm (fun x ↦ W n x ^ 2 - (n : ℝ)⁻¹ * g x ^ 2) 1 P =
        eLpNorm (fun x ↦ (√n * W n x) ^ 2 - g x ^ 2) 1 P := by
      have : (fun x ↦ (√n * W n x) ^ 2 - g x ^ 2) =
          (n : ℝ) • fun x ↦ W n x ^ 2 - (n : ℝ)⁻¹ * g x ^ 2 := by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt n.cast_nonneg]
        field_simp
      rw [this, eLpNorm_const_smul, Real.eNorm_of_nonneg n.cast_nonneg, ENNReal.ofReal_natCast]
    rw [Fintype.card_fin, hnorm] at h
    simpa only [Real.dist_eq, sub_zero] using h
  have h := hdiff.add (tendstoInProbability_inv_mul_sum hg.integrable_sq)
  rw [zero_add] at h
  refine h.of_dist_le (.of_forall fun n ↦ .of_forall fun x ↦ le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, sub_add_cancel]

/-- If `|w| > δ`, then `r w` is far from `y` or `y` is large. -/
private theorem le_abs_sub_or_lt_sq {δ r w y : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hw : δ < |w|) :
    δ / 2 * r ≤ |r * w - y| ∨ δ ^ 2 / 4 * r ^ 2 < y ^ 2 := by
  by_contra! hcon
  have h1 : |y| ≤ δ / 2 * r :=
    abs_le_of_sq_le_sq (hcon.2.trans_eq (by ring)) (by positivity)
  have h2 : r * |w| ≤ |r * w - y| + |y| := by
    rw [← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr]
    simpa using abs_add_le (r * w - y) y
  nlinarith [mul_le_mul_of_nonneg_left hw.le hr]

/-- The probability that some `|W n (x i)|` exceeds `δ` tends to `0`: in fact
`n P(|W n| > δ) → 0`. -/
private theorem tendsto_mul_measure_lt_abs (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * P {x | δ < |W n x|}) atTop (𝓝 0) := by
  set a : ℝ := δ ^ 2 / 4 with ha
  have ha0 : 0 < a := by positivity
  have hA : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha0).ne'
  -- the tail of `g ^ 2` is `o(1 / t)`
  have htail : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (a * n * P.real {x | a * n < g x ^ 2})) atTop
      (𝓝 0) := by
    have h := hg.integrable_sq.tendsto_mul_measureReal_gt.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha0)
    simpa using ENNReal.tendsto_ofReal h
  have hb := ENNReal.Tendsto.div_const ((ENNReal.Tendsto.pow (n := 2) hlim).add htail)
    (b := ENNReal.ofReal a) (.inr hA)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    ENNReal.zero_div] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
    fun n ↦ ?_
  have hV := mul_meas_ge_le_pow_eLpNorm' P two_ne_zero ENNReal.ofNat_ne_top
    (f := (fun x ↦ √n * W n x) - g) (ENNReal.ofReal (δ / 2 * √n))
  have hpow : ENNReal.ofReal (δ / 2 * √n) ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal a * n := by
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow,
      Real.sq_sqrt n.cast_nonneg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ha]
    congr 2
    ring
  rw [hpow, ENNReal.toReal_ofNat, ENNReal.rpow_two] at hV
  rw [ENNReal.le_div_iff_mul_le (.inl hA) (.inl ENNReal.ofReal_ne_top), mul_comm, ← mul_assoc]
  have hsub : {x | δ < |W n x|} ⊆
      {x | ENNReal.ofReal (δ / 2 * √n) ≤ ‖((fun x ↦ √n * W n x) - g) x‖ₑ} ∪
        {x | a * n < g x ^ 2} := fun x hx ↦ by
    simp only [mem_union, mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, Pi.sub_apply,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
    simpa only [ha, Real.sq_sqrt n.cast_nonneg] using
      le_abs_sub_or_lt_sq hδ.le (Real.sqrt_nonneg n) hx (y := g x)
  calc ENNReal.ofReal a * n * P {x | δ < |W n x|}
      ≤ ENNReal.ofReal a * n * (P _ + P _) := by
        gcongr
        exact (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ _ := by
        rw [mul_add]
        refine add_le_add hV (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal, ENNReal.ofReal_mul ha0.le,
          ENNReal.ofReal_natCast]

/-- The Taylor remainders of `2 log (1 + W n / 2)` sum to `o(1)` in probability. -/
private theorem tendstoInProbability_sum_remainder (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0)) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, (2 * Real.log (1 + W n (x i) / 2) - W n (x i) + W n (x i) ^ 2 / 4))
      atTop (0 : ℝ) := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  set K := ∫ x, g x ^ 2 ∂P
  have hK : 0 ≤ K := integral_nonneg fun x ↦ sq_nonneg _
  -- a truncation level at which the remainders are at most `ε / 2` once `∑ W ^ 2 ≤ K + 1`
  set δ := min 1 (ε / (2 * (K + 1)))
  have hδ : 0 < δ := by positivity
  have hδK : δ * (K + 1) < ε := by
    have h : δ * (K + 1) ≤ ε / (2 * (K + 1)) * (K + 1) := by gcongr; exact min_le_right _ _
    have h' : ε / (2 * (K + 1)) * (K + 1) = ε / 2 := by field_simp
    linarith
  have hb := (tendsto_mul_measure_lt_abs hg hlim hδ).add
    (tendstoInProbability_iff_dist.1 (tendstoInProbability_sum_sq hg hlim) 1 one_pos)
  rw [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_memLp hlim hg] with n hW
  have hunion : (Measure.pi fun _ : Fin n ↦ P) (⋃ i, {x | δ < |W n (x i)|}) ≤
      n * P {x | δ < |W n x|} := by
    refine (measure_iUnion_fintype_le _ _).trans_eq ?_
    have h (i : Fin n) : (Measure.pi fun _ : Fin n ↦ P) {x | δ < |W n (x i)|} =
        P {x | δ < |W n x|} :=
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).measure_preimage
        (nullMeasurableSet_lt aemeasurable_const hW.aestronglyMeasurable.norm.aemeasurable)
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (measure_mono fun x hx ↦ ?_).trans
    ((measure_union_le _ _).trans (by gcongr))
  by_contra hcon
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, not_le,
    Real.dist_eq] at hcon
  rw [mem_ofPred_eq, Real.dist_eq, sub_zero] at hx
  have h1 : ∑ i, W n (x i) ^ 2 ≤ K + 1 := by linarith [(abs_lt.1 hcon.2).2]
  have h2 : ε ≤ δ * ∑ i, W n (x i) ^ 2 := by
    refine hx.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ abs_two_mul_log_sub_le (min_le_left _ _) (hcon.1 i)
  nlinarith

/-- **Quadratic expansion of a sum of logarithms.** Let `x` be a sample of size `n` from `P`, let
`g ∈ L²(P)`, and let `W n` satisfy `√n W n → g` in `L²(P)` and `n ∫ W n dP → c`. Then, in
probability,
`∑ i, 2 log (1 + W n (x i) / 2) - n^{-1/2} ∑ i, g (x i) → c - (∫ g² dP) / 4`.

The two limits force `∫ g dP = 0`. Conversely, `√n W n → g` and `∫ g dP = 0` give only
`∫ W n dP = o(n^{-1/2})`, so the limit of the means is a separate hypothesis. The
logarithm is Mathlib's, with `log 0 = 0` and `log x = log |x|`; nothing is assumed about the sign
of `1 + W n / 2`, because the probability that some `|W n (x i)|` exceeds a fixed level tends to
`0`. -/
theorem tendstoInProbability_sum_two_mul_log_one_add_sub {c : ℝ} (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0))
    (hmean : Tendsto (fun n : ℕ ↦ n * ∫ x, W n x ∂P) atTop (𝓝 c)) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, 2 * Real.log (1 + W n (x i) / 2) - (√n)⁻¹ * ∑ i, g (x i)) atTop
      (c - (∫ x, g x ^ 2 ∂P) / 4) := by
  have h := ((tendstoInProbability_sum_sub hg hlim hmean).add
    ((tendstoInProbability_sum_sq hg hlim).const_smul (-(4 : ℝ)⁻¹))).add
      (tendstoInProbability_sum_remainder hg hlim)
  have hc : c + -(4 : ℝ)⁻¹ • (∫ x, g x ^ 2 ∂P) + 0 = c - (∫ x, g x ^ 2 ∂P) / 4 := by
    rw [smul_eq_mul]; ring
  rw [hc] at h
  refine h.of_dist_le (.of_forall fun n ↦ .of_forall fun x ↦ le_of_eq ?_)
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, smul_eq_mul]
  ring

end TauCeti
