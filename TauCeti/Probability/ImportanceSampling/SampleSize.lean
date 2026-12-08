/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.ImportanceSampling.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Importance sampling: the sample size and the Kullback–Leibler divergence

Chatterjee and Diaconis showed that importance sampling of a target `p` from a proposal `q` needs
about `exp L` samples, where `L` is the Kullback–Leibler divergence of `p` from `q`, provided the
log-likelihood ratio `log w` of the importance weight `w = dp/dq` (`TauCeti.isWeight p q`)
concentrates near `L`. This file proves both halves of that statement.

* `TauCeti.integral_abs_isEstimator_sub_le`: with `n ≥ exp (L + t)` pairwise independent samples
  of law `q`, the importance sampling estimate of `∫ f dp` has mean absolute error at most
  `‖f‖ (exp (-t / 4) + 2 √(p {log w > L + t / 2}))`, where `‖f‖ = √(∫ f² dp)` is the norm of `f`
  in `L²(p)`.
* `TauCeti.measureReal_isEstimator_one_ge_le`: with only `n ≤ exp (L - t)` samples of law `q`
  (no independence is needed), the estimate of `∫ 1 dp = 1` reaches `1 - δ` with probability at
  most `exp (-t / 2) + p {log w ≤ L - t / 2} / (1 - δ)`.

Both bounds are small when `t` is large and `log w` is concentrated near `L` under `p`. The
divergence enters only through the level at which the weight is truncated, and the two bounds hold
with any level `a` in place of `exp (L ± t / 2)` (any real `a` in the first, any `a > 0` in the
second): `TauCeti.integral_abs_isEstimator_sub_le_sqrt_mul` and
`TauCeti.measureReal_isEstimator_one_ge_le_div_add`. The first rests on
`TauCeti.integral_abs_isEstimator_sub_le_sqrt`, which bounds the mean absolute error by the root
of the second moment `∫ f² w dp` divided by `n`.

The first bound splits `f` at the level `{w ≤ a}`: the truncated part has variance at most
`a ‖f‖² / n`, and each appearance of the remainder costs at most `‖f‖ √(p {w > a})` by the
Cauchy–Schwarz inequality. Only the support condition `p.withDensity (‖f ·‖ₑ) ≪ q`, which makes
the estimate unbiased, is assumed in place of `p ≪ q`. The second bound is a union bound on the
event that some sampled weight is at least `a`, together with Markov's inequality for the average
of the truncated weights.

## References

* Sourav Chatterjee and Persi Diaconis, *The sample size required in importance sampling*,
  Ann. Appl. Probab. 28 (2018), 1099–1135, arXiv:1511.01437, Theorem 1.1 and its proof in
  Section 4.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real InformationTheory

namespace TauCeti

variable {α Ω : Type*} [MeasurableSpace α] {mΩ : MeasurableSpace Ω} {p q : Measure α}
  {f : α → ℝ} {P : Measure Ω} {X : ℕ → Ω → α}

/-! ### Enough samples: the mean absolute error -/

/-- **Mean absolute error from the second moment.** Under the support condition, for
`f w ∈ L²(q)` and `n ≠ 0` pairwise independent samples of law `q`, the importance sampling estimate
of `∫ f dp` has mean absolute error at most `√((∫ f² w dp) / n)`, where `w` is the importance
weight `dp/dq`. -/
theorem integral_abs_isEstimator_sub_le_sqrt [SigmaFinite p] [IsProbabilityMeasure P]
    (hX : ∀ i, HasLaw (X i) q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hf : AEStronglyMeasurable f p) (hfq : p.withDensity (‖f ·‖ₑ) ≪ q)
    (hfw : MemLp (fun x ↦ f x * isWeight p q x) 2 q) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, |isEstimator p q f X n ω - ∫ x, f x ∂p| ∂P ≤
      √((∫ x, f x ^ 2 * isWeight p q x ∂p) / n) := by
  have := (hX 0).isProbabilityMeasure_iff.1 ‹_›
  have hint : Integrable f p := (integrable_mul_isWeight_iff hf hfq).1 (hfw.integrable one_le_two)
  have hI : MemLp (isEstimator p q f X n) 2 P := by
    simp_rw [funext (isEstimator_def p q f X n)]
    exact (memLp_finsetSum _ fun i _ ↦ (hX i).memLp_fun_comp hfw).const_mul _
  have hdev : Integrable (fun ω ↦ |isEstimator p q f X n ω - ∫ x, f x ∂p| ^ 2) P := by
    simpa only [sq_abs, Pi.sub_apply] using (hI.sub (memLp_const (∫ x, f x ∂p))).integrable_sq
  have hvar : ∫ ω, |isEstimator p q f X n ω - ∫ x, f x ∂p| ^ 2 ∂P =
      Var[isEstimator p q f X n; P] := by
    simp_rw [sq_abs]
    rw [variance_eq_integral hI.aemeasurable, integral_isEstimator hX hint hfq hn]
  refine (le_abs_self _).trans ((hdev.abs_integral_le_sqrt_integral_sq prob_le_one).trans ?_)
  rw [hvar, variance_isEstimator hX hindep hf hfq hfw n]
  gcongr
  linarith [sq_nonneg (∫ x, f x ∂p)]

/-- Splitting the integrand: the mean absolute error of the importance sampling estimate for
`f₁ + f₂` is at most that for `f₁` plus `2 ∫ |f₂| dp`. -/
private theorem integral_abs_isEstimator_add_sub_le [SigmaFinite p] [IsProbabilityMeasure P]
    (hX : ∀ i, HasLaw (X i) q P) {f₁ f₂ : α → ℝ} (hf₁ : Integrable f₁ p)
    (hf₂ : Integrable f₂ p) (n : ℕ) :
    ∫ ω, |isEstimator p q (f₁ + f₂) X n ω - ∫ x, (f₁ + f₂) x ∂p| ∂P ≤
      ∫ ω, |isEstimator p q f₁ X n ω - ∫ x, f₁ x ∂p| ∂P + 2 * ∫ x, |f₂ x| ∂p := by
  have hint₁ : Integrable (fun ω ↦ |isEstimator p q f₁ X n ω - ∫ x, f₁ x ∂p|) P :=
    ((integrable_isEstimator hX hf₁ n).sub (integrable_const _)).abs
  have hint₂ : Integrable (fun ω ↦ |isEstimator p q f₂ X n ω|) P :=
    (integrable_isEstimator hX hf₂ n).abs
  have hint₁₂ : Integrable (fun ω ↦ |isEstimator p q f₁ X n ω - ∫ x, f₁ x ∂p| +
      |isEstimator p q f₂ X n ω|) P := hint₁.add hint₂
  calc ∫ ω, |isEstimator p q (f₁ + f₂) X n ω - ∫ x, (f₁ + f₂) x ∂p| ∂P
      ≤ ∫ ω, (|isEstimator p q f₁ X n ω - ∫ x, f₁ x ∂p| + |isEstimator p q f₂ X n ω| +
          |∫ x, f₂ x ∂p|) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hint₁₂.add (integrable_const _)) (ae_of_all _ fun ω ↦ ?_)
        simp only [isEstimator_add, Pi.add_apply]
        rw [integral_add hf₁ hf₂]
        have h3 := abs_add_three (isEstimator p q f₁ X n ω - ∫ x, f₁ x ∂p)
          (isEstimator p q f₂ X n ω) (-∫ x, f₂ x ∂p)
        rw [abs_neg] at h3
        exact le_of_eq_of_le (congrArg abs (by ring)) h3
    _ = ∫ ω, |isEstimator p q f₁ X n ω - ∫ x, f₁ x ∂p| ∂P + ∫ ω, |isEstimator p q f₂ X n ω| ∂P +
          |∫ x, f₂ x ∂p| := by
        rw [integral_add hint₁₂ (integrable_const _), integral_add hint₁ hint₂,
          integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, |isEstimator p q f₁ X n ω - ∫ x, f₁ x ∂p| ∂P + 2 * ∫ x, |f₂ x| ∂p := by
        have h₁ := integral_abs_isEstimator_le hX hf₂ n
        have h₂ : |∫ x, f₂ x ∂p| ≤ ∫ x, |f₂ x| ∂p := abs_integral_le_integral_abs
        linarith

/-- The part `f₁` of `f` where the importance weight is at most `a ≥ 0` has second moment
`∫ f₁² w dp ≤ a ∫ f² dp`, so its importance sampling estimate has mean absolute error at most
`√(a / n) √(∫ f² dp)`. -/
private theorem integral_abs_isEstimator_indicator_le_sub_le [IsFiniteMeasure p]
    [IsProbabilityMeasure P] (hX : ∀ i, HasLaw (X i) q P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hf : MemLp f 2 p)
    (hfq : p.withDensity (‖f ·‖ₑ) ≪ q) {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, |isEstimator p q ({x | isWeight p q x ≤ a}.indicator f) X n ω -
        ∫ x, {x | isWeight p q x ≤ a}.indicator f x ∂p| ∂P ≤
      √(a / n) * √(∫ x, f x ^ 2 ∂p) := by
  set w := isWeight p q
  set f₁ := {x | w x ≤ a}.indicator f
  have hf₁ : MemLp f₁ 2 p :=
    hf.indicator (measurableSet_le (measurable_isWeight p q) measurable_const).nullMeasurableSet
  have hfq₁ : p.withDensity (‖f₁ ·‖ₑ) ≪ q :=
    (Measure.absolutelyContinuous_of_le
      (withDensity_mono (ae_of_all _ fun x ↦ eNorm_indicator_le_eNorm_self f x))).trans hfq
  have hle₁ (x : α) : f₁ x ^ 2 * w x ≤ a * f₁ x ^ 2 := by
    by_cases hx : w x ≤ a
    · rw [mul_comm a]
      exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    · simp [f₁, hx]
  have hm₁ : AEStronglyMeasurable (fun x ↦ f₁ x * w x) q :=
    (integrable_mul_isWeight (hf₁.integrable one_le_two)).aestronglyMeasurable
  have hfw₁ : MemLp (fun x ↦ f₁ x * w x) 2 q := by
    refine (memLp_two_iff_integrable_sq hm₁).2 <|
      ((integrable_mul_isWeight (q := q) hf₁.integrable_sq).const_mul a).mono' (hm₁.pow 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, sq (w x), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle₁ x) (isWeight_nonneg p q x)
  refine (integral_abs_isEstimator_sub_le_sqrt hX hindep hf₁.aestronglyMeasurable hfq₁ hfw₁
    hn).trans ?_
  rw [← Real.sqrt_mul (div_nonneg ha n.cast_nonneg), div_mul_eq_mul_div]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ n.cast_nonneg)
  calc ∫ x, f₁ x ^ 2 * w x ∂p ≤ ∫ x, a * f₁ x ^ 2 ∂p :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _)
          (isWeight_nonneg p q x)) (hf₁.integrable_sq.const_mul a) (ae_of_all _ hle₁)
    _ ≤ a * ∫ x, f x ^ 2 ∂p := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left (integral_mono hf₁.integrable_sq hf.integrable_sq
          fun x ↦ ?_) ha
        by_cases hx : w x ≤ a
        · rw [show f₁ x = f x from Set.indicator_of_mem (s := {x | w x ≤ a}) hx f]
        · rw [show f₁ x = 0 from Set.indicator_of_notMem (s := {x | w x ≤ a}) hx f,
            zero_pow two_ne_zero]
          positivity

/-- **Mean absolute error of importance sampling at a truncation level.** Under the support
condition, for `f ∈ L²(p)`, `n ≠ 0` pairwise independent samples of law `q` and any level `a`, the
importance sampling estimate of `∫ f dp` has mean absolute error at most
`√(∫ f² dp) (√(a / n) + 2 √(p {w > a}))`, where `w` is the importance weight `dp/dq`. -/
theorem integral_abs_isEstimator_sub_le_sqrt_mul [IsFiniteMeasure p] [IsProbabilityMeasure P]
    (hX : ∀ i, HasLaw (X i) q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hf : MemLp f 2 p) (hfq : p.withDensity (‖f ·‖ₑ) ≪ q) (a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, |isEstimator p q f X n ω - ∫ x, f x ∂p| ∂P ≤
      √(∫ x, f x ^ 2 ∂p) * (√(a / n) + 2 * √(p.real {x | a < isWeight p q x})) := by
  -- A negative level gives a weaker bound than the level `0`.
  wlog ha : 0 ≤ a generalizing a
  · refine (this 0 le_rfl).trans ?_
    have hs : p.real {x | 0 < isWeight p q x} ≤ p.real {x | a < isWeight p q x} :=
      measureReal_mono fun x (hx : 0 < isWeight p q x) ↦ (not_le.1 ha).trans hx
    rw [zero_div, Real.sqrt_zero,
      Real.sqrt_eq_zero'.2 (div_nonpos_of_nonpos_of_nonneg (not_le.1 ha).le n.cast_nonneg)]
    gcongr
  -- Split `f` into the part where the weight is at most `a` and the remainder on `s = {a < w}`.
  set s := {x | a < isWeight p q x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (measurable_isWeight p q)
  have hsc : {x | isWeight p q x ≤ a} = sᶜ := by
    ext x
    simp [s]
  -- The remainder: `∫ |f| over s ≤ √(∫ f² dp) √(p s)` by the Cauchy–Schwarz inequality.
  have h₂ : ∫ x, |s.indicator f x| ∂p ≤ √(∫ x, f x ^ 2 ∂p) * √(p.real s) := by
    have hcs := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := p) (fun x ↦ |f x|) s
      (measure_ne_top p s) (by simpa only [sq_abs] using hf.integrable_sq.integrableOn)
    have hsq : ∫ x in s, |f x| ^ 2 ∂p ≤ ∫ x, f x ^ 2 ∂p := by
      simpa only [sq_abs] using
        setIntegral_le_integral hf.integrable_sq (ae_of_all _ fun x ↦ sq_nonneg (f x))
    have heq : ∫ x, |s.indicator f x| ∂p = ∫ x in s, |f x| ∂p := by
      rw [← integral_indicator hs]
      congr 1 with x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq, mul_comm, ← Real.sqrt_mul measureReal_nonneg]
    exact Real.le_sqrt_of_sq_le (hcs.trans (by gcongr))
  have h₁ := integral_abs_isEstimator_indicator_le_sub_le hX hindep hf hfq ha hn
  have h := integral_abs_isEstimator_add_sub_le hX
    ((hf.indicator hs.compl.nullMeasurableSet).integrable one_le_two)
    ((hf.indicator hs.nullMeasurableSet).integrable one_le_two) n (P := P) (q := q)
  rw [s.indicator_compl_add_self f] at h
  rw [hsc] at h₁
  calc ∫ ω, |isEstimator p q f X n ω - ∫ x, f x ∂p| ∂P
      ≤ √(a / n) * √(∫ x, f x ^ 2 ∂p) + 2 * (√(∫ x, f x ^ 2 ∂p) * √(p.real s)) := by
        linarith
    _ = √(∫ x, f x ^ 2 ∂p) * (√(a / n) + 2 * √(p.real s)) := by ring

/-- **Enough samples (Chatterjee–Diaconis).** Let `L` be the Kullback–Leibler divergence of `p`
from `q`, read in `ℝ`. Under the support condition, for `f ∈ L²(p)` and `n ≥ exp (L + t)` pairwise
independent samples of law `q`, the importance sampling estimate of `∫ f dp` has mean absolute
error at most `√(∫ f² dp) (exp (-t / 4) + 2 √(p {log w > L + t / 2}))`, where `w` is the
importance weight `dp/dq`. -/
theorem integral_abs_isEstimator_sub_le [IsFiniteMeasure p] [IsProbabilityMeasure P]
    (hX : ∀ i, HasLaw (X i) q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hf : MemLp f 2 p) (hfq : p.withDensity (‖f ·‖ₑ) ≪ q) {t : ℝ} {n : ℕ}
    (hn : exp ((klDiv p q).toReal + t) ≤ n) :
    ∫ ω, |isEstimator p q f X n ω - ∫ x, f x ∂p| ∂P ≤ √(∫ x, f x ^ 2 ∂p) *
      (exp (-t / 4) + 2 * √(p.real {x | (klDiv p q).toReal + t / 2 < log (isWeight p q x)})) := by
  set L := (klDiv p q).toReal
  have hn0 : (0 : ℝ) < n := (exp_pos _).trans_le hn
  refine (integral_abs_isEstimator_sub_le_sqrt_mul hX hindep hf hfq (exp (L + t / 2))
    (by exact_mod_cast hn0.ne')).trans ?_
  have h₁ : √(exp (L + t / 2) / n) ≤ exp (-t / 4) := by
    rw [show -t / 4 = (L + t / 2 - (L + t)) / 2 by ring, exp_half, exp_sub]
    gcongr
  have h₂ : p.real {x | exp (L + t / 2) < isWeight p q x} ≤
      p.real {x | L + t / 2 < log (isWeight p q x)} :=
    measureReal_mono fun x (hx : exp (L + t / 2) < isWeight p q x) ↦
      (lt_log_iff_exp_lt ((exp_pos _).trans hx)).2 hx
  gcongr

/-! ### Too few samples: the estimate of the total mass -/

/-- Union bound: for a probability measure `p` and a level `a > 0`, the probability that one of the
first `n` sampled importance weights is at least `a` is at most `n / a`, by Markov's inequality
for each weight. -/
private theorem measureReal_biUnion_le_isWeight_le [IsProbabilityMeasure p]
    (hX : ∀ i, HasLaw (X i) q P) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    P.real (⋃ i ∈ range n, {ω | a ≤ isWeight p q (X i ω)}) ≤ n / a := by
  have hq : q.real {x | a ≤ isWeight p q x} ≤ 1 / a := by
    have hw : Integrable (isWeight p q) q := by
      simpa using integrable_mul_isWeight (q := q) (integrable_const (1 : ℝ) (μ := p))
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (isWeight_nonneg p q)) hw a
    have h1 : ∫ x, isWeight p q x ∂q ≤ 1 := by
      simpa [isWeight_def] using
        Measure.setIntegral_toReal_rnDeriv_le (μ := p) (ν := q) (measure_ne_top p Set.univ)
    rw [le_div_iff₀ ha]
    linarith
  calc P.real (⋃ i ∈ range n, {ω | a ≤ isWeight p q (X i ω)})
      ≤ ∑ i ∈ range n, P.real {ω | a ≤ isWeight p q (X i ω)} := measureReal_biUnion_finset_le _ _
    _ = ∑ _i ∈ range n, q.real {x | a ≤ isWeight p q x} := sum_congr rfl fun i _ ↦
        (hX i).measureReal_eq (measurableSet_le measurable_const (measurable_isWeight p q))
    _ ≤ ∑ _i ∈ range n, 1 / a := sum_le_sum fun _ _ ↦ hq
    _ = n / a := by simp [div_eq_mul_inv]

/-- Markov's inequality for the average of the importance weights truncated to a measurable set
`S`: for a finite measure `p` and `δ < 1`, the average of `n` samples is at least `1 - δ` with
probability at most `p S / (1 - δ)`. -/
private theorem measureReal_le_average_indicator_isWeight_le [IsFiniteMeasure p]
    (hX : ∀ i, HasLaw (X i) q P) {S : Set α} (hS : MeasurableSet S) {δ : ℝ} (hδ : δ < 1)
    (n : ℕ) :
    P.real {ω | 1 - δ ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, S.indicator (isWeight p q) (X i ω)} ≤
      p.real S / (1 - δ) := by
  have hwS : Integrable (S.indicator (isWeight p q)) q := by
    refine Integrable.indicator ?_ hS
    simpa using integrable_mul_isWeight (q := q) (integrable_const (1 : ℝ) (μ := p))
  have hT : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, S.indicator (isWeight p q) (X i ω)) P :=
    (integrable_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hwS).const_mul _
  have hT0 : 0 ≤ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, S.indicator (isWeight p q) (X i ω) :=
    ae_of_all _ fun ω ↦ mul_nonneg (inv_nonneg.2 n.cast_nonneg)
      (sum_nonneg fun i _ ↦ S.indicator_nonneg (fun x _ ↦ isWeight_nonneg p q x) _)
  have hS' : ∫ x, S.indicator (isWeight p q) x ∂q ≤ p.real S := by
    rw [integral_indicator hS]
    simp only [isWeight_def]
    exact Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top _ _)
  have hET : ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, S.indicator (isWeight p q) (X i ω) ∂P ≤
      p.real S := by
    have hi (i : ℕ) : ∫ ω, S.indicator (isWeight p q) (X i ω) ∂P =
        ∫ x, S.indicator (isWeight p q) x ∂q :=
      (hX i).integral_comp hwS.aestronglyMeasurable
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hwS]
    simp_rw [hi, sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rwa [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul]
  have h := mul_meas_ge_le_integral_of_nonneg hT0 hT (1 - δ)
  rw [le_div_iff₀ (sub_pos.2 hδ)]
  linarith

/-- **Too few samples at a truncation level.** For a probability measure `p`, `n` samples of law
`q` (not necessarily independent), a level `a > 0` and `δ < 1`, the importance sampling estimate
of `∫ 1 dp = 1` is at least `1 - δ` with probability at most
`n / a + p {0 < w < a} / (1 - δ)`, where `w` is the importance weight `dp/dq`. -/
theorem measureReal_isEstimator_one_ge_le_div_add [IsProbabilityMeasure p]
    [IsFiniteMeasure P] (hX : ∀ i, HasLaw (X i) q P) {a δ : ℝ} (ha : 0 < a) (hδ : δ < 1)
    (n : ℕ) :
    P.real {ω | 1 - δ ≤ isEstimator p q 1 X n ω} ≤
      n / a + p.real {x | 0 < isWeight p q x ∧ isWeight p q x < a} / (1 - δ) := by
  set w := isWeight p q
  set S := {x | 0 < w x ∧ w x < a}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const (measurable_isWeight p q)).inter
    (measurableSet_lt (measurable_isWeight p q) measurable_const)
  -- Unless some sampled weight is at least `a`, the estimate is the average of the weights
  -- truncated to `S`.
  have hsub : {ω | 1 - δ ≤ isEstimator p q 1 X n ω} ⊆ (⋃ i ∈ range n, {ω | a ≤ w (X i ω)}) ∪
      {ω | 1 - δ ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, S.indicator w (X i ω)} := by
    intro ω (hω : 1 - δ ≤ isEstimator p q 1 X n ω)
    by_cases h : ∃ i ∈ range n, a ≤ w (X i ω)
    · obtain ⟨i, hi, hai⟩ := h
      exact Or.inl (Set.mem_biUnion hi hai)
    · push Not at h
      refine Or.inr (le_of_le_of_eq hω ?_)
      rw [isEstimator_def]
      refine congrArg _ (sum_congr rfl fun i hi ↦ ?_)
      rw [Pi.one_apply, one_mul]
      rcases (isWeight_nonneg p q (X i ω)).eq_or_lt with h0 | h0
      · rw [Set.indicator_of_notMem fun (hx : 0 < w (X i ω) ∧ w (X i ω) < a) ↦ hx.1.ne h0, ← h0]
      · rw [Set.indicator_of_mem (show X i ω ∈ S from ⟨h0, h i hi⟩)]
  calc P.real {ω | 1 - δ ≤ isEstimator p q 1 X n ω}
      ≤ P.real (⋃ i ∈ range n, {ω | a ≤ w (X i ω)}) +
          P.real {ω | 1 - δ ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, S.indicator w (X i ω)} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ n / a + p.real S / (1 - δ) :=
        add_le_add (measureReal_biUnion_le_isWeight_le hX ha n)
          (measureReal_le_average_indicator_isWeight_le hX hS hδ n)

/-- **Too few samples (Chatterjee–Diaconis).** Let `L` be the Kullback–Leibler divergence of `p`
from `q`, read in `ℝ`. For a probability measure `p`, `n ≤ exp (L - t)` samples of law `q` (not
necessarily independent) and `δ < 1`, the importance sampling estimate of `∫ 1 dp = 1` is at
least `1 - δ` with probability at most `exp (-t / 2) + p {log w ≤ L - t / 2} / (1 - δ)`, where
`w` is the importance weight `dp/dq`. -/
theorem measureReal_isEstimator_one_ge_le [IsProbabilityMeasure p] [IsFiniteMeasure P]
    (hX : ∀ i, HasLaw (X i) q P) {t δ : ℝ} (hδ : δ < 1) {n : ℕ}
    (hn : n ≤ exp ((klDiv p q).toReal - t)) :
    P.real {ω | 1 - δ ≤ isEstimator p q 1 X n ω} ≤
      exp (-t / 2) + p.real {x | log (isWeight p q x) ≤ (klDiv p q).toReal - t / 2} / (1 - δ) := by
  set L := (klDiv p q).toReal
  refine (measureReal_isEstimator_one_ge_le_div_add hX (exp_pos (L - t / 2)) hδ n).trans ?_
  have h₁ : (n : ℝ) / exp (L - t / 2) ≤ exp (-t / 2) := by
    rw [div_le_iff₀ (exp_pos _), ← exp_add]
    exact hn.trans_eq (by ring_nf)
  have h₂ : p.real {x | 0 < isWeight p q x ∧ isWeight p q x < exp (L - t / 2)} ≤
      p.real {x | log (isWeight p q x) ≤ L - t / 2} :=
    measureReal_mono fun x (hx : 0 < isWeight p q x ∧ isWeight p q x < exp (L - t / 2)) ↦
      ((log_lt_iff_lt_exp hx.1).2 hx.2).le
  exact add_le_add h₁ (div_le_div_of_nonneg_right h₂ (sub_pos.2 hδ).le)

end TauCeti
