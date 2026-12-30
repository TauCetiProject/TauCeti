/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Probability.InfinitelyDivisible.Exponent
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.MeasureTheory.Group.Convolution.Submultiplicative
import TauCeti.MeasureTheory.Group.SubmultiplicativeGrowth
import TauCeti.Probability.Distributions.CompoundPoisson.Submultiplicative
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
import TauCeti.Probability.InfinitelyDivisible.Poisson

/-!
# Submultiplicative moments of infinitely divisible laws

Let `μ` be a law on `ℝ` with Lévy–Khintchine triplet `T = (b, σ², ν)`, and let `f ≥ 0` be a
measurable real function that is submultiplicative up to a constant, `f (x + y) ≤ K * f x * f y`.
Then `μ` integrates `f` if and only if `∫_{|x| > 1} f dν < ∞`. So the moments of `μ` are decided by
the large jumps alone. The functions `x ↦ exp (θ * x)` and `x ↦ max 1 |x| ^ p` give the criteria for
exponential moments and for moments of every finite order `p`.

The law `μ` is the convolution of the law with triplet `(b, σ², ν|_{|x| ≤ 1})` and of the compound
Poisson law with jump measure `ν|_{|x| > 1}`. A convolution integrates `f` if and only if both
factors do. The first factor has every exponential moment, and `f` grows at most exponentially. The
second integrates `f` if and only if its jump measure does.

Local boundedness of `f`, which the references assume, follows from measurability
(`TauCeti.exists_eventually_le_of_add_le_mul`).

## Main results

* `TauCeti.HasLevyTriplet.integrable_iff_of_le_mul`: the criterion for submultiplicative functions.
* `TauCeti.HasLevyTriplet.integrable_exp_mul_iff`: `exp (θ * x)` is `μ`-integrable if and only if
  `∫_{|x| > 1} exp (θ * x) dν < ∞`.
* `TauCeti.HasLevyTriplet.memLp_id_iff`: for `p < ∞`, `μ` has a finite `p`-th moment if and only if
  `ν` restricted to `|x| > 1` does.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 25.3.
* D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed., Cambridge University Press,
  2009, Theorem 2.5.2, p. 132, and the note after it, pp. 132–133.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

variable {μ : Measure ℝ} {T : LevyTriplet}

/-- The jumps larger than `1` have a finite Lévy measure. -/
private theorem isFiniteMeasure_restrict_compl_Icc (T : LevyTriplet) :
    IsFiniteMeasure (T.levyMeasure.restrict (Icc (-1) 1)ᶜ) := by
  rw [show (Icc (-1 : ℝ) 1)ᶜ = {x | 1 < |x|} from ext fun _ ↦ mem_compl_Icc_neg_self_iff]
  exact isFiniteMeasure_restrict.2 (T.measure_abs_gt_lt_top one_pos).ne

/-- A triplet is the sum of its restriction to the jumps of size at most `1` and of the compound
Poisson triplet of the larger jumps, which needs no drift. -/
private theorem restrict_Icc_add_compoundPoisson (T : LevyTriplet)
    [IsFiniteMeasure (T.levyMeasure.restrict (Icc (-1) 1)ᶜ)] :
    T.restrict (Icc (-1) 1) + .compoundPoisson (T.levyMeasure.restrict (Icc (-1) 1)ᶜ) = T := by
  ext1
  · have h0 : ∫ x in (Icc (-1 : ℝ) 1)ᶜ, Real.truncate 1 x ∂T.levyMeasure = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [Real.truncate_def, indicator_of_notMem]
        simpa using hx
    simp [h0]
  · simp
  · have h0 : (T.levyMeasure.restrict (Icc (-1) 1)ᶜ).restrict {0}ᶜ =
        T.levyMeasure.restrict (Icc (-1) 1)ᶜ :=
      Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1
        (Measure.restrict_apply_le _ _ |>.trans_eq T.measure_zero |>.antisymm zero_le))
    simp [h0, Measure.restrict_add_restrict_compl measurableSet_Icc]

/-- A law whose Lévy measure is carried by `[-1, 1]` integrates every measurable submultiplicative
function. -/
private theorem integrable_of_restrict_Icc (h : HasLevyTriplet μ (T.restrict (Icc (-1) 1)))
    {f : ℝ → ℝ} {K : ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x y, f (x + y) ≤ K * f x * f y) : Integrable f μ := by
  have hexp (s : ℝ) : Integrable (fun x ↦ Real.exp (-s * x)) μ :=
    h.integrable_exp_neg_mul_of_integrable <| by
      rw [LevyTriplet.restrict_levyMeasure]
      exact T.integrableOn_levyLaplaceIntegrand_Icc s
  obtain ⟨C, c, -, hC⟩ := exists_forall_le_mul_exp_of_add_le_mul hfm hf0 hf
  have hC0 : 0 ≤ C := by simpa using (hf0 0).trans (hC 0)
  -- `f x ≤ C e^{c |x|} ≤ C (e^{c x} + e^{-c x})`.
  refine (((hexp (-c)).add (hexp c)).const_mul C).mono' hfm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (hf0 x)]
  refine (hC x).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [Real.norm_eq_abs, neg_neg]
  rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- **Submultiplicative moments of an infinitely divisible law.** Let `f ≥ 0` be measurable with
`f (x + y) ≤ K * f x * f y`. A law with Lévy–Khintchine triplet `(b, σ², ν)` integrates `f` if and
only if `∫_{|x| > 1} f dν < ∞`. -/
theorem HasLevyTriplet.integrable_iff_of_le_mul (h : HasLevyTriplet μ T) {f : ℝ → ℝ} {K : ℝ}
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y, f (x + y) ≤ K * f x * f y) :
    Integrable f μ ↔ IntegrableOn f (Icc (-1) 1)ᶜ T.levyMeasure := by
  have := isFiniteMeasure_restrict_compl_Icc T
  set ν := T.levyMeasure.restrict (Icc (-1) 1)ᶜ with hν
  obtain ⟨μ₁, -, h₁⟩ := (T.restrict (Icc (-1) 1)).exists_hasLevyTriplet
  have := h₁.isProbabilityMeasure
  have hconv := restrict_Icc_add_compoundPoisson T ▸
    h₁.conv (hasLevyTriplet_compoundPoissonMeasure ν)
  rw [h.measure_eq hconv, IntegrableOn, ← hν]
  rcases eq_or_ne ν 0 with h0 | h0
  · -- Without large jumps, both sides hold.
    simp only [h0, FunLike.coe_zero, Pi.zero_apply, ENNReal.toNNReal_zero,
      compoundPoissonMeasure_zero, Measure.conv_dirac_zero, integrable_zero_measure, iff_true]
    exact integrable_of_restrict_Icc h₁ hfm hf0 hf
  · have hν0 : ν univ ≠ 0 := by simpa using h0
    have := cond_isProbabilityMeasure (μ := ν) hν0
    rw [Measure.integrable_conv_iff_of_le_mul hfm hf0 hf,
      and_iff_right (integrable_of_restrict_Icc h₁ hfm hf0 hf),
      integrable_compoundPoissonMeasure_iff_of_le_mul
        (ENNReal.toNNReal_ne_zero.2 ⟨hν0, measure_ne_top ν _⟩) hfm hf0 hf,
      ProbabilityTheory.cond, Measure.restrict_univ]
    exact integrable_smul_measure (ENNReal.inv_ne_zero.2 (measure_ne_top ν _))
      (ENNReal.inv_ne_top.2 hν0)

/-- **Exponential moments of an infinitely divisible law.** A law with Lévy–Khintchine triplet
`(b, σ², ν)` integrates `e^{θ x}` if and only if `∫_{|x| > 1} e^{θ x} dν < ∞`, for every real
`θ`. -/
theorem HasLevyTriplet.integrable_exp_mul_iff (h : HasLevyTriplet μ T) (θ : ℝ) :
    Integrable (fun x ↦ Real.exp (θ * x)) μ ↔
      IntegrableOn (fun x ↦ Real.exp (θ * x)) (Icc (-1) 1)ᶜ T.levyMeasure :=
  h.integrable_iff_of_le_mul (K := 1) (by fun_prop) (fun _ ↦ (Real.exp_pos _).le) fun x y ↦ by
    rw [one_mul, mul_add, Real.exp_add]

/-- **Moments of an infinitely divisible law.** For `p < ∞`, a law with Lévy–Khintchine triplet
`(b, σ², ν)` has a finite `p`-th moment if and only if `∫_{|x| > 1} |x| ^ p dν < ∞`. This fails for
`p = ∞`: a nondegenerate Gaussian law has no jumps and is not bounded. -/
theorem HasLevyTriplet.memLp_id_iff (h : HasLevyTriplet μ T) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p μ ↔ MemLp id p (T.levyMeasure.restrict (Icc (-1) 1)ᶜ) := by
  have := h.isProbabilityMeasure
  rcases eq_or_ne p 0 with rfl | hp0
  · have := isFiniteMeasure_restrict_compl_Icc T
    exact iff_of_true (memLp_zero_iff.2 ⟨aestronglyMeasurable_id, measure_lt_top _ _⟩)
      (memLp_zero_iff.2 ⟨aestronglyMeasurable_id, measure_lt_top _ _⟩)
  set q := p.toReal with hqp
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  -- `x ↦ max 1 |x| ^ q` is submultiplicative with constant `2 ^ q`.
  have hm (x : ℝ) : 0 ≤ max 1 |x| := zero_le_one.trans (le_max_left _ _)
  have hf (x y : ℝ) : max 1 |x + y| ^ q ≤ 2 ^ q * max 1 |x| ^ q * max 1 |y| ^ q := by
    rw [← Real.mul_rpow zero_le_two (hm x), ← Real.mul_rpow (by positivity) (hm y)]
    refine Real.rpow_le_rpow (hm _) ?_ hq
    have hx1 := le_max_left 1 |x|
    have hy1 := le_max_left 1 |y|
    have hx := le_max_right 1 |x|
    have hy := le_max_right 1 |y|
    refine max_le (by nlinarith) ((abs_add_le x y).trans ?_)
    nlinarith
  have key := h.integrable_iff_of_le_mul (by fun_prop) (fun x ↦ Real.rpow_nonneg (hm x) q) hf
  rw [← integrable_norm_rpow_iff aestronglyMeasurable_id hp0 hp,
    ← integrable_norm_rpow_iff aestronglyMeasurable_id hp0 hp]
  simp only [id, Real.norm_eq_abs, ← hqp]
  -- The two functions agree for `|x| > 1`, and on a finite measure they differ by at most `1`.
  refine Iff.trans ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ (key.trans (integrableOn_congr_fun (fun x hx ↦ ?_)
    measurableSet_Icc.compl))
  · refine (hx.add (integrable_const 1)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hm x) q)]
    rcases max_cases 1 |x| with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp only [h1, Pi.add_apply]
    · simpa using Real.rpow_nonneg (abs_nonneg x) q
    · simp
  · refine hx.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
    exact Real.rpow_le_rpow (abs_nonneg x) (le_max_right _ _) hq
  · simp only [max_eq_right (mem_compl_Icc_neg_self_iff.1 hx).le]

end TauCeti
