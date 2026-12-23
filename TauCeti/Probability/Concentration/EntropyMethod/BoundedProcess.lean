/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.MinCoord
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.MinCoord
import TauCeti.Probability.Concentration.EntropyMethod.ExponentialEfronStein
import TauCeti.Probability.Concentration.EntropyMethod.SelfBounding
import TauCeti.Probability.Moments.Basic
import TauCeti.Topology.Order.MinCoord

/-!
# A Bernstein-type inequality for the supremum of a bounded process

Let `x 0, …, x (n - 1)` be independent random vectors indexed by a nonempty finite set `T`, with
centred components bounded by one in absolute value, and let `Z = maxₛ ∑ᵢ xᵢ(s)` be the largest
coordinate of their sum. With the expected largest coordinate `Σ² = E maxₛ ∑ᵢ xᵢ(s)²` of the
sum of the squares and the largest variance `σ² = maxₛ ∑ᵢ E xᵢ(s)²` of a coordinate of the sum,
`Z - E Z` is sub-gamma on the right with variance factor `2 (Σ² + σ²)` and scale parameter `2`.
Compared with Bernstein's inequality for one coordinate, the supremum costs the extra term `Σ²`
in the variance factor.

* `TauCeti.sum_lintegral_maxCoord_sum_sub_update_sq_le`: resampling one vector at a time, the
  sum of the mean squared decreases of `Z` is at most `maxₛ ∑ᵢ xᵢ(s)² + σ²`, for centred
  square-integrable vectors.
* `TauCeti.hasSubgammaMGF_maxCoord_sum`: the sub-gamma bound.

The proof applies the exponential Efron–Stein inequality
(`TauCeti.log_mgf_le_of_efronStein_of_le`) to `Z`, with the majorant `maxₛ ∑ᵢ xᵢ(s)² + σ²` of the
resampling proxy. That majorant is self-bounding (`TauCeti.isSelfBounding_maxCoord_sum`), so its
exponential moments are those of a Poisson variable with mean `Σ²`
(`TauCeti.IsSelfBounding.cgf_le`).

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), Theorem 12.2, pp. 342–343.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal ENNReal

namespace TauCeti

variable {ι T : Type*} [Fintype ι] [Fintype T] [Nonempty T] {Q : ι → Measure (T → ℝ)}

/-- **The resampling proxy of a supremum of sums.** Let the vectors `y ∼ Q i` have centred,
square-integrable components. For every `x`, resampling `x i` from `Q i` decreases the largest
coordinate of `∑ j, x j` by an amount whose squared positive part has mean, summed over `i`, at
most `maxₛ ∑ᵢ xᵢ(s)² + maxₛ ∑ᵢ E yᵢ(s)²`. -/
theorem sum_lintegral_maxCoord_sum_sub_update_sq_le [DecidableEq ι]
    [∀ i, IsProbabilityMeasure (Q i)] (hmean : ∀ i s, ∫ y, y s ∂(Q i) = 0)
    (hL : ∀ i s, MemLp (fun y ↦ y s) 2 (Q i)) (x : ι → T → ℝ) :
    ∑ i, ∫⁻ y, ENNReal.ofReal
        (max (maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j)) 0 ^ 2) ∂(Q i) ≤
      ENNReal.ofReal (maxCoord (fun s ↦ ∑ i, x i s ^ 2) +
        maxCoord (fun s ↦ ∑ i, ∫ y, y s ^ 2 ∂(Q i))) := by
  -- Fix a coordinate `s` at which the sum is largest; resampling `x i` lowers `Z` by at most
  -- `x i s - y s`.
  obtain ⟨s, hs⟩ := exists_eq_maxCoord (∑ j, x j)
  have hstep (i : ι) : ∫⁻ y, ENNReal.ofReal
      (max (maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j)) 0 ^ 2) ∂(Q i) ≤
      ENNReal.ofReal (x i s ^ 2 + ∫ y, y s ^ 2 ∂(Q i)) := by
    have hI := (hL i s).integrable one_le_two
    have hsq := (hL i s).integrable_sq
    have hexp : (fun y : T → ℝ ↦ (x i s - y s) ^ 2) =
        fun y ↦ x i s ^ 2 + y s ^ 2 - 2 * x i s * y s := by
      ext y
      ring
    have h₁ : Integrable (fun y : T → ℝ ↦ x i s ^ 2 + y s ^ 2) (Q i) :=
      (integrable_const _).fun_add hsq
    have h₂ : Integrable (fun y : T → ℝ ↦ 2 * x i s * y s) (Q i) := hI.const_mul _
    have hint : Integrable (fun y : T → ℝ ↦ (x i s - y s) ^ 2) (Q i) := by
      rw [hexp]
      exact h₁.sub h₂
    have hval : ∫ y, (x i s - y s) ^ 2 ∂(Q i) = x i s ^ 2 + ∫ y, y s ^ 2 ∂(Q i) := by
      rw [hexp, integral_sub h₁ h₂, integral_add (integrable_const _) hsq, integral_const_mul,
        hmean, integral_const, probReal_univ, one_smul, mul_zero, sub_zero]
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    have hle : maxCoord (∑ j, x j) - maxCoord (∑ j, Function.update x i y j) ≤ x i s - y s := by
      have h := le_maxCoord (∑ j, Function.update x i y j) s
      rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self,
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]] at h
      rw [← hs, Finset.sum_apply, ← Finset.add_sum_erase _ _ (mem_univ i)]
      linarith
    rw [sq_le_sq, abs_of_nonneg (le_max_right _ _)]
    exact max_le (hle.trans (le_abs_self _)) (abs_nonneg _)
  refine (Finset.sum_le_sum fun i _ ↦ hstep i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _), Finset.sum_add_distrib]
  exact ENNReal.ofReal_le_ofReal (add_le_add (le_maxCoord (fun s ↦ ∑ i, x i s ^ 2) s)
    (le_maxCoord (fun s ↦ ∑ i, ∫ y, y s ^ 2 ∂(Q i)) s))

-- The scalar step: `t / (1 - t) ((exp t - 1) m + t σ) ≤ (m + σ) t² / (1 - 2 t)` on `(0, 1 / 2)`.
private theorem efronStein_bound_le {t m σ L : ℝ} (ht : 0 < t) (ht2 : 2 * t < 1) (hm : 0 ≤ m)
    (hσ : 0 ≤ σ) (hL : L ≤ m * (exp t - 1)) :
    t ^ 2 / (t - t ^ 2) * (L + t * σ) ≤ 2 * (m + σ) * t ^ 2 / (2 * (1 - 2 * t)) := by
  have h1t : 0 < 1 - t := by linarith
  have h12t : 0 < 1 - 2 * t := by linarith
  have hu : exp t * (1 - t) ≤ 1 :=
    (le_div_iff₀ h1t).1 (exp_bound_div_one_sub_of_interval ht.le (by linarith))
  have hcoef : t ^ 2 / (t - t ^ 2) = t / (1 - t) := by
    rw [div_eq_div_iff (by nlinarith) h1t.ne']
    ring
  rw [hcoef, div_mul_eq_mul_div, div_le_div_iff₀ h1t (by positivity)]
  have hLm : t * L ≤ t * (m * (exp t - 1)) := mul_le_mul_of_nonneg_left hL ht.le
  -- Cleared of denominators: `t (1 - 2t) (L + t σ) ≤ (m + σ) t² (1 - t)`, both sides doubled.
  have key : t * (1 - 2 * t) * (m * (exp t - 1)) ≤ m * t ^ 2 * (1 - t) := by
    have h : (1 - 2 * t) * (exp t - 1) ≤ t * (1 - t) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hm ht.le)]
  nlinarith [mul_le_mul_of_nonneg_left hLm h12t.le, mul_nonneg (mul_nonneg hσ ht.le) ht.le]

-- Almost surely `maxₛ ∑ᵢ xᵢ(s)²` is the self-bounding function `maxₛ ∑ᵢ min (xᵢ(s)², 1)`, so its
-- cumulant generating function is at most that of a Poisson variable with the same mean.
private theorem log_mgf_maxCoord_sum_sq_le [∀ i, IsProbabilityMeasure (Q i)]
    (hbdd : ∀ i, ∀ᵐ y ∂(Q i), ∀ s, |y s| ≤ 1) (t : ℝ) :
    log (mgf (fun x ↦ maxCoord (fun s ↦ ∑ i, x i s ^ 2)) (Measure.pi Q) t) ≤
      (∫ x, maxCoord (fun s ↦ ∑ i, x i s ^ 2) ∂(Measure.pi Q)) * (exp t - 1) := by
  classical
  have hsb := isSelfBounding_maxCoord_sum (α := fun _ : ι ↦ T → ℝ)
    (a := fun _ y s ↦ min (y s ^ 2) 1) (fun _ _ _ ↦ le_min (sq_nonneg _) zero_le_one)
    (fun _ _ _ ↦ min_le_right _ _)
  have hW : (fun x : ι → T → ℝ ↦ maxCoord (∑ i, fun s ↦ min (x i s ^ 2) 1)) =ᵐ[Measure.pi Q]
      fun x ↦ maxCoord (fun s ↦ ∑ i, x i s ^ 2) := by
    filter_upwards [Measure.ae_pi_of_ae hbdd] with x hx
    refine congrArg maxCoord (funext fun s ↦ ?_)
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ min_eq_left (sq_le_one_iff_abs_le_one _ |>.2 (hx i s))
  have hmin (u : Finset ι) : Measurable fun x : ι → T → ℝ ↦
      maxCoord (∑ j ∈ u, fun s ↦ min (x j s ^ 2) 1) :=
    continuous_maxCoord.measurable.comp (Finset.measurable_sum u fun j _ ↦
      Measurable.of_eval fun s ↦ by fun_prop)
  have h := hsb.cgf_le (P := Q) (hmin univ).aemeasurable (fun i ↦ hmin _) t
  beta_reduce at h
  rwa [cgf, mgf_congr hW, integral_congr_ae hW] at h

/-- **A Bernstein-type inequality for the supremum of a bounded process.** Let `x i ∼ Q i` be
independent random vectors indexed by a nonempty finite set `T`, with centred components bounded
by one in absolute value, and let `Z = maxₛ ∑ᵢ xᵢ(s)`. With `Σ² = E maxₛ ∑ᵢ xᵢ(s)²` and
`σ² = maxₛ ∑ᵢ E xᵢ(s)²`, the centred variable `Z - E Z` is sub-gamma on the right with variance
factor `2 (Σ² + σ²)` and scale parameter `2`. -/
theorem hasSubgammaMGF_maxCoord_sum [∀ i, IsProbabilityMeasure (Q i)]
    (hmean : ∀ i s, ∫ y, y s ∂(Q i) = 0) (hbdd : ∀ i, ∀ᵐ y ∂(Q i), ∀ s, |y s| ≤ 1) :
    HasSubgammaMGF (fun x ↦ maxCoord (∑ i, x i) - ∫ x', maxCoord (∑ i, x' i) ∂(Measure.pi Q))
      (2 * ((∫ x, maxCoord (fun s ↦ ∑ i, x i s ^ 2) ∂(Measure.pi Q)) +
        maxCoord (fun s ↦ ∑ i, ∫ y, y s ^ 2 ∂(Q i)))).toNNReal 2 (Measure.pi Q) := by
  classical
  set μ := Measure.pi Q
  set W : (ι → T → ℝ) → ℝ := fun x ↦ maxCoord (fun s ↦ ∑ i, x i s ^ 2)
  set σ := maxCoord (fun s ↦ ∑ i, ∫ y, y s ^ 2 ∂(Q i))
  set m := ∫ x, W x ∂μ
  have hae : ∀ᵐ x ∂μ, ∀ i s, |x i s| ≤ 1 := Measure.ae_pi_of_ae hbdd
  have hL (i : ι) (s : T) : MemLp (fun y ↦ y s) 2 (Q i) :=
    .of_bound (measurable_pi_apply s).aestronglyMeasurable 1
      ((hbdd i).mono fun y hy ↦ by simpa using hy s)
  have hZm : Measurable fun x : ι → T → ℝ ↦ maxCoord (∑ i, x i) := by fun_prop
  have hWm : Measurable W := by fun_prop
  have hZ : Integrable (fun x : ι → T → ℝ ↦ maxCoord (∑ i, x i)) μ :=
    univ.integrable_maxCoord_sum fun i _ s ↦ (hL i s).integrable one_le_two
  have hW0 (x : ι → T → ℝ) : 0 ≤ W x :=
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i (Classical.arbitrary T))).trans
      (le_maxCoord (fun s ↦ ∑ i, x i s ^ 2) _)
  have hσ0 : 0 ≤ σ := (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
    (le_maxCoord (fun s ↦ ∑ i, ∫ y, y s ^ 2 ∂(Q i)) (Classical.arbitrary T))
  have hm0 : 0 ≤ m := integral_nonneg hW0
  have hWb : ∀ᵐ x ∂μ, W x ≤ Fintype.card ι := by
    filter_upwards [hae] with x hx
    refine maxCoord_le_iff.2 fun s ↦ ?_
    calc ∑ i, x i s ^ 2 ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (sq_le_one_iff_abs_le_one _).2 (hx i s)
      _ = Fintype.card ι := by simp
  have hZb : ∀ᵐ x ∂μ, maxCoord (∑ i, x i) ≤ (Fintype.card ι : ℝ) := by
    refine (Finset.univ.ae_maxCoord_sum_le_sum (Q := Q) (b := fun _ ↦ (1 : ℝ))
      fun i _ ↦ (hbdd i).mono fun y hy s ↦ (le_abs_self _).trans (hy s)).mono fun x hx ↦ ?_
    simpa using hx
  have hexpZ (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x ↦ exp (t * (maxCoord (∑ i, x i) -
      ∫ x', maxCoord (∑ i, x' i) ∂μ))) μ :=
    integrable_exp_mul_sub_const_iff.2 (integrable_exp_mul_of_le t _ ht hZm.aemeasurable hZb)
  refine ⟨fun t ht _ ↦ hexpZ t ht, fun t ht hct ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h2t : 2 * t < 1 := by simpa using hct
  -- The exponential Efron–Stein inequality with the majorant `W + σ` at the rate `a = t`.
  obtain ⟨-, hlog⟩ := log_mgf_le_of_efronStein_of_le (P := Q) (V := fun x ↦ W x + σ) hZm hZ ht
    (a := t) (by nlinarith) (.of_forall fun x ↦ add_nonneg (hW0 x) hσ0)
    (.of_forall fun x ↦ sum_lintegral_maxCoord_sum_sub_update_sq_le hmean hL x)
    (integrable_exp_mul_of_le t _ ht.le (hWm.add_const σ).aemeasurable
      (hWb.mono fun x hx ↦ add_le_add_left hx σ))
  have hWpos := mgf_pos (integrable_exp_mul_of_le (X := W) t _ ht.le hWm.aemeasurable hWb)
  rw [mgf_add_const, log_mul hWpos.ne' (exp_pos _).ne', log_exp] at hlog
  rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_ofNat,
    ← exp_log (mgf_pos (hexpZ t ht.le)), exp_le_exp]
  exact hlog.trans (efronStein_bound_le ht h2t hm0 hσ0 (log_mgf_maxCoord_sum_sq_le hbdd t))

end TauCeti
