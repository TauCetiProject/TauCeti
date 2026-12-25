/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Convergence
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Convergence of infinitely divisible laws through the tails of their Lévy measures

When the limiting Lévy measure does not charge `{|x| = 1}`, weak convergence of infinitely divisible
laws `μ n` with triplets `(b n, σ² n, ν n)` is characterized in `TauCeti.tendsto_iff_levyTriplet` by
convergence of the drifts, of the truncated second moments `σ² + ∫_{|x| ≤ 1} x² dν`, and of the Lévy
measures against test functions that vanish near the origin. For limit theorems one usually knows
the tails `ν n (x, ∞)` and `ν n (-∞, -x)` instead. This file gives a sufficient condition in terms
of the tails:

* the tails converge, for every `x > 0`, to those of the limit;
* they are at most `C x ^ (-α)` on `(0, 1)`, uniformly in large `n`, for some `α < 2`;
* the Gaussian variances and the drifts converge.

This criterion does not need the hypothesis on `{|x| = 1}`, where the drift is truncated: the
limiting Lévy measure may charge this set, since the tails are assumed to converge at every `x > 0`
(`TauCeti.tendsto_of_tendsto_levyTriplet`).

The uniform bound rules out an accumulation of small jumps, which would add to the Gaussian
variance of the limit. The exponent `2` is critical: if `ν n` has density
`(2 - α n) |x| ^ (-1 - α n)` on `[-1, 1]` with `α n → 2`, its tails tend to `0` for every `x > 0`,
but its truncated second moment is `2`.

Convergence of the tails gives convergence away from the origin, since the half-lines `(x, ∞)`
determine weak convergence on `(r, ∞)`. The truncated second moment is the integral over
`t ∈ (0, 1)` of the absolute tail at `√t`, up to the mass of `{|x| > 1}`, and the uniform bound
makes `t ^ (-α / 2)` a dominating function.

## Main results

* `TauCeti.tendstoAwayFromZero_of_tendsto_tails`: convergence of the tails
  gives convergence away from the origin.
* `TauCeti.LevyTriplet.tendsto_truncVar_of_tendsto_measureReal_abs_gt`: convergence and domination
  of the tails give convergence of the truncated second moments.
* `TauCeti.tendsto_of_tendsto_levyMeasure_tails`: the criterion for weak convergence.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 7.7.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, Addison-Wesley, 1954, §19.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

/-- Let measures `ν n` and `ν₀` on `ℝ` give finite mass to `{x | r < |x|}` for every `r > 0`. If the
masses of the half-lines `(x, ∞)` and `(-∞, -x)` converge for every `x > 0`, then the measures
converge away from the origin. -/
theorem tendstoAwayFromZero_of_tendsto_tails {ν : ℕ → Measure ℝ} {ν₀ : Measure ℝ}
    (hν : ∀ n, ∀ r > 0, ν n {x | r < |x|} ≠ ∞) (hν₀ : ∀ r > 0, ν₀ {x | r < |x|} ≠ ∞)
    (hright : ∀ x > 0, Tendsto (fun n ↦ (ν n).real (Ioi x)) atTop (𝓝 (ν₀.real (Ioi x))))
    (hleft : ∀ x > 0, Tendsto (fun n ↦ (ν n).real (Iio (-x))) atTop (𝓝 (ν₀.real (Iio (-x))))) :
    TendstoAwayFromZero ν ν₀ := by
  refine tendstoAwayFromZero_iff.2 ?_
  rintro f ⟨ε, hε, hf0⟩
  have hr := half_pos hε
  set r := ε / 2
  have hneg : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hmap (m : Measure ℝ) (x : ℝ) : m.map Neg.neg (Ioi x) = m (Iio (-x)) := by
    rw [hneg.map_apply]
    simp
  have hIoi {m : Measure ℝ} (hm : m {x | r < |x|} ≠ ∞) : m (Ioi r) ≠ ∞ :=
    measure_ne_top_of_subset (fun _ hx ↦ lt_abs.2 (.inl hx)) hm
  have hIio {m : Measure ℝ} (hm : m {x | r < |x|} ≠ ∞) : m.map Neg.neg (Ioi r) ≠ ∞ := by
    rw [hmap]
    exact measure_ne_top_of_subset (fun _ hx ↦ lt_abs.2 (.inr (lt_neg_of_lt_neg hx))) hm
  have hsplit {m : Measure ℝ} (hm : m {x | r < |x|} ≠ ∞) : ∫ x, f x ∂m =
      ∫ x in Ioi r, f x ∂m + ∫ x in Ioi r, f (-x) ∂m.map Neg.neg := by
    have hfin : IntegrableOn f {x | r < |x|} m :=
      .of_bound hm.lt_top f.continuous.aestronglyMeasurable.restrict ‖f‖
        (.of_forall f.norm_coe_le_norm)
    rw [Set.setOf_lt_abs] at hfin
    rw [hneg.setIntegral_map, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | r < |x|})
      fun x hx ↦ hf0 x ((not_lt.1 hx).trans_lt (half_lt_self hε)), Set.setOf_lt_abs,
      setIntegral_union (Iio_disjoint_Ioi_of_le (neg_le_self hr.le)) measurableSet_Ioi
        (hfin.mono_set subset_union_left) (hfin.mono_set subset_union_right), add_comm]
    simp
  simp only [hsplit (hν _ r hr), hsplit (hν₀ r hr)]
  refine (tendsto_setIntegral_Ioi_of_tendsto_measureReal_Ioi (fun n ↦ hIoi (hν n r hr))
    (hIoi (hν₀ r hr)) (fun x hx ↦ hright x (hr.trans_le hx)) f).add
    (tendsto_setIntegral_Ioi_of_tendsto_measureReal_Ioi (fun n ↦ hIio (hν n r hr))
      (hIio (hν₀ r hr)) (fun x hx ↦ ?_) (f.compContinuous ⟨Neg.neg, continuous_neg⟩))
  simpa only [measureReal_def, hmap] using hleft x (hr.trans_le hx)

namespace LevyTriplet

variable {T : ℕ → LevyTriplet} {T₀ : LevyTriplet}

/-- The integral of `min 1 x²` against a Lévy measure `ν` is `∫₀¹ ν {x | √t < |x|} dt`. -/
theorem integral_min_one_sq_eq_integral_measureReal (T : LevyTriplet) :
    ∫ x, min 1 (x ^ 2) ∂T.levyMeasure =
      ∫ t in Ioo (0 : ℝ) 1, T.levyMeasure.real {x | √t < |x|} := by
  rw [Integrable.integral_eq_integral_meas_lt T.integrable_min_one_sq
      (.of_forall fun x ↦ by positivity),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self]
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have (x : ℝ) : t < min 1 (x ^ 2) ↔ √t < |x| := by
      rw [lt_min_iff, and_iff_right ht.2, Real.sqrt_lt ht.1.le (abs_nonneg x), sq_abs]
    simp only [this]
  · rintro t ⟨ht0, ht⟩
    have ht1 : 1 ≤ t := not_lt.1 fun h ↦ ht ⟨ht0, h⟩
    have : {x : ℝ | t < min 1 (x ^ 2)} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ (hx.trans_le (min_le_left _ _)).not_ge ht1
    rw [this, measureReal_empty]

/-- If the Gaussian variances converge, the absolute tails `ν n {y | x < |y|}` converge for every
`x > 0`, and they are at most `C x ^ (-α)` on `(0, 1)` for some `α < 2` and all large `n`, then the
truncated second moments converge. -/
theorem tendsto_truncVar_of_tendsto_measureReal_abs_gt
    (hg : Tendsto (fun n ↦ ((T n).gaussVar : ℝ)) atTop (𝓝 T₀.gaussVar))
    (h : ∀ x > 0, Tendsto (fun n ↦ (T n).levyMeasure.real {y | x < |y|}) atTop
      (𝓝 (T₀.levyMeasure.real {y | x < |y|})))
    {α C : ℝ} (hα : α < 2) (hC : ∀ᶠ n in atTop, ∀ x ∈ Ioo (0 : ℝ) 1,
      (T n).levyMeasure.real {y | x < |y|} ≤ C * x ^ (-α)) :
    Tendsto (fun n ↦ (T n).truncVar) atTop (𝓝 T₀.truncVar) := by
  simp only [truncVar_eq_integral_min_one_sq, integral_min_one_sq_eq_integral_measureReal]
  refine (hg.add ?_).sub (h 1 one_pos)
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ C * t ^ (-α / 2))
    (.of_forall fun n ↦ ?_) ?_ ?_ ?_
  · have : Antitone fun t : ℝ ↦ (T n).levyMeasure {x | √t < |x|} := fun s t hst ↦
      measure_mono fun x hx ↦ (Real.sqrt_le_sqrt hst).trans_lt hx
    exact this.measurable.ennreal_toReal.aestronglyMeasurable
  · filter_upwards [hC] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine (Real.norm_of_nonneg measureReal_nonneg).trans_le
      ((hn (√t) ⟨Real.sqrt_pos.2 ht.1, by simpa using Real.sqrt_lt_sqrt ht.1.le ht.2⟩).trans_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.1.le, one_div_mul_eq_div]
  · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)).const_mul C
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using h _ (Real.sqrt_pos.2 ht.1)

end LevyTriplet

/-- **Convergence of infinitely divisible laws through the tails of their Lévy measures.** Let `μ n`
have the triplet `T n = (b n, σ² n, ν n)`, and let `μ₀` have the triplet `T₀ = (b₀, σ₀², ν₀)`.
Suppose that `ν n (x, ∞) → ν₀ (x, ∞)` and `ν n (-∞, -x) → ν₀ (-∞, -x)` for every
`x > 0`, that `ν n {y | x < |y|} ≤ C x ^ (-α)` for `x ∈ (0, 1)` and all large `n`, where `α < 2`,
that `σ² n → σ₀²` and that `b n → b₀`. Then `μ n` converges weakly to `μ₀`. -/
theorem tendsto_of_tendsto_levyMeasure_tails {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} {T : ℕ → LevyTriplet} {T₀ : LevyTriplet}
    (hT : ∀ n, HasLevyTriplet (μ n) (T n)) (hT₀ : HasLevyTriplet μ₀ T₀)
    (hright : ∀ x > 0, Tendsto (fun n ↦ (T n).levyMeasure.real (Ioi x)) atTop
      (𝓝 (T₀.levyMeasure.real (Ioi x))))
    (hleft : ∀ x > 0, Tendsto (fun n ↦ (T n).levyMeasure.real (Iio (-x))) atTop
      (𝓝 (T₀.levyMeasure.real (Iio (-x)))))
    {α C : ℝ} (hα : α < 2) (hC : ∀ᶠ n in atTop, ∀ x ∈ Ioo (0 : ℝ) 1,
      (T n).levyMeasure.real {y | x < |y|} ≤ C * x ^ (-α))
    (hg : Tendsto (fun n ↦ ((T n).gaussVar : ℝ)) atTop (𝓝 T₀.gaussVar))
    (hdrift : Tendsto (fun n ↦ (T n).drift) atTop (𝓝 T₀.drift)) :
    Tendsto μ atTop (𝓝 μ₀) := by
  refine tendsto_of_tendsto_levyTriplet hT hT₀
    (tendstoAwayFromZero_of_tendsto_tails (fun n _ hr ↦ ((T n).measure_abs_gt_lt_top hr).ne)
      (fun _ hr ↦ (T₀.measure_abs_gt_lt_top hr).ne) hright hleft)
    (hright 1 one_pos) (hleft 1 one_pos)
    (LevyTriplet.tendsto_truncVar_of_tendsto_measureReal_abs_gt hg (fun x hx ↦ ?_) hα hC) hdrift
  simpa only [LevyTriplet.measureReal_abs_gt_eq_add _ hx] using (hright x hx).add (hleft x hx)

end TauCeti
