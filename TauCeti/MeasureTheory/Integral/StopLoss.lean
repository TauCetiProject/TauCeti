/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CDF
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Ordered stop-loss transforms

The stop-loss transform of a law `μ` on `ℝ` is `t ↦ ∫ (x - t)⁺ dμ`. This file shows what ordered
stop-loss transforms, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`, say about the expectations
of other functions, and that the stop-loss transform determines the law. Summed over finitely
many random variables, stop-loss transforms also bound an expected maximum. The file makes no
reference to a particular stochastic order, so that both the increasing convex order and the
convex order can use it.

For the comparison of convex functions, a convex `φ` is the pointwise limit of the maxima of its
tangent lines at the points of finer and finer grids. If the grid points are `t₀ < ⋯ < t_K` with
tangent lines `ℓ₀, …, ℓ_K`, the maximum of the `ℓ_k` is `ℓ₀ + ∑ (ℓ_{k+1} - ℓ_k)⁺`, and each
`ℓ_{k+1} - ℓ_k` is affine with nonnegative slope, so its positive part is a nonnegative multiple of
a stop-loss function or a constant. The ordered stop-loss transforms then compare the
approximants, and dominated convergence passes to the limit; Fatou's lemma applied to the same
approximants gives integrability under the smaller law.

## Main results

* `TauCeti.tendsto_integral_max_sub_zero_atBot`: the put transform `t ↦ ∫ (t - x)⁺ dν` of a
  measure with finite first moment vanishes at `-∞`.
* `MeasureTheory.Integrable.integral_max_sub_zero_eq_integral_id_sub_add`: put–call parity.
* `MeasureTheory.Integrable.integrable_max_sub_zero_and_integral_le_of_forall_measure_Ioi_le` and
  `MeasureTheory.Integrable.integrable_max_sub_zero_and_integral_le_of_forall_measure_Iic_le`:
  ordered tails transfer integrability and compare stop-loss and put transforms, respectively.
* `TauCeti.integral_id_le_of_integral_max_sub_zero_le`: ordered stop-loss transforms of
  probability measures with finite first moment order the means.
* `ConvexOn.integral_le_integral_of_integral_max_sub_zero_le`: ordered stop-loss transforms order
  the expectations of a convex function whose tangent lines have ordered expectations.
* `ConvexOn.integrable_of_integral_max_sub_zero_le`: under the same hypotheses, a convex function
  integrable under the larger law is integrable under the smaller one.
* `TauCeti.continuous_integral_max_sub_zero`: continuity of the stop-loss transform.
* `TauCeti.tendsto_integral_max_sub_zero_sub_div` and
  `TauCeti.hasDerivWithinAt_integral_max_sub_zero`: its right derivative is `-ρ (t, ∞)`.
* `TauCeti.eq_of_integral_max_sub_zero_eq`: the stop-loss transform determines a probability
  measure with finite first moment.
* `TauCeti.integral_abs_sub_eq`: the absolute deviation `∫ |x - t| dρ` in terms of the stop-loss
  transform and the mean.
* `TauCeti.integral_sup'_le_add_sum_integral_max_sub_zero`: the expected maximum of finitely many
  integrable random variables is at most `t` plus the sum of their stop-loss transforms at `t`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 4.A.2, p. 183.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TauCeti

variable {μ ν : Measure ℝ}

/-- The put transform `t ↦ ∫ (t - x)⁺ dν` of a measure with finite first moment vanishes as
`t → -∞`, by dominated convergence. -/
theorem tendsto_integral_max_sub_zero_atBot (hν : Integrable id ν) :
    Tendsto (fun t ↦ ∫ x, max (t - x) 0 ∂ν) atBot (𝓝 0) := by
  have hbound : ∀ᶠ t in atBot, ∀ᵐ x ∂ν, ‖max (t - x) 0‖ ≤ |x| := by
    filter_upwards [eventually_le_atBot 0] with t ht
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [neg_abs_le x]) (abs_nonneg x)
  have hpt : ∀ᵐ x ∂ν, Tendsto (fun t ↦ max (t - x) 0) atBot (𝓝 0) := by
    refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot x] with t ht
    exact (max_eq_right (sub_nonpos.2 ht)).symm
  simpa using tendsto_integral_filter_of_dominated_convergence (F := fun t x ↦ max (t - x) 0)
    (fun x ↦ |x|)
    (Eventually.of_forall fun t ↦
      ((continuous_const.sub continuous_id).max continuous_const).aestronglyMeasurable)
    hbound hν.abs hpt

/-- **Put–call parity.** For a probability measure with finite first moment, the stop-loss
transform is the mean minus `t` plus the put transform:
`∫ (x - t)⁺ dμ = ∫ x dμ - t + ∫ (t - x)⁺ dμ`. -/
theorem _root_.MeasureTheory.Integrable.integral_max_sub_zero_eq_integral_id_sub_add
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ = ∫ x, x ∂μ - t + ∫ x, max (t - x) 0 ∂μ := by
  have h := integral_eq_integral_pos_part_sub_integral_neg_part (f := fun x ↦ x - t)
    (hμ.sub (integrable_const t))
  rw [integral_sub (f := fun x ↦ x) hμ (integrable_const t), integral_const, probReal_univ,
    one_smul] at h
  simp_rw [Real.coe_toNNReal', neg_sub] at h
  exact (eq_sub_iff_add_eq.mp h).symm

/-- Ordered upper tails above `t` transfer integrability of `(x - t)⁺` from `ν` to `μ` and
order the stop-loss transforms at `t`. -/
theorem
    _root_.MeasureTheory.Integrable.integrable_max_sub_zero_and_integral_le_of_forall_measure_Ioi_le
    {t : ℝ} (hν : Integrable (fun x ↦ max (x - t) 0) ν)
    (h : ∀ u, t < u → μ (Ioi u) ≤ ν (Ioi u)) :
    Integrable (fun x ↦ max (x - t) 0) μ ∧
      ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  refine hν.integrable_and_integral_le_of_forall_measure_superlevel_le (by fun_prop)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (ae_of_all _ fun _ ↦ le_max_right _ _) fun s hs ↦ ?_
  refine le_trans ?_ (measure_mono (ofPred_subset_ofPred_of_imp fun _ ↦ le_of_lt))
  rw [setOf_lt_max_sub_zero hs.le]
  exact h _ (lt_add_of_pos_right t hs)

/-- Ordered distribution functions below `t` transfer integrability of `(t - x)⁺` from `ν` to
`μ` and order the put transforms at `t`. -/
theorem
    _root_.MeasureTheory.Integrable.integrable_max_sub_zero_and_integral_le_of_forall_measure_Iic_le
    {t : ℝ} (hν : Integrable (fun x ↦ max (t - x) 0) ν)
    (h : ∀ u < t, μ (Iic u) ≤ ν (Iic u)) :
    Integrable (fun x ↦ max (t - x) 0) μ ∧
      ∫ x, max (t - x) 0 ∂μ ≤ ∫ x, max (t - x) 0 ∂ν := by
  refine hν.integrable_and_integral_le_of_forall_measure_superlevel_le (by fun_prop)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (ae_of_all _ fun _ ↦ le_max_right _ _) fun s hs ↦ ?_
  refine le_trans (measure_mono (ofPred_subset_ofPred_of_imp fun _ ↦ le_of_lt)) ?_
  have heq : {x | s ≤ max (t - x) 0} = Iic (t - s) := by
    ext x
    simp only [mem_ofPred_eq, mem_Iic, le_max_iff, not_le.2 hs, or_false]
    exact le_sub_comm
  rw [heq]
  exact h _ (sub_lt_self t hs)

/-- If the stop-loss transforms of two probability measures with finite first moment are ordered,
`∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`, then so are their means. -/
theorem integral_id_le_of_integral_max_sub_zero_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hstop : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν) :
    ∫ x, x ∂μ ≤ ∫ x, x ∂ν := by
  -- For every `t`, `E_μ X - t ≤ E_μ (X - t)⁺ ≤ E_ν (X - t)⁺ = E_ν X - t + E_ν (t - X)⁺`.
  have hle (t : ℝ) : ∫ x, x ∂μ ≤ ∫ x, x ∂ν + ∫ x, max (t - x) 0 ∂ν := by
    have hμt : ∫ x, x ∂μ - t ≤ ∫ x, max (x - t) 0 ∂μ := by
      rw [hμ.integral_max_sub_zero_eq_integral_id_sub_add]
      exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ le_max_right _ _)
    linarith [hstop t, hν.integral_max_sub_zero_eq_integral_id_sub_add t]
  -- The put transform `E_ν (t - X)⁺` vanishes as `t → -∞`.
  have := (tendsto_integral_max_sub_zero_atBot hν).const_add (∫ x, x ∂ν)
  rw [add_zero] at this
  exact ge_of_tendsto this (Eventually.of_forall hle)

/-- If the stop-loss transforms of two probability measures are ordered, then
`∫ (c x + e)⁺ dμ ≤ ∫ (c x + e)⁺ dν` for every `c ≥ 0` and every `e`. -/
private theorem integral_max_mul_add_zero_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hstop : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν) {c : ℝ} (hc : 0 ≤ c)
    (e : ℝ) : ∫ x, max (c * x + e) 0 ∂μ ≤ ∫ x, max (c * x + e) 0 ∂ν := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hpt : (fun x ↦ max (c * x + e) 0) = fun x ↦ c * max (x - (-e / c)) 0 := by
    funext x
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_sub, mul_div_cancel₀ _ hc.ne']
    ring_nf
  rw [hpt, integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hstop _) hc.le

/-- **The right derivative of the stop-loss transform.** For a finite measure `ρ` on `ℝ` with
finite first moment, the difference quotients `(∫ (x - t)⁺ dρ - ∫ (x - (t + ε))⁺ dρ) / ε` tend to
the tail `ρ (t, ∞)` as `ε → 0⁺`: the stop-loss transform has right derivative `-ρ (t, ∞)`. -/
theorem tendsto_integral_max_sub_zero_sub_div {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : Integrable id ρ) (t : ℝ) :
    Tendsto (fun ε ↦ (∫ x, max (x - t) 0 ∂ρ - ∫ x, max (x - (t + ε)) 0 ∂ρ) / ε) (𝓝[>] 0)
      (𝓝 (ρ.real (Ioi t))) := by
  have hint (s : ℝ) : Integrable (fun x ↦ max (x - s) 0) ρ := hρ.max_sub_zero (measure_ne_top _ _)
  have heq : ∀ ε, (∫ x, max (x - t) 0 ∂ρ - ∫ x, max (x - (t + ε)) 0 ∂ρ) / ε =
      ∫ x, (max (x - t) 0 - max (x - (t + ε)) 0) / ε ∂ρ := fun ε ↦ by
    rw [integral_div, integral_sub (hint t) (hint (t + ε))]
  simp_rw [heq]
  rw [← integral_indicator_one measurableSet_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun ε ↦ (((hint t).sub (hint (t + ε))).div_const ε).aestronglyMeasurable)
    ?_ (integrable_const 1) (ae_of_all _ fun x ↦ ?_)
  · -- The positive part is 1-Lipschitz, so the difference quotients are bounded by `1`.
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hε, div_le_one hε]
    refine (abs_max_sub_max_le_abs (x - t) (x - (t + ε)) 0).trans_eq ?_
    rw [show x - t - (x - (t + ε)) = ε by ring, abs_of_pos hε]
  · refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ Ioi t
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (mem_Ioi.1 hx))] with ε hε
      rw [indicator_of_mem hx, max_eq_left (by linarith [mem_Ioi.1 hx]),
        max_eq_left (by linarith [hε.2]), Pi.one_apply]
      field_simp [hε.1.ne']
      ring
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hx' : x ≤ t := not_lt.1 hx
      rw [indicator_of_notMem hx, max_eq_right (by linarith), max_eq_right (by linarith)]
      simp

/-- If the threshold is at least `a`, only observations in `(a, ∞)` affect the stop-loss
transform. -/
theorem setIntegral_max_sub_zero_Ioi {a t : ℝ} (hat : a ≤ t) :
    ∫ x in Ioi a, max (x - t) 0 ∂μ = ∫ x, max (x - t) 0 ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦
    max_eq_right (sub_nonpos.2 ((not_lt.1 hx).trans hat))

/-- For any finite measure, the stop-loss transform is continuous. This includes the case
where every positive-part integral is undefined and hence zero. -/
theorem continuous_integral_max_sub_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (fun t ↦ ∫ x, max (x - t) 0 ∂μ) := by
  by_cases h : ∃ s : ℝ, Integrable (fun x ↦ max (x - s) 0) μ
  swap
  · push Not at h
    simp only [fun t ↦ integral_undef (h t)]
    exact continuous_const
  obtain ⟨s, hs⟩ := h
  have hi (t : ℝ) : Integrable (fun x ↦ max (x - t) 0) μ := by
    refine (hs.add (integrable_const |s - t|)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    simp only [Pi.add_apply]
    exact max_le (by linarith [le_max_left (x - s) 0, le_abs_self (s - t)])
      (add_nonneg (le_max_right _ _) (abs_nonneg _))
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ max (x - (t - 1)) 0) (Eventually.of_forall fun s ↦ (hi s).aestronglyMeasurable)
    ?_ (hi _) (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [Ioi_mem_nhds (show t - 1 < t by linarith)] with s hs
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max (sub_le_sub_left hs.le x) le_rfl
  · exact (continuousAt_const.sub continuousAt_id).max continuousAt_const

/-- The right derivative of the stop-loss transform is the negative mass strictly above the
threshold, even when the threshold itself has positive mass. -/
theorem hasDerivWithinAt_integral_max_sub_zero [IsFiniteMeasure μ] (hμ : Integrable id μ)
    (t : ℝ) :
    HasDerivWithinAt (fun s ↦ ∫ x, max (x - s) 0 ∂μ) (-μ.real (Ioi t)) (Ici t) t := by
  have ht : Tendsto (fun s ↦ s - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ h ↦ sub_pos.2 h⟩
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine ((tendsto_integral_max_sub_zero_sub_div hμ t).neg.comp ht).congr fun s ↦ ?_
  simp [slope_fun_def_field, ← neg_div, neg_sub]

/-- **The stop-loss transform determines the law.** Two probability measures on `ℝ` with finite
first moment and the same stop-loss transforms, `∫ (x - t)⁺ dμ = ∫ (x - t)⁺ dν` for every `t`,
are equal. -/
theorem eq_of_integral_max_sub_zero_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (h : ∀ t, ∫ x, max (x - t) 0 ∂μ = ∫ x, max (x - t) 0 ∂ν) : μ = ν := by
  refine Measure.eq_of_cdf μ ν ?_
  ext t
  have := tendsto_nhds_unique (tendsto_integral_max_sub_zero_sub_div hμ t)
    (by simpa only [h] using tendsto_integral_max_sub_zero_sub_div hν t)
  rw [cdf_eq_real, cdf_eq_real, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
    probReal_compl_eq_one_sub measurableSet_Ioi, this]

/-- The absolute deviation `∫ |x - t| dρ` of a probability measure with finite first moment is
`2 ∫ (x - t)⁺ dρ - (∫ x dρ - t)`, by Mathlib's
`integral_abs_eq_two_mul_integral_posPart_sub_integral` applied to `x ↦ x - t`. -/
theorem integral_abs_sub_eq {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : Integrable id ρ)
    (t : ℝ) : ∫ x, |x - t| ∂ρ = 2 * ∫ x, max (x - t) 0 ∂ρ - (∫ x, x ∂ρ - t) := by
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral (f := fun x ↦ x - t)
    (hρ.sub (integrable_const t)), integral_sub (f := fun x ↦ x) hρ (integrable_const t),
    integral_const, probReal_univ, one_smul]
  simp only [posPart_def]

/-- **Expected maximum through stop-loss transforms.** For finitely many integrable real random
variables `Xᵢ` on a probability space and every level `t`,
`E maxᵢ Xᵢ ≤ t + ∑ᵢ E (Xᵢ - t)⁺`. No independence is assumed. -/
theorem integral_sup'_le_add_sum_integral_max_sub_zero {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, Integrable (X i) P) (t : ℝ) :
    ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂P ≤ t + ∑ i ∈ s, ∫ ω, max (X i ω - t) 0 ∂P := by
  have hpos (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ max (X i ω - t) 0) P :=
    ((hX i hi).sub (integrable_const t)).pos_part
  have hsum := integrable_finsetSum s hpos
  calc ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂P
      ≤ ∫ ω, (t + ∑ i ∈ s, max (X i ω - t) 0) ∂P := by
        refine integral_mono (integrable_finset_sup' hs hX) ((integrable_const t).add hsum)
          fun ω ↦ Finset.sup'_le hs _ fun i hi ↦ ?_
        have := Finset.single_le_sum (f := fun j ↦ max (X j ω - t) 0)
          (fun j _ ↦ le_max_right _ _) hi
        linarith [le_max_left (X i ω - t) 0]
    _ = t + ∑ i ∈ s, ∫ ω, max (X i ω - t) 0 ∂P := by
        rw [integral_add (integrable_const t) hsum, integral_finsetSum s hpos, integral_const,
          probReal_univ, one_smul]

end TauCeti

namespace ConvexOn

open TauCeti

variable {μ ν : Measure ℝ} {φ : ℝ → ℝ}

/-- The tangent line of `φ` at `t`, with the right derivative as slope, evaluated at `y`. -/
private noncomputable def tangent (φ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  φ t + derivWithin φ (Ioi t) t * (y - t)

private theorem tangent_le (hφ : ConvexOn ℝ univ φ) (t y : ℝ) : tangent φ t y ≤ φ y :=
  hφ.add_rightDeriv_mul_sub_le (by simp) (mem_univ y)

private theorem rightDeriv_mono (hφ : ConvexOn ℝ univ φ) :
    Monotone fun t ↦ derivWithin φ (Ioi t) t :=
  fun a b hab ↦ hφ.monotoneOn_rightDeriv (by simp) (by simp) hab

/-- To the right of both tangency points, the tangent line at the larger point is the larger. -/
private theorem tangent_le_tangent_of_le (hφ : ConvexOn ℝ univ φ) {s u y : ℝ} (hsu : s ≤ u)
    (huy : u ≤ y) : tangent φ s y ≤ tangent φ u y := by
  have h₁ := hφ.tangent_le s u
  have h₂ := mul_le_mul_of_nonneg_right (hφ.rightDeriv_mono hsu) (sub_nonneg.2 huy)
  simp only [tangent] at h₁ ⊢
  linarith

/-- To the left of both tangency points, the tangent line at the smaller point is the larger. -/
private theorem tangent_le_tangent_of_le_left (hφ : ConvexOn ℝ univ φ) {s u y : ℝ} (hsu : s ≤ u)
    (hys : y ≤ s) : tangent φ u y ≤ tangent φ s y := by
  have h₁ := hφ.tangent_le u s
  have h₂ := mul_le_mul_of_nonneg_right (hφ.rightDeriv_mono hsu) (sub_nonneg.2 hys)
  simp only [tangent] at h₁ ⊢
  linarith

/-- The maximum of the tangent lines of `φ` at `p 0 ≤ ⋯ ≤ p K`, written as the first tangent line
plus the positive parts of the differences of consecutive ones. -/
private noncomputable def approx (φ : ℝ → ℝ) (p : ℕ → ℝ) (K : ℕ) (y : ℝ) : ℝ :=
  tangent φ (p 0) y + ∑ i ∈ Finset.range K, max (tangent φ (p (i + 1)) y - tangent φ (p i) y) 0

/-- `approx φ p K` is the maximum of the tangent lines at `p 0, …, p K`: it lies above each of
them and below `φ`, and to the right of `p K` it is the last tangent line. -/
private theorem approx_spec (hφ : ConvexOn ℝ univ φ) {p : ℕ → ℝ} (hp : Monotone p) (y : ℝ)
    (K : ℕ) : (∀ k ≤ K, tangent φ (p k) y ≤ approx φ p K y) ∧ approx φ p K y ≤ φ y ∧
      (p K ≤ y → approx φ p K y = tangent φ (p K) y) := by
  induction K with
  | zero =>
    simp only [approx, Finset.range_zero, Finset.sum_empty, add_zero, nonpos_iff_eq_zero,
      forall_eq, le_refl, implies_true, and_true, true_and]
    exact hφ.tangent_le _ y
  | succ K ih =>
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    have hstep : approx φ p (K + 1) y =
        approx φ p K y + max (tangent φ (p (K + 1)) y - tangent φ (p K) y) 0 := by
      simp only [approx, Finset.sum_range_succ, add_assoc]
    by_cases hKy : p K ≤ y
    · rw [hstep, ih₃ hKy, add_max_sub_zero_eq_max]
      refine ⟨fun k hk ↦ ?_, max_le (hφ.tangent_le _ y) (hφ.tangent_le _ y), fun h ↦
        max_eq_right (hφ.tangent_le_tangent_of_le (hp K.le_succ) h)⟩
      rcases (Nat.le_succ_iff.1 hk) with hk | rfl
      · exact (ih₃ hKy ▸ ih₁ k hk).trans (le_max_left _ _)
      · exact le_max_right _ _
    · have hlt : tangent φ (p (K + 1)) y ≤ tangent φ (p K) y :=
        hφ.tangent_le_tangent_of_le_left (hp K.le_succ) (le_of_not_ge hKy)
      rw [hstep, max_eq_right (sub_nonpos.2 hlt), add_zero]
      refine ⟨fun k hk ↦ ?_, ih₂, fun h ↦ absurd ((hp K.le_succ).trans h) hKy⟩
      rcases (Nat.le_succ_iff.1 hk) with hk | rfl
      · exact ih₁ k hk
      · exact hlt.trans (ih₁ K le_rfl)

/-- The difference of two tangent lines is affine, with slope the difference of the right
derivatives. -/
private theorem tangent_sub_tangent (φ : ℝ → ℝ) (s u y : ℝ) :
    tangent φ u y - tangent φ s y =
      (derivWithin φ (Ioi u) u - derivWithin φ (Ioi s) s) * y +
        (φ u - derivWithin φ (Ioi u) u * u - (φ s - derivWithin φ (Ioi s) s * s)) := by
  simp only [tangent]
  ring

private theorem integrable_tangent [IsFiniteMeasure μ] (hμ : Integrable id μ) (φ : ℝ → ℝ)
    (t : ℝ) : Integrable (tangent φ t) μ := by
  unfold tangent
  exact (integrable_const _).add ((hμ.sub (integrable_const t)).const_mul _)

private theorem integral_tangent [IsProbabilityMeasure μ] (hμ : Integrable id μ) (φ : ℝ → ℝ)
    (t : ℝ) :
    ∫ y, tangent φ t y ∂μ = φ t + derivWithin φ (Ioi t) t * (∫ y, y ∂μ - t) := by
  have hlin : Integrable (fun y ↦ derivWithin φ (Ioi t) t * (y - t)) μ :=
    (hμ.sub (integrable_const t)).const_mul _
  unfold tangent
  rw [integral_add (integrable_const _) hlin, integral_const_mul,
    integral_sub (f := fun y ↦ y) hμ (integrable_const t)]
  simp

private theorem integrable_approx [IsFiniteMeasure μ] (hμ : Integrable id μ) (p : ℕ → ℝ)
    (K : ℕ) : Integrable (approx φ p K) μ := by
  unfold approx
  exact (integrable_tangent hμ φ _).add (integrable_finsetSum _ fun i _ ↦
    ((integrable_tangent hμ φ _).sub (integrable_tangent hμ φ _)).pos_part)

/-- Ordered stop-loss transforms and ordered expectations of the tangent lines order the
expectations of the maxima of tangent lines. -/
private theorem integral_approx_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hφ : ConvexOn ℝ univ φ) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hstop : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν)
    (hmean : ∀ t, derivWithin φ (Ioi t) t * ∫ x, x ∂μ ≤ derivWithin φ (Ioi t) t * ∫ x, x ∂ν)
    {p : ℕ → ℝ} (hp : Monotone p) (K : ℕ) :
    ∫ y, approx φ p K y ∂μ ≤ ∫ y, approx φ p K y ∂ν := by
  have hint {m : Measure ℝ} [IsProbabilityMeasure m] (hm : Integrable id m) :
      ∫ y, approx φ p K y ∂m = ∫ y, tangent φ (p 0) y ∂m +
        ∑ i ∈ Finset.range K, ∫ y, max (tangent φ (p (i + 1)) y - tangent φ (p i) y) 0 ∂m := by
    have hterm (i : ℕ) (_ : i ∈ Finset.range K) :
        Integrable (fun y ↦ max (tangent φ (p (i + 1)) y - tangent φ (p i) y) 0) m :=
      ((integrable_tangent hm φ _).sub (integrable_tangent hm φ _)).pos_part
    unfold approx
    rw [integral_add (integrable_tangent hm φ _) (integrable_finsetSum _ hterm),
      integral_finsetSum _ hterm]
  rw [hint hμ, hint hν]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
  · rw [integral_tangent hμ, integral_tangent hν, mul_sub, mul_sub]
    linarith [hmean (p 0)]
  · simp_rw [tangent_sub_tangent]
    exact integral_max_mul_add_zero_le hstop
      (sub_nonneg.2 (hφ.rightDeriv_mono (hp i.le_succ))) _

/-- The grid `k / (N + 1) - N`, `k ≤ 2 N (N + 1)`, of mesh `1 / (N + 1)` on `[-N, N]`. -/
private noncomputable def grid (N k : ℕ) : ℝ := k / (N + 1) - N

private theorem monotone_grid (N : ℕ) : Monotone (grid N) := fun a b hab ↦ by
  unfold grid
  gcongr

private theorem grid_mul_add_one (N : ℕ) : grid N (N * (N + 1)) = 0 := by
  unfold grid
  push_cast
  rw [mul_div_assoc, div_self (by positivity), mul_one, sub_self]

/-- The tangent line at `0`, a point of every grid, lies below the maxima of the tangent lines at
the grid points. -/
private theorem tangent_zero_le_approx_grid (hφ : ConvexOn ℝ univ φ) (N : ℕ) (y : ℝ) :
    tangent φ 0 y ≤ approx φ (grid N) (2 * N * (N + 1)) y := by
  have h := (approx_spec hφ (monotone_grid N) y (2 * N * (N + 1))).1 (N * (N + 1))
    (Nat.mul_le_mul_right (N + 1) (by omega))
  rwa [grid_mul_add_one] at h

/-- For `|y| ≤ N`, the grid point of index `⌊(y + N) (N + 1)⌋₊ ≤ 2 N (N + 1)` lies in
`(y - 1 / (N + 1), y]`. -/
private theorem grid_floor_spec {y : ℝ} {N : ℕ} (hyN : |y| ≤ N) :
    ⌊(y + N) * (N + 1)⌋₊ ≤ 2 * N * (N + 1) ∧ grid N ⌊(y + N) * (N + 1)⌋₊ ≤ y ∧
      y - 1 / ((N : ℝ) + 1) < grid N ⌊(y + N) * (N + 1)⌋₊ := by
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have ha : 0 ≤ (y + N) * (N + 1) := mul_nonneg (by linarith [neg_abs_le y]) hpos.le
  have h₁ : (⌊(y + N) * (N + 1)⌋₊ : ℝ) ≤ (y + N) * (N + 1) := Nat.floor_le ha
  have h₂ : y + N < (⌊(y + N) * (N + 1)⌋₊ + 1) / (N + 1) := by
    rw [lt_div_iff₀ hpos]
    exact Nat.lt_floor_add_one _
  rw [add_div] at h₂
  refine ⟨Nat.floor_le_of_le ?_, ?_, ?_⟩
  · push_cast
    nlinarith [le_abs_self y]
  · rw [grid, sub_le_iff_le_add, div_le_iff₀ hpos]
    linarith
  · rw [grid]
    linarith

/-- The maxima of the tangent lines of a convex function at the points of the grids of mesh
`1 / (N + 1)` on `[-N, N]` converge pointwise to the function. -/
private theorem tendsto_approx_grid (hφ : ConvexOn ℝ univ φ) (y : ℝ) :
    Tendsto (fun N : ℕ ↦ approx φ (grid N) (2 * N * (N + 1)) y) atTop (𝓝 (φ y)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun s ↦ derivWithin φ (Ioi s) s := ⟨_, rfl⟩
  have hDmono : Monotone D := by
    rw [hD]
    exact hφ.rightDeriv_mono
  -- The grid point `t N = grid N (k N)` satisfies `y - 1 / (N + 1) < t N ≤ y` once `|y| ≤ N`.
  set k : ℕ → ℕ := fun N ↦ ⌊(y + N) * (N + 1)⌋₊
  set t : ℕ → ℝ := fun N ↦ grid N (k N)
  have hk : ∀ᶠ N : ℕ in atTop,
      k N ≤ 2 * N * (N + 1) ∧ t N ≤ y ∧ y - 1 / ((N : ℝ) + 1) < t N := by
    filter_upwards [eventually_ge_atTop ⌈|y|⌉₊] with N hN
    exact grid_floor_spec ((Nat.le_ceil _).trans (by exact_mod_cast hN))
  have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto t atTop (𝓝 y) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ ↦ y - 1 / ((N : ℝ) + 1))
      (by simpa using (tendsto_const_nhds (x := y)).sub hinv) tendsto_const_nhds ?_ ?_
    · filter_upwards [hk] with N hN using hN.2.2.le
    · filter_upwards [hk] with N hN using hN.2.1
  -- The tangent lines at `t N`, evaluated at `y`, converge to `φ y`.
  have hcont : Continuous φ := continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hφ)
  have hslope : Tendsto (fun N ↦ D (t N) * (y - t N)) atTop (𝓝 0) := by
    have hgap : Tendsto (fun N ↦ y - t N) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := y)).sub ht
    refine squeeze_zero_norm' ?_ (by simpa using hgap.const_mul (|D (y - 1)| + |D y|))
    filter_upwards [hk] with N hN
    have hinv₁ : 1 / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [N.cast_nonneg (α := ℝ)]
    have hlo := hDmono (show y - 1 ≤ t N by linarith [hN.2.2])
    have hhi := hDmono hN.2.1
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 hN.2.1)]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (sub_nonneg.2 hN.2.1)
    · linarith [neg_abs_le (D (y - 1)), abs_nonneg (D y)]
    · linarith [le_abs_self (D y), abs_nonneg (D (y - 1))]
  have htan : Tendsto (fun N ↦ tangent φ (t N) y) atTop (𝓝 (φ y)) := by
    simpa [tangent, hD] using (hcont.continuousAt.tendsto.comp ht).add hslope
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htan tendsto_const_nhds ?_ ?_
  · filter_upwards [hk] with N hN
    exact (approx_spec hφ (monotone_grid N) y _).1 _ hN.1
  · exact Eventually.of_forall fun N ↦ (approx_spec hφ (monotone_grid N) y _).2.1

/-- **Convex functions and ordered stop-loss transforms.** Let `μ, ν` be probability measures on
`ℝ` with finite first moment whose stop-loss transforms are ordered,
`∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. If `φ` is convex, integrable under both laws, and
its tangent lines have ordered expectations, in the sense that `φ'₊(t) E_μ X ≤ φ'₊(t) E_ν X` for
the right derivative `φ'₊` of `φ` at every `t`, then `∫ φ dμ ≤ ∫ φ dν`.

The condition on the tangent lines holds when the means agree, and when `φ` is nondecreasing and
`E_μ X ≤ E_ν X`. -/
theorem integral_le_integral_of_integral_max_sub_zero_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hφ : ConvexOn ℝ univ φ) (hμ : Integrable id μ)
    (hν : Integrable id ν) (hstop : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν)
    (hmean : ∀ t, derivWithin φ (Ioi t) t * ∫ x, x ∂μ ≤ derivWithin φ (Ioi t) t * ∫ x, x ∂ν)
    (hφμ : Integrable φ μ) (hφν : Integrable φ ν) : ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  -- The approximants lie between `φ` and its tangent line at `0`, a point of every grid.
  have hbound (N : ℕ) (y : ℝ) :
      ‖approx φ (grid N) (2 * N * (N + 1)) y‖ ≤ |φ y| + |tangent φ 0 y| := by
    have h₀ := tangent_zero_le_approx_grid hφ N y
    have h₂ := (approx_spec hφ (monotone_grid N) y (2 * N * (N + 1))).2.1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (tangent φ 0 y), le_abs_self (φ y),
      abs_nonneg (φ y), abs_nonneg (tangent φ 0 y)]
  have hlim {m : Measure ℝ} [IsProbabilityMeasure m] (hm : Integrable id m)
      (hφm : Integrable φ m) :
      Tendsto (fun N : ℕ ↦ ∫ y, approx φ (grid N) (2 * N * (N + 1)) y ∂m) atTop
        (𝓝 (∫ y, φ y ∂m)) :=
    tendsto_integral_of_dominated_convergence _
      (fun N ↦ (integrable_approx hm _ _).aestronglyMeasurable)
      (hφm.abs.add (integrable_tangent hm φ 0).abs) (fun N ↦ ae_of_all _ (hbound N))
      (ae_of_all _ (tendsto_approx_grid hφ))
  exact le_of_tendsto_of_tendsto' (hlim hμ hφμ) (hlim hν hφν) fun N ↦
    integral_approx_le hφ hμ hν hstop hmean (monotone_grid N) _

/-- **Integrability from ordered stop-loss transforms.** Under the hypotheses of
`ConvexOn.integral_le_integral_of_integral_max_sub_zero_le`, a convex function integrable under
the larger law `ν` is integrable under `μ`. -/
theorem integrable_of_integral_max_sub_zero_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hφ : ConvexOn ℝ univ φ) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hstop : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν)
    (hmean : ∀ t, derivWithin φ (Ioi t) t * ∫ x, x ∂μ ≤ derivWithin φ (Ioi t) t * ∫ x, x ∂ν)
    (hφν : Integrable φ ν) : Integrable φ μ := by
  -- The approximants minus the tangent line `ℓ` at `0` are nonnegative, lie below `φ - ℓ` and
  -- converge to it; their `μ`-integrals are bounded, so by Fatou's lemma `φ - ℓ` is integrable.
  set g : ℕ → ℝ → ℝ := fun N y ↦ approx φ (grid N) (2 * N * (N + 1)) y - tangent φ 0 y
  have hg₀ (N : ℕ) (y : ℝ) : 0 ≤ g N y := sub_nonneg.2 (tangent_zero_le_approx_grid hφ N y)
  have hgint (N : ℕ) : Integrable (g N) μ :=
    (integrable_approx hμ _ _).sub (integrable_tangent hμ φ 0)
  have hgle (N : ℕ) : ∫ y, g N y ∂μ ≤ ∫ y, φ y ∂ν - ∫ y, tangent φ 0 y ∂μ := by
    rw [integral_sub (integrable_approx hμ _ _) (integrable_tangent hμ φ 0)]
    gcongr
    refine (integral_approx_le hφ hμ hν hstop hmean (monotone_grid N) _).trans ?_
    exact integral_mono (integrable_approx hν _ _) hφν fun y ↦
      (approx_spec hφ (monotone_grid N) y _).2.1
  have hdiff : Integrable (fun y ↦ φ y - tangent φ 0 y) μ :=
    integrable_of_tendsto_of_integral_le (l := atTop) (F := g)
      (D := ∫ y, φ y ∂ν - ∫ y, tangent φ 0 y ∂μ) (.of_forall hgint)
      (.of_forall fun N ↦ ae_of_all _ (hg₀ N))
      (ae_of_all _ fun y ↦ (tendsto_approx_grid hφ y).sub_const _) (.of_forall hgle)
  exact (hdiff.add (integrable_tangent hμ φ 0)).congr
    (ae_of_all _ fun y ↦ by simp only [Pi.add_apply, sub_add_cancel])

end ConvexOn
