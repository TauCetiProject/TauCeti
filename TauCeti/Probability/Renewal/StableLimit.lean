/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.Probability.Distributions.Stable.Positive
public import TauCeti.Probability.Renewal.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Analysis.CompletelyMonotone.Laplace.Continuity
import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# The stable limit of the arrival times of a renewal process with infinite mean

Let `T 0, T 1, …` be independent nonnegative increments with common law `F`, whose tail
`F((x, ∞))` is regularly varying with index `-α`, `0 < α < 1`, so that the increments have infinite
mean. The `n`-th arrival time `S n = T 0 + ⋯ + T (n - 1)` is then of the order of the largest of its
summands. If `a` is a *quantile norming*, that is `n F((a n, ∞)) → 1`, then `S n / a n` converges in
distribution, without any centering, to the positive `α`-stable law with Laplace transform
`λ ↦ exp (-Γ(1 - α) λ ^ α)`. Quantile normings exist, tend to `∞`, and are regularly varying with
index `1 / α` (`TauCeti.IsRegularlyVarying.isRegularlyVarying_natCeil_of_tendsto_mul`).

The Laplace transform of `S n / a n` is `F̂(λ / a n) ^ n`, whose limit is computed by the Abelian
estimate `1 - F̂(s) ∼ Γ(1 - α) F((1 / s, ∞))`; the continuity theorem for Laplace transforms turns
this into convergence in distribution.

## Main results

* `TauCeti.Probability.tendstoInDistribution_arrival_div`: `S n / a n` converges in distribution to
  `positiveStableMeasure α (Γ(1 - α))` for every quantile norming `a`.
* `MeasureTheory.Measure.tendstoInDistribution_sum_eval_infinitePi_div`: the same limit for the
  sums of the coordinates of an infinite product of copies of `F`.
* `TauCeti.Probability.exists_norming_tendstoInDistribution`: a quantile norming exists, and
  the limit law is characterized by its Laplace transform.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, volume II,
  second edition, Wiley, 1971, §XIII.6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℕ → Ω → ℝ≥0} {α : ℝ}

/-- The normed arrival times converge in distribution as random variables with values in `ℝ≥0`. -/
private theorem tendstoInDistribution_toNNReal_mul_arrival (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0)))) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (T 0)) (a n)) atTop (𝓝 1)) :
    haveI := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
    TendstoInDistribution (fun n ω ↦ (a n)⁻¹.toNNReal * arrival T n ω) atTop Real.toNNReal
      (fun _ ↦ P) (positiveStableMeasure α (Real.Gamma (1 - α))) := by
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  have hT (n : ℕ) : AEMeasurable (T n) P := (hid n).aemeasurable_fst
  have hatop := hF.tendsto_atTop_of_tendsto_mul (antitone_tailFn _) tendsto_natCast_atTop_atTop ha
  refine (tendstoInDistribution_iff_tendsto_laplaceTransform
    (fun n ↦ (aemeasurable_arrival hT n).const_mul _) (by fun_prop)).2 fun l hl ↦ ?_
  have hlaw (n : ℕ) : laplaceTransform (P.map fun ω ↦ (a n)⁻¹.toNNReal * arrival T n ω) l =
      laplaceTransform (P.map (T 0)) ((a n)⁻¹.toNNReal * l) ^ n := by
    rw [← laplaceTransform_convolutionPower, ← (hasLaw_arrival hindep hid n).map_eq,
      ← laplaceTransform_map_const_mul,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (aemeasurable_arrival hT n),
      Function.comp_def]
  simp only [hlaw]
  rw [laplaceTransform_map_toNNReal_positiveStableMeasure hα
    (Real.Gamma_pos_of_pos (by linarith [hα.2])).le hl]
  rcases hl.eq_or_lt with rfl | hl
  · simp [Real.zero_rpow hα.1.ne']
  refine (tendsto_laplaceTransform_div_pow _ hα.2 hF ha hl).congr' ?_
  filter_upwards [hatop.eventually_gt_atTop 0] with n hn
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hn.le), div_eq_inv_mul]

/-- **The stable limit of the arrival times.** Let `T 0, T 1, …` be independent nonnegative
increments with common law `F`, whose tail is regularly varying with index `-α`, `0 < α < 1`, and
let `a` satisfy `n F((a n, ∞)) → 1`. Then `arrival T n / a n` converges in distribution, without
centering, to the positive `α`-stable law with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. -/
theorem tendstoInDistribution_arrival_div (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0)))) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (T 0)) (a n)) atTop (𝓝 1)) :
    haveI := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
    TendstoInDistribution (fun n ω ↦ (arrival T n ω : ℝ) / a n) atTop id (fun _ ↦ P)
      (positiveStableMeasure α (Real.Gamma (1 - α))) := by
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  have hT (n : ℕ) : AEMeasurable (T n) P := (hid n).aemeasurable_fst
  have hatop := hF.tendsto_atTop_of_tendsto_mul (antitone_tailFn _) tendsto_natCast_atTop_atTop ha
  have hlim := (tendstoInDistribution_toNNReal_mul_arrival hindep hid hα hF ha).continuous_comp
    NNReal.continuous_coe
  have hid' : ((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal
      =ᵐ[positiveStableMeasure α (Real.Gamma (1 - α))] id := by
    filter_upwards [ae_nonneg_positiveStableMeasure hα
      (Real.Gamma_pos_of_pos (by linarith [hα.2])).le] with x hx using Real.coe_toNNReal x hx
  have hlim' := hlim.congr (fun _ ↦ EventuallyEq.rfl) hid'
  refine ⟨fun n ↦ (aemeasurable_arrival hT n).coe_nnreal_real.div_const _, aemeasurable_id,
    hlim'.tendsto.congr' ?_⟩
  -- The two normalizations agree as soon as `a n > 0`.
  filter_upwards [hatop.eventually_gt_atTop 0] with n hn
  congr 2
  ext ω
  simp [Real.coe_toNNReal _ (inv_nonneg.2 hn.le), div_eq_inv_mul]

/-- **The stable limit of the sums of the coordinates of a product space.** Let the tail of a
probability law `F` on `[0, ∞)` be regularly varying with index `-α`, `0 < α < 1`, and let
`n F((a n, ∞)) → 1`. Under the infinite product of copies of `F`, the sum of the first `n`
coordinates divided by `a n` converges in distribution to the positive `α`-stable law with Laplace
transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. -/
theorem _root_.MeasureTheory.Measure.tendstoInDistribution_sum_eval_infinitePi_div
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    haveI := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
    TendstoInDistribution (fun n (ω : ℕ → ℝ≥0) ↦ (∑ i ∈ Finset.range n, (ω i : ℝ)) / a n) atTop id
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ F)
      (positiveStableMeasure α (Real.Gamma (1 - α))) := by
  have hiid := F.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hmap := hiid.map_eq 0
  simpa [arrival_def] using tendstoInDistribution_arrival_div hiid.iIndepFun
    (fun n ↦ hiid.identDistrib n 0) hα (hmap.symm ▸ hF) (hmap.symm ▸ ha)

/-- **Existence of the stable limit.** For independent nonnegative increments whose common law has a
regularly varying tail of index `-α`, `0 < α < 1`, a quantile norming exists, and there is a
probability measure `ν` on `ℝ`, with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`, to which
`arrival T n / a n` converges in distribution for every quantile norming `a`. -/
theorem exists_norming_tendstoInDistribution (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (T 0)))) :
    (∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
      Tendsto (fun n : ℕ ↦ n * tailFn (P.map (T 0)) (a n)) atTop (𝓝 1)) ∧
    ∃ ν : Measure ℝ, ∃ _ : IsProbabilityMeasure ν,
      (∀ l : ℝ, 0 ≤ l →
        ∫ x, Real.exp (-(l * x)) ∂ν = Real.exp (-(Real.Gamma (1 - α) * l ^ α))) ∧
      ∀ a : ℕ → ℝ, Tendsto (fun n : ℕ ↦ n * tailFn (P.map (T 0)) (a n)) atTop (𝓝 1) →
        TendstoInDistribution (fun n ω ↦ (arrival T n ω : ℝ) / a n) atTop id (fun _ ↦ P) ν := by
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  obtain ⟨a, hpos, ha⟩ := hF.exists_tendsto_mul_comp (antitone_tailFn _) (neg_lt_zero.2 hα.1)
  exact ⟨⟨fun n ↦ a n, fun n ↦ hpos n, ha.comp tendsto_natCast_atTop_atTop⟩,
    positiveStableMeasure α (Real.Gamma (1 - α)), this,
    fun l hl ↦ integral_exp_neg_mul_positiveStableMeasure hα
      (Real.Gamma_pos_of_pos (by linarith [hα.2])).le hl,
    fun a ha ↦ tendstoInDistribution_arrival_div hindep hid hα hF ha⟩

end TauCeti.Probability
