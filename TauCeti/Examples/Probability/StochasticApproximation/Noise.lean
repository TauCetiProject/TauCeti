/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Order.BigOperators.OneSubOneDivSq
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.Analysis.SpecificLimits.Averaging
import TauCeti.Examples.Probability.StochasticApproximation.HarmonicStep
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Martingale.Difference.Independent

/-!
# Checks of the scalar noise lemma

The noise lemma `TauCeti.ae_tendsto_zero_noise` says that the averaged noise

`W (t + 1) = (1 - α t) W t + α t w t`

tends to `0` almost surely, for martingale-difference noise `w t` with bounded conditional second
moments and steps `α t ≥ 0` with `∑ α t = ∞` and `∑ (α t) ^ 2 < ∞`. This file shows what the two
conditions on the steps are for.

* *Divergent step sums.* Without noise, `W t = W 0 ∏ s < t, (1 - α s)`. For steps in `[0, 1]` and
  `W 0 ≠ 0` this tends to `0` if and only if `∑ α t = ∞` or some step is equal to `1`. For the
  steps `1 / (t + 2) ^ 2` the limit is `W 0 / 2`. For the steps `1 / (t + 1) ^ 2`, whose sum is
  finite too, `W t = 0` from the time `1` on, but only because the first step is `1`.
* *Harmonic steps.* For the steps `1 / (t + 1)`, `t W t = ∑ s < t, w s` whatever `W 0` is (a case
  of `TauCeti.Examples.StochasticApproximation.natCast_smul_sub_eq_neg_smul_sum`), so the noise
  lemma is the strong law of large numbers for martingale differences,
  `TauCeti.ae_tendsto_sum_range_div_of_condExp_eq_zero`.
* *Square-summable steps.* If the noise takes the values `±1`, then `W t → 0` forces `α t → 0`.
  Independent random signs satisfy every condition of the noise lemma on the noise, with
  conditional second moments at most `1`. So for the steps `α t = 1`, which have an infinite sum
  but are not square-summable, the conclusion fails almost surely.

## Main results

* `TauCeti.Examples.StochasticApproximation.tendsto_zero_iff_of_succ_eq_one_sub_mul`: the iteration
  without noise.
* `TauCeti.Examples.StochasticApproximation.tendsto_half_of_succ_eq`: the limit `W 0 / 2` for the
  steps `1 / (t + 2) ^ 2`.
* `TauCeti.Examples.StochasticApproximation.tendsto_step_zero_of_abs_noise_eq_one`: noise with the
  values `±1` needs steps that tend to `0`.
* `TauCeti.Examples.StochasticApproximation.exists_noise_step_one_ae_not_tendsto`: the noise lemma
  fails for the steps `1`.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Mach. Learn. **16**
  (1994), 185–202, Lemma 1.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability Topology

namespace TauCeti.Examples.StochasticApproximation

/-! ### The iteration without noise -/

/-- **The iteration without noise.** For steps that are eventually in `[0, 1]` and a nonzero initial
value, the iteration `W (t + 1) = (1 - α t) W t` tends to `0` if and only if some step is equal to
`1` or the steps are not summable. -/
theorem tendsto_zero_iff_of_succ_eq_one_sub_mul {α W : ℕ → ℝ} (h0 : ∀ᶠ t in atTop, 0 ≤ α t)
    (h1 : ∀ᶠ t in atTop, α t ≤ 1) (hW0 : W 0 ≠ 0) (hW : ∀ t, W (t + 1) = (1 - α t) * W t) :
    Tendsto W atTop (𝓝 0) ↔ (∃ t, α t = 1) ∨ ¬Summable α := by
  have hprodW (t : ℕ) : W t = (∏ s ∈ range t, (1 - α s)) * W 0 := by
    simpa only [prod_const_one, one_mul, zero_add] using
      prod_range_mul_eq_prod_range_mul (a := fun _ ↦ 1) (b := fun s ↦ 1 - α s) (t := W)
        (fun k ↦ by rw [one_mul, hW]) 0 t
  refine ⟨fun h ↦ or_iff_not_imp_right.2 fun hα ↦ ?_, ?_⟩
  · -- For summable steps the partial products converge to the infinite product.
    have hα := not_not.1 hα
    have hmul : Multipliable fun t ↦ 1 - α t := by
      simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hα.neg
    have hprod := h.mul_const (W 0)⁻¹
    rw [zero_mul] at hprod
    exact (tprod_one_sub_eq_zero_iff hα.norm).1 <|
      tendsto_nhds_unique hmul.hasProd.tendsto_prod_nat <| hprod.congr fun t ↦ by
        rw [hprodW t, mul_inv_cancel_right₀ hW0]
  · rintro (⟨T, hT⟩ | hα)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop T] with t ht
      rw [hprodW t, prod_eq_zero (mem_range.2 ht) (by rw [hT, sub_self]), zero_mul]
    · have hprod := (tendsto_prod_range_one_sub_of_not_summable h0 h1 hα).mul_const (W 0)
      rw [zero_mul] at hprod
      exact hprod.congr fun t ↦ (hprodW t).symm

/-- **Steps with a finite sum remember the initial value.** Without noise, the steps
`1 / (t + 2) ^ 2` lead from `W 0` to the limit `W 0 / 2`. -/
theorem tendsto_half_of_succ_eq {W : ℕ → ℝ}
    (hW : ∀ t : ℕ, W (t + 1) = (1 - 1 / ((t : ℝ) + 2) ^ 2) * W t) :
    Tendsto W atTop (𝓝 (W 0 / 2)) := by
  have h (t : ℕ) : W t = W 0 / 2 * (1 + 1 / ((t : ℝ) + 1)) := by
    -- `W t / W 0` is the telescoping product of the factors `1 - 1 / n ^ 2` over `1 < n ≤ t + 1`.
    have hprod := prod_Ioc_one_sub_one_div_sq (K := ℝ) (Nat.le_add_left 1 t)
    rw [prod_Ioc_eq_prod_range, Nat.add_sub_cancel] at hprod
    have hW' := prod_range_mul_eq_prod_range_mul (a := fun _ ↦ 1)
      (b := fun s : ℕ ↦ 1 - 1 / ((1 + 1 + s : ℕ) : ℝ) ^ 2) (t := W)
      (fun k ↦ by rw [one_mul, hW]; push_cast; ring) 0 t
    simp only [prod_const_one, one_mul, zero_add, hprod] at hW'
    rw [hW']
    push_cast
    field_simp
  refine Tendsto.congr (fun t ↦ (h t).symm) ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1 |>.const_mul (W 0 / 2)

/-- For the steps `1 / (t + 1) ^ 2`, whose sum is finite, the iteration without noise is `0` from
the time `1` on, because the first step is `1`. -/
example {W : ℕ → ℝ} (hW : ∀ t : ℕ, W (t + 1) = (1 - 1 / ((t : ℝ) + 1) ^ 2) * W t) :
    (Summable fun t : ℕ ↦ 1 / ((t : ℝ) + 1) ^ 2) ∧ ∀ t, W (t + 1) = 0 := by
  refine ⟨by simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two),
    fun t ↦ ?_⟩
  induction t with
  | zero => simp [hW]
  | succ t ih => rw [hW, ih, mul_zero]

/-! ### Harmonic steps -/

/-- **Harmonic steps average the noise.** For the steps `1 / (t + 1)`, `t W t` is the sum of the
first `t` noise terms, whatever `W 0` is. This is the scalar case of
`TauCeti.Examples.StochasticApproximation.natCast_smul_sub_eq_neg_smul_sum`. -/
example {w W : ℕ → ℝ}
    (hW : ∀ t : ℕ, W (t + 1) = (1 - 1 / ((t : ℝ) + 1)) * W t + 1 / ((t : ℝ) + 1) * w t) (t : ℕ) :
    t * W t = ∑ s ∈ range t, w s := by
  simpa using natCast_smul_sub_eq_neg_smul_sum (Ω := Unit) (x := fun t _ ↦ W t)
    (ξ := fun t _ ↦ -w t) (a := 1) (c := 1) (xstar := 0) (one_mul 1)
    (fun t _ ↦ by rw [hW]; simp only [smul_eq_mul]; ring) t ()

/-! ### Random signs -/

/-- **Noise of size one needs steps that tend to `0`.** If the noise takes the values `±1` and
`W (t + 1) = (1 - α t) W t + α t ε t` tends to `0`, then the steps `α t` tend to `0`. -/
theorem tendsto_step_zero_of_abs_noise_eq_one {α ε W : ℕ → ℝ} (hε : ∀ t, |ε t| = 1)
    (hW : ∀ t, W (t + 1) = (1 - α t) * W t + α t * ε t) (h : Tendsto W atTop (𝓝 0)) :
    Tendsto α atTop (𝓝 0) := by
  -- The increment of `W` is `α t (ε t - W t)`, and the second factor has size at least `1 / 2`.
  have hinc : Tendsto (fun t ↦ 2 * |W (t + 1) - W t|) atTop (𝓝 0) := by
    simpa using (((tendsto_add_atTop_iff_nat 1).2 h).sub h).abs.const_mul 2
  refine squeeze_zero_norm' ?_ hinc
  filter_upwards [h.abs.eventually_le_const (u := 1 / 2) (by norm_num)] with t ht
  have hsub : 1 / 2 ≤ |ε t - W t| := by
    linarith [abs_sub_abs_le_abs_sub (ε t) (W t), hε t]
  rw [hW, show (1 - α t) * W t + α t * ε t - W t = α t * (ε t - W t) by ring, abs_mul,
    Real.norm_eq_abs]
  nlinarith [abs_nonneg (α t)]

/-- **The noise lemma needs square-summable steps.** On the space of real sequences with independent
random signs as coordinates there is noise satisfying the conditions of
`TauCeti.ae_tendsto_zero_noise` on the noise, with conditional second moments at most `1`, for
which the iteration with the steps `1` almost surely does not tend to `0`, from any initial value.
The steps `1` satisfy the conditions on the steps other than square summability. -/
theorem exists_noise_step_one_ae_not_tendsto :
    ∃ (ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)))
      (w : ℕ → (ℕ → ℝ) → ℝ), letI P := Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure
      (∀ t, Measurable[ℱ (t + 1)] (w t)) ∧ (∀ t, MemLp (w t) 2 P) ∧
      (∀ t, P[w t | ℱ t] =ᵐ[P] 0) ∧ (∀ t, P[w t ^ 2 | ℱ t] ≤ᵐ[P] 1) ∧
      ∀ W : ℕ → (ℕ → ℝ) → ℝ, (∀ t ω, W (t + 1) ω = (1 - 1) * W t ω + 1 * w t ω) →
        ∀ᵐ ω ∂P, ¬Tendsto (fun t ↦ W t ω) atTop (𝓝 0) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure
  have hlaw (t : ℕ) : HasLaw (fun ω : ℕ → ℝ ↦ ω t) rademacherMeasure P :=
    (rademacherMeasure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).hasLaw t
  have hind : iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ) ↦ ω t) P :=
    (rademacherMeasure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).iIndepFun
  obtain ⟨ℱ, hℱ, hmean⟩ := hind.exists_filtration_condExp_eq_zero
    (fun t ↦ (measurable_pi_apply t).stronglyMeasurable) fun t ↦ (hlaw t).integral_rademacherMeasure
  refine ⟨ℱ, fun t ω ↦ ω t, fun t ↦ (hℱ t).measurable, fun t ↦ (hlaw t).memLp_rademacherMeasure 2,
    hmean, fun t ↦ ?_, fun W hW ↦ ?_⟩
  · have hone : (fun ω : ℕ → ℝ ↦ ω t) ^ 2 =ᵐ[P] fun _ ↦ 1 :=
      (hlaw t).ae_sq_eq_one_of_rademacherMeasure
    exact ((condExp_congr_ae hone).trans (.of_eq (condExp_const (ℱ.le t) 1))).le
  · filter_upwards [ae_all_iff.2 fun t ↦ (hlaw t).ae_norm_eq_one_of_rademacherMeasure] with ω hω h
    have hα := tendsto_step_zero_of_abs_noise_eq_one (α := fun _ ↦ 1) hω (fun t ↦ hW t ω) h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hα)

end TauCeti.Examples.StochasticApproximation
