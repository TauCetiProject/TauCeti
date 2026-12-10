/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Log.SumExp
import TauCeti.Topology.MetricSpace.Holder

/-!
# The logit function inverts the sigmoid; derivatives of the sigmoid

Mathlib's `Real.sigmoid` maps `ℝ` increasingly onto `Set.Ioo 0 1`. Its inverse on that interval is
the logit `u ↦ log (u / (1 - u))`. This file records the facts about the pair that are used to
transport the uniform law on the unit interval along the logit: the logit is a two-sided inverse
of the sigmoid, and the logit of a level lies below a point exactly when the level lies below the
sigmoid of that point. It also writes the derivative `σ (1 - σ)` of the sigmoid in terms of the
exponential.

The sigmoid is also the derivative of `x ↦ log (1 + exp x)`, the logarithm of the weight
`1 + exp x`. Since `sigmoid' = sigmoid (1 - sigmoid)`, every derivative of the sigmoid is a
polynomial in the sigmoid, hence bounded, and so Hölder continuous of every exponent `α ≤ 1`.
Thus the logarithm of `1 + exp x` has bounded, Hölder continuous derivatives of every positive
order, although it is itself unbounded. This is the hypothesis under which a parabolic equation
for a function growing like `1 + exp x` can be conjugated by that weight into one with bounded
coefficients, as for option prices of linear growth in the spot `exp x`.

## Main results

* `Real.sigmoid_log` — `sigmoid (log s) = s / (1 + s)` for `0 < s`;
* `Real.sigmoid_log_div_one_sub` — `sigmoid (log (u / (1 - u))) = u` for `0 < u < 1`;
* `Real.log_sigmoid_div_one_sub` — `log (sigmoid x / (1 - sigmoid x)) = x`;
* `Real.log_div_one_sub_le_iff` — `log (u / (1 - u)) ≤ y ↔ u ≤ sigmoid y` for `0 < u < 1`;
* `Real.strictMonoOn_log_div_one_sub` — the logit is strictly increasing on the open unit
  interval;
* `Real.measurable_logit_affine` — affine transformations of the logit are measurable;
* `Real.continuousOn_log_div_one_sub`, `Real.tendsto_log_div_one_sub_nhdsGT_zero`,
  `Real.tendsto_log_div_one_sub_nhdsLT_one` — the logit is continuous on the open unit interval
  and tends to `-∞` and `+∞` at its two ends, so a curve `ℝ → X` with limits at `±∞`, read along
  it, extends to a path on the closed unit interval;
* `Real.sigmoid_mul_one_sub_sigmoid` — the derivative of the sigmoid is
  `sigmoid y * (1 - sigmoid y) = exp (-y) / (1 + exp (-y)) ^ 2`;
* `Real.exists_iteratedDeriv_sigmoid_eq_eval` — every derivative of the sigmoid is a polynomial
  in the sigmoid;
* `TauCeti.lipschitzWith_sigmoid` — `sigmoid` is Lipschitz with constant `1 / 4`;
* `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le` — finite Boltzmann event probabilities change
  by at most one quarter of the width of the changes in their log weights;
* `Real.holderWith_sigmoid`, `Real.exists_abs_iteratedDeriv_sigmoid_le`,
  `Real.memHolder_iteratedDeriv_sigmoid` — `sigmoid` is `1`-Hölder of every exponent `α ≤ 1`, and
  every derivative of the sigmoid is bounded and Hölder continuous of every exponent `α ≤ 1`;
* `Real.hasDerivAt_log_one_add_exp`, `Real.iteratedDeriv_succ_log_one_add_exp` — the derivatives
  of `x ↦ log (1 + exp x)` of positive order are those of the sigmoid.
* `unitInterval.coe_sigmoid` — the sigmoid into the unit interval is the real sigmoid.
* `unitInterval.eq_zero_or_eq_one_or_exists_sigmoid_eq` — every point of the unit interval is an
  end of it or a value of the sigmoid.
* `unitInterval.eq_zero_or_eq_one_or_exists_eq_symm_sigmoid` — every point of the unit interval
  other than its end points is the reflection `1 - sigmoid s` of a value of the sigmoid.

## Implementation notes

For a nonempty event with nonempty complement, its Boltzmann probability is the sigmoid of
its log-odds. Log-sum-exp stability and the sigmoid's Lipschitz bound therefore control changes
of these probabilities. The empty and full events are handled directly.
-/

public section

namespace Real

/-- Evaluating `sigmoid` at `log s` for `0 < s` yields `s / (1 + s)`. -/
theorem sigmoid_log {s : ℝ} (hs : 0 < s) : sigmoid (log s) = s / (1 + s) := by
  rw [sigmoid_def, exp_neg, exp_log hs]
  field_simp
  ring

/-- The logit `u ↦ log (u / (1 - u))` is a right inverse of the sigmoid on the open unit
interval. -/
@[simp]
theorem sigmoid_log_div_one_sub {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    sigmoid (log (u / (1 - u))) = u := by
  rw [sigmoid_def, exp_neg, exp_log (div_pos h0 (sub_pos.2 h1))]
  field

/-- The logit is a left inverse of the sigmoid. -/
@[simp]
theorem log_sigmoid_div_one_sub (x : ℝ) :
    log (sigmoid x / (1 - sigmoid x)) = x :=
  sigmoid_injective <| sigmoid_log_div_one_sub (sigmoid_pos x) (sigmoid_lt_one x)

/-- On the open unit interval, the logit of `u` lies below `y` exactly when `u` lies below the
sigmoid of `y`. -/
theorem log_div_one_sub_le_iff {u y : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    log (u / (1 - u)) ≤ y ↔ u ≤ sigmoid y := by
  rw [← sigmoid_le_iff, sigmoid_log_div_one_sub h0 h1]

/-- The logit `u ↦ log (u / (1 - u))` is strictly increasing on the open unit interval, being the
inverse of the sigmoid there. -/
theorem strictMonoOn_log_div_one_sub :
    StrictMonoOn (fun u : ℝ ↦ log (u / (1 - u))) (Set.Ioo 0 1) := fun u hu v hv huv ↦ by
  refine log_lt_log (div_pos hu.1 (sub_pos.2 hu.2)) ?_
  rw [div_lt_div_iff₀ (sub_pos.2 hu.2) (sub_pos.2 hv.2)]
  linarith

/-- An affine transformation of the logit is measurable. -/
@[fun_prop]
theorem measurable_logit_affine (m s : ℝ) :
    Measurable fun u : ℝ => m + s * log (u / (1 - u)) := by
  fun_prop

open Filter Set Topology in
/-- The logit `u ↦ log (u / (1 - u))` is continuous on the open unit interval. -/
theorem continuousOn_log_div_one_sub :
    ContinuousOn (fun u : ℝ ↦ log (u / (1 - u))) (Ioo 0 1) :=
  ((continuousOn_id (s := Ioo (0 : ℝ) 1)).div (continuousOn_const.sub continuousOn_id) fun _ hu ↦
    (sub_pos.2 hu.2).ne').log fun _ hu ↦ (div_pos hu.1 (sub_pos.2 hu.2)).ne'

open Filter Set Topology in
/-- The logit `u ↦ log (u / (1 - u))` tends to `-∞` at the left end of the unit interval. -/
theorem tendsto_log_div_one_sub_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ log (u / (1 - u))) (𝓝[>] 0) atBot := by
  have h : Tendsto (fun u : ℝ ↦ u / (1 - u)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : ContinuousAt (fun u : ℝ ↦ u / (1 - u)) 0 := by fun_prop (disch := norm_num)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu using div_pos hu.1 (sub_pos.2 hu.2)
  exact tendsto_log_nhdsGT_zero.comp h

open Filter Set Topology in
/-- The logit `u ↦ log (u / (1 - u))` tends to `+∞` at the right end of the unit interval. -/
theorem tendsto_log_div_one_sub_nhdsLT_one :
    Tendsto (fun u : ℝ ↦ log (u / (1 - u))) (𝓝[<] 1) atTop := by
  have h₁ : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 1) (𝓝 0) := by
        simpa using (continuous_sub_left (1 : ℝ)).tendsto 1
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 hu
  have h₂ : Tendsto (fun u : ℝ ↦ u / (1 - u)) (𝓝[<] 1) atTop :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pos_mul_atTop one_pos
      (tendsto_inv_nhdsGT_zero.comp h₁)
  exact tendsto_log_atTop.comp h₂

/-- The derivative `sigmoid y * (1 - sigmoid y)` of the sigmoid, written through the
exponential. -/
theorem sigmoid_mul_one_sub_sigmoid (y : ℝ) :
    sigmoid y * (1 - sigmoid y) = exp (-y) / (1 + exp (-y)) ^ 2 := by
  rw [← sigmoid_neg, ← sigmoid_mul_rexp_neg, sigmoid_def]
  field

end Real

namespace TauCeti

open Real

/-- The sigmoid is Lipschitz with constant `1 / 4`, the maximum of its derivative
`sigmoid (1 - sigmoid)`, attained at `0`. -/
theorem lipschitzWith_sigmoid : LipschitzWith 4⁻¹ sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x => ?_
  have hnonneg := mul_nonneg (sigmoid_nonneg x) (sub_nonneg.2 (sigmoid_le_one x))
  simp only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_sigmoid,
    abs_of_nonneg hnonneg, NNReal.coe_inv, NNReal.coe_ofNat]
  nlinarith [sq_nonneg (2 * sigmoid x - 1)]

/-- **Boltzmann probabilities under a change of energies.** If the changes `f s - g s` of
log weights lie in `[l, u]`, the normalized exponential probabilities of every event differ
by at most `(u - l) / 4`. In particular a symmetric bound `δ` gives `δ / 2`, while a common
shift has no effect on the probabilities. -/
theorem abs_sum_exp_div_sub_sum_exp_div_le {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℝ}
    {l u : ℝ} (h : ∀ s, l ≤ f s - g s ∧ f s - g s ≤ u) (A : Finset ι) :
    |(∑ s ∈ A, Real.exp (f s)) / ∑ s, Real.exp (f s) -
        (∑ s ∈ A, Real.exp (g s)) / ∑ s, Real.exp (g s)| ≤ (u - l) / 4 := by
  classical
  have hlu : l ≤ u := (h (Classical.arbitrary ι)).1.trans (h (Classical.arbitrary ι)).2
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa using (by linarith : (0 : ℝ) ≤ (u - l) / 4)
  rcases Aᶜ.eq_empty_or_nonempty with hAc | hAc
  · rw [(Finset.compl_eq_empty_iff A).1 hAc,
      div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne',
      div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne']
    simpa using (by linarith : (0 : ℝ) ≤ (u - l) / 4)
  -- The Boltzmann probability of `A` is the sigmoid of the log-odds of `A`.
  have hσ (F : ι → ℝ) : (∑ s ∈ A, Real.exp (F s)) / ∑ s, Real.exp (F s) =
      Real.sigmoid (Real.log (∑ s ∈ A, Real.exp (F s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (F s))) := by
    have hX := Finset.sum_pos (fun s _ ↦ Real.exp_pos (F s)) hA
    have hY := Finset.sum_pos (fun s _ ↦ Real.exp_pos (F s)) hAc
    rw [← Real.log_div hX.ne' hY.ne', Real.sigmoid_log (div_pos hX hY),
      ← Finset.sum_add_sum_compl A]
    field_simp
    ring
  rw [hσ f, hσ g]
  have hL := TauCeti.lipschitzWith_sigmoid.dist_le_mul
    (Real.log (∑ s ∈ A, Real.exp (f s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (f s)))
    (Real.log (∑ s ∈ A, Real.exp (g s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (g s)))
  simp only [Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat] at hL
  refine hL.trans ?_
  have h₁ := A.log_sum_exp_sub_log_sum_exp_mem_Icc hA (fun s _ ↦ h s)
  have h₂ := Aᶜ.log_sum_exp_sub_log_sum_exp_mem_Icc hAc (fun s _ ↦ h s)
  have hdiff : |(Real.log (∑ s ∈ A, Real.exp (f s)) - Real.log (∑ s ∈ A, Real.exp (g s))) -
      (Real.log (∑ s ∈ Aᶜ, Real.exp (f s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (g s)))| ≤ u - l := by
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rw [sub_sub_sub_comm]
  calc
    _ ≤ 4⁻¹ * (u - l) := mul_le_mul_of_nonneg_left hdiff (by norm_num)
    _ = _ := by ring

end TauCeti

namespace Real

/-- The sigmoid is `α`-Hölder with constant `1` for every exponent `α ≤ 1`. -/
theorem holderWith_sigmoid {α : NNReal} (hα : α ≤ 1) : HolderWith 1 α sigmoid := by
  have hL : LipschitzWith 1 sigmoid :=
    TauCeti.lipschitzWith_sigmoid.weaken (inv_le_one_of_one_le₀ (by norm_num))
  have h₀ : HolderWith 1 0 sigmoid :=
    holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
      rw [NNReal.coe_zero, rpow_zero, NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      exact ⟨by linarith [sigmoid_nonneg x, sigmoid_le_one y],
        by linarith [sigmoid_le_one x, sigmoid_nonneg y]⟩
  simpa using h₀.of_le_of_le hL.holderWith zero_le hα

/-! ### Derivatives of every order -/

open _root_.Polynomial in
/-- Every derivative of the sigmoid is a polynomial in the sigmoid. -/
theorem exists_iteratedDeriv_sigmoid_eq_eval (n : ℕ) :
    ∃ p : ℝ[X], ∀ x, iteratedDeriv n sigmoid x = p.eval (sigmoid x) := by
  induction n with
  | zero => exact ⟨X, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨derivative p * (X * (1 - X)), fun x => ?_⟩
    rw [iteratedDeriv_succ, funext hp]
    exact ((p.hasDerivAt (sigmoid x)).comp x (hasDerivAt_sigmoid x)).deriv.trans (by simp)

/-- Every derivative of the sigmoid is bounded. -/
theorem exists_abs_iteratedDeriv_sigmoid_le (n : ℕ) :
    ∃ C, ∀ x, |iteratedDeriv n sigmoid x| ≤ C := by
  obtain ⟨p, hp⟩ := exists_iteratedDeriv_sigmoid_eq_eval n
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.differentiable.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  exact ⟨C, fun x => by
    simpa [hp, Real.norm_eq_abs] using hC (sigmoid x) ⟨sigmoid_nonneg x, sigmoid_le_one x⟩⟩

/-- Every derivative of the sigmoid is Hölder continuous of every exponent `α ≤ 1`. -/
theorem memHolder_iteratedDeriv_sigmoid (n : ℕ) {α : NNReal} (hα : α ≤ 1) :
    MemHolder α (iteratedDeriv n sigmoid) := by
  obtain ⟨C₀, hC₀⟩ := exists_abs_iteratedDeriv_sigmoid_le n
  obtain ⟨C₁, hC₁⟩ := exists_abs_iteratedDeriv_sigmoid_le (n + 1)
  have hL : LipschitzWith C₁.toNNReal (iteratedDeriv n sigmoid) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (contDiff_sigmoid.differentiable_iteratedDeriv n (WithTop.coe_lt_top _)) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, ← iteratedDeriv_succ]
    exact (hC₁ x).trans (Real.le_coe_toNNReal C₁)
  refine ⟨_, holderOnWith_univ.1 (hL.lipschitzOnWith.holderOnWith_of_norm_le
    (M := C₀.toNNReal) (fun x _ => ?_) hα)⟩
  rw [Real.norm_eq_abs]
  exact (hC₀ x).trans (Real.le_coe_toNNReal C₀)

/-- The sigmoid is the derivative of `x ↦ log (1 + exp x)`. -/
theorem hasDerivAt_log_one_add_exp (x : ℝ) :
    HasDerivAt (fun x => log (1 + exp x)) (sigmoid x) x := by
  convert ((hasDerivAt_exp x).const_add 1).log (by positivity) using 1
  rw [sigmoid_def, exp_neg]
  field

/-- The sigmoid is the derivative of `x ↦ log (1 + exp x)`. -/
theorem deriv_log_one_add_exp : deriv (fun x => log (1 + exp x)) = sigmoid :=
  funext fun x => (hasDerivAt_log_one_add_exp x).deriv

/-- The derivatives of positive order of `x ↦ log (1 + exp x)` are the derivatives of the
sigmoid. In particular they are bounded and Hölder continuous
(`Real.exists_abs_iteratedDeriv_sigmoid_le`, `Real.memHolder_iteratedDeriv_sigmoid`). -/
theorem iteratedDeriv_succ_log_one_add_exp (n : ℕ) :
    iteratedDeriv (n + 1) (fun x => log (1 + exp x)) = iteratedDeriv n sigmoid := by
  rw [iteratedDeriv_succ', deriv_log_one_add_exp]

end Real

namespace unitInterval

/-- The sigmoid into the unit interval is the real sigmoid. -/
@[simp]
theorem coe_sigmoid (x : ℝ) : (sigmoid x : ℝ) = Real.sigmoid x :=
  rfl

/-- Every point of the unit interval is one of its two ends or a value of the sigmoid. -/
theorem eq_zero_or_eq_one_or_exists_sigmoid_eq (s : unitInterval) :
    s = 0 ∨ s = 1 ∨ ∃ t, sigmoid t = s := by
  rw [← Set.mem_range, range_sigmoid]
  exact Set.eq_endpoints_or_mem_Ioo_of_mem_Icc ⟨nonneg', le_one'⟩

/-- A point of the unit interval is an end point or the reflection `1 - sigmoid s` of the value of
the sigmoid at some real `s`. -/
theorem eq_zero_or_eq_one_or_exists_eq_symm_sigmoid (τ : I) :
    τ = 0 ∨ τ = 1 ∨ ∃ s, τ = σ (sigmoid s) := by
  rcases eq_or_ne τ 0 with rfl | h₀
  · exact .inl rfl
  rcases eq_or_ne τ 1 with rfl | h₁
  · exact .inr (.inl rfl)
  have hmem : σ τ ∈ Set.range sigmoid := by
    rw [range_sigmoid]
    exact ⟨unitInterval.pos_iff_ne_zero.2 (mt symm_eq_zero.1 h₁),
      unitInterval.lt_one_iff_ne_one.2 (mt symm_eq_one.1 h₀)⟩
  obtain ⟨s, hs⟩ := hmem
  exact .inr (.inr ⟨s, by rw [hs, symm_symm]⟩)

end unitInterval
