/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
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
* `Real.isOpenEmbedding_sigmoid` — the sigmoid is an open embedding of `ℝ` into itself;
* `Real.exists_iteratedDeriv_sigmoid_eq_eval` — every derivative of the sigmoid is a polynomial
  in the sigmoid;
* `TauCeti.lipschitzWith_sigmoid` — `sigmoid` is Lipschitz with constant `1 / 4`;
* `Real.abs_sigmoid_sub_sigmoid_le_tanh` — the sharp modulus of continuity
  `|sigmoid x - sigmoid y| ≤ tanh (|x - y| / 4)`;
* `TauCeti.abs_div_add_sub_div_add_le_tanh` — changing two weights by factors in
  `[exp l, exp u]` moves the proportion of the first by at most `tanh ((u - l) / 4)`, and
  `TauCeti.abs_toReal_div_add_sub_div_add_le_tanh` is the same bound for weights in `ℝ≥0∞`;
* `Real.holderWith_sigmoid`, `Real.exists_abs_iteratedDeriv_sigmoid_le`,
  `Real.memHolder_iteratedDeriv_sigmoid` — `sigmoid` is `1`-Hölder of every exponent `α ≤ 1`, and
  every derivative of the sigmoid is bounded and Hölder continuous of every exponent `α ≤ 1`;
* `Real.hasDerivAt_log_one_add_exp`, `Real.iteratedDeriv_succ_log_one_add_exp` — the derivatives
  of `x ↦ log (1 + exp x)` of positive order are those of the sigmoid.
* `Real.strictConvexOn_log_one_add_exp` — `x ↦ log (1 + exp x)` is strictly convex, since its
  derivative, the sigmoid, is strictly increasing.
* `unitInterval.coe_sigmoid` — the sigmoid into the unit interval is the real sigmoid.
* `unitInterval.sigmoid_log_div_one_sub` — the sigmoid into the unit interval takes the value `r`
  at the logit `log (r / (1 - r))` of a point `r` of the open unit interval.
* `unitInterval.eq_zero_or_eq_one_or_exists_sigmoid_eq` — every point of the unit interval is an
  end of it or a value of the sigmoid.
* `unitInterval.eq_zero_or_eq_one_or_exists_eq_symm_sigmoid` — every point of the unit interval
  other than its end points is the reflection `1 - sigmoid s` of a value of the sigmoid.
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

/-- The sigmoid is an open embedding of `ℝ` into itself, onto the open unit interval. -/
theorem isOpenEmbedding_sigmoid : Topology.IsOpenEmbedding sigmoid :=
  ⟨Topology.IsEmbedding.subtypeVal.comp Topology.isEmbedding_sigmoid,
    range_sigmoid ▸ isOpen_Ioo⟩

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

end TauCeti

namespace Real

/-- **The sigmoid under a change of argument.** `|sigmoid x - sigmoid y| ≤ tanh (|x - y| / 4)`,
with equality when `x + y = 0`. Since `tanh t ≤ t` for `t ≥ 0`, this sharpens the Lipschitz
bound `TauCeti.lipschitzWith_sigmoid`. -/
theorem abs_sigmoid_sub_sigmoid_le_tanh (x y : ℝ) :
    |Real.sigmoid x - Real.sigmoid y| ≤ Real.tanh (|x - y| / 4) := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.sigmoid_le hxy)), abs_of_nonneg (sub_nonneg.2 hxy)]
  -- With `a = exp (-x)` and `s = exp ((x - y) / 4)`, `exp (-y) = a s ^ 4` and
  -- `tanh ((x - y) / 4) = (s ^ 2 - 1) / (s ^ 2 + 1)`.
  have ha : 0 < Real.exp (-x) := Real.exp_pos _
  have hs : 1 ≤ Real.exp ((x - y) / 4) := Real.one_le_exp (by linarith)
  have hy : Real.exp (-y) = Real.exp (-x) * Real.exp ((x - y) / 4) ^ 4 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have ht : Real.tanh ((x - y) / 4) =
      (Real.exp ((x - y) / 4) ^ 2 - 1) / (Real.exp ((x - y) / 4) ^ 2 + 1) := by
    rw [← Real.exp_natCast_mul, ← Real.tanh_half]
    congr 1
    push_cast
    ring
  rw [Real.sigmoid_def, Real.sigmoid_def, hy, ht]
  generalize Real.exp (-x) = a at ha ⊢
  generalize Real.exp ((x - y) / 4) = s at hs ⊢
  rw [inv_sub_inv (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  -- The difference of the two sides is `(s ^ 2 - 1) (a s ^ 2 - 1) ^ 2 ≥ 0`.
  have h1 : 0 ≤ s ^ 2 - 1 := by nlinarith
  nlinarith [mul_nonneg h1 (sq_nonneg (a * s ^ 2 - 1))]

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

/-- The function `x ↦ log (1 + exp x)` is strictly convex on `ℝ`: its derivative, the sigmoid, is
strictly increasing. -/
theorem strictConvexOn_log_one_add_exp : StrictConvexOn ℝ Set.univ fun x => log (1 + exp x) :=
  StrictMono.strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.2 fun x => (hasDerivAt_log_one_add_exp x).continuousAt)
    (deriv_log_one_add_exp ▸ sigmoid_strictMono)

end Real

namespace TauCeti

open Real

/-- **Proportions of two weights under a bounded change.** Let weights `a` and `b` with positive
sum be changed into `c` and `d` by factors in `[exp l, exp u]`. Then the proportion of the first
weight changes by at most `tanh ((u - l) / 4)`:
`|c / (c + d) - a / (a + b)| ≤ tanh ((u - l) / 4)`. For positive weights the proportion
`a / (a + b)` is the sigmoid of the log-odds `log a - log b`, which the change moves by at most
`u - l`. -/
theorem abs_div_add_sub_div_add_le_tanh {a b c d l u : ℝ} (hab : 0 < a + b)
    (hc : exp l * a ≤ c ∧ c ≤ exp u * a) (hd : exp l * b ≤ d ∧ d ≤ exp u * b) :
    |c / (c + d) - a / (a + b)| ≤ tanh ((u - l) / 4) := by
  have hlu : l ≤ u := by
    by_contra h
    have := exp_lt_exp.2 (lt_of_not_ge h)
    nlinarith [mul_pos (sub_pos.2 this) hab, hc.1.trans hc.2, hd.1.trans hd.2]
  rcases hlu.eq_or_lt with rfl | hlu
  · -- Equal factors leave the proportion unchanged.
    obtain rfl : c = exp l * a := le_antisymm hc.2 hc.1
    obtain rfl : d = exp l * b := le_antisymm hd.2 hd.1
    rw [← mul_add, mul_div_mul_left _ _ (exp_pos l).ne']
    simp
  have h₀ : 0 ≤ tanh ((u - l) / 4) := tanh_nonneg_iff.2 (by linarith)
  -- A change by factors in `[exp l, exp u]` with `l < u` forces nonnegative weights.
  have hnonneg {x y : ℝ} (hxy : exp l * x ≤ y ∧ y ≤ exp u * x) : 0 ≤ x := by
    by_contra hx
    nlinarith [mul_pos (sub_pos.2 (exp_lt_exp.2 hlu)) (neg_pos.2 (lt_of_not_ge hx)),
      hxy.1.trans hxy.2]
  have ha := hnonneg hc
  have hb := hnonneg hd
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : c = 0 := le_antisymm (by simpa using hc.2) (by simpa using hc.1)
    simpa using h₀
  have hc' : 0 < c := (mul_pos (exp_pos l) ha').trans_le hc.1
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : d = 0 := le_antisymm (by simpa using hd.2) (by simpa using hd.1)
    simpa [hc'.ne', ha'.ne'] using h₀
  have hd' : 0 < d := (mul_pos (exp_pos l) hb').trans_le hd.1
  -- Each proportion is the sigmoid of a log-odds.
  have hσ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x / (x + y) = sigmoid (log x - log y) := by
    rw [← log_div hx.ne' hy.ne', sigmoid_log (div_pos hx hy)]
    field_simp
    ring
  -- The change of each log weight lies in `[l, u]`.
  have hlog {x y : ℝ} (hx : 0 < x) (hy : exp l * x ≤ y ∧ y ≤ exp u * x) :
      l ≤ log y - log x ∧ log y - log x ≤ u := by
    have hy' : 0 < y := (mul_pos (exp_pos l) hx).trans_le hy.1
    rw [← log_div hy'.ne' hx.ne', le_log_iff_exp_le (div_pos hy' hx),
      log_le_iff_le_exp (div_pos hy' hx), le_div_iff₀ hx, div_le_iff₀ hx]
    exact hy
  rw [hσ hc' hd', hσ ha' hb']
  refine (abs_sigmoid_sub_sigmoid_le_tanh _ _).trans (tanh_strictMono.monotone ?_)
  have h₁ := hlog ha' hc
  have h₂ := hlog hb' hd
  refine div_le_div_of_nonneg_right ((abs_le.2 ⟨?_, ?_⟩)) (by norm_num) <;> linarith

open scoped ENNReal in
/-- The comparison `TauCeti.abs_div_add_sub_div_add_le_tanh` for weights in `ℝ≥0∞`, where a zero or
infinite total weight makes both proportions `0`. -/
theorem abs_toReal_div_add_sub_div_add_le_tanh {a b c d : ℝ≥0∞} {l u : ℝ} (hlu : l ≤ u)
    (hc : ENNReal.ofReal (exp l) * a ≤ c ∧ c ≤ ENNReal.ofReal (exp u) * a)
    (hd : ENNReal.ofReal (exp l) * b ≤ d ∧ d ≤ ENNReal.ofReal (exp u) * b) :
    |(c / (c + d)).toReal - (a / (a + b)).toReal| ≤ tanh ((u - l) / 4) := by
  have h₀ : 0 ≤ tanh ((u - l) / 4) := tanh_nonneg_iff.2 (by linarith)
  have hl : ENNReal.ofReal (exp l) ≠ 0 := (ENNReal.ofReal_pos.2 (exp_pos l)).ne'
  -- A degenerate total weight `a + b` is one of `c + d`, and both proportions vanish.
  rcases eq_or_ne (a + b) 0 with hab | hab
  · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 hab
    obtain rfl : c = 0 := nonpos_iff_eq_zero.1 (by simpa using hc.2)
    simpa using h₀
  rcases eq_or_ne (a + b) ∞ with habt | habt
  · have hcd : c + d = ∞ := by
      rcases ENNReal.add_eq_top.1 habt with rfl | rfl
      · exact ENNReal.add_eq_top.2 (.inl (top_le_iff.1 (by simpa [hl] using hc.1)))
      · exact ENNReal.add_eq_top.2 (.inr (top_le_iff.1 (by simpa [hl] using hd.1)))
    simpa [hcd, habt] using h₀
  -- Otherwise all four weights are finite, and the real comparison applies.
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.1 habt
  have hreal {x y : ℝ≥0∞} (hy : y ≠ ∞)
      (hxy : ENNReal.ofReal (exp l) * y ≤ x ∧ x ≤ ENNReal.ofReal (exp u) * y) :
      x ≠ ∞ ∧ exp l * y.toReal ≤ x.toReal ∧ x.toReal ≤ exp u * y.toReal := by
    have hx : x ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) hxy.2
    refine ⟨hx, ?_, ?_⟩
    · simpa [ENNReal.toReal_mul, (exp_pos _).le] using ENNReal.toReal_mono hx hxy.1
    · simpa [ENNReal.toReal_mul, (exp_pos _).le] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) hxy.2
  obtain ⟨hct, hc'⟩ := hreal ha hc
  obtain ⟨hdt, hd'⟩ := hreal hb hd
  rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_add hct hdt,
    ENNReal.toReal_add ha hb]
  refine abs_div_add_sub_div_add_le_tanh ?_ hc' hd'
  rw [← ENNReal.toReal_add ha hb]
  exact ENNReal.toReal_pos hab habt

end TauCeti

namespace unitInterval

/-- The sigmoid into the unit interval is the real sigmoid. -/
@[simp]
theorem coe_sigmoid (x : ℝ) : (sigmoid x : ℝ) = Real.sigmoid x :=
  rfl

/-- The logit `log (r / (1 - r))` of a point `r` of the open unit interval is the height at which
the sigmoid into the unit interval takes the value `r`. -/
theorem sigmoid_log_div_one_sub {r : unitInterval} (h0 : 0 < (r : ℝ)) (h1 : (r : ℝ) < 1) :
    sigmoid (Real.log (r / (1 - r))) = r :=
  Subtype.ext <| by rw [coe_sigmoid, Real.sigmoid_log_div_one_sub h0 h1]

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
