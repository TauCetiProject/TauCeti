/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Freedman's inequality

Let `Y (k + 1)` be martingale differences for a filtration `ℱ`, square integrable and bounded
above by `b`, and let `M_n = ∑_{k < n} Y (k + 1)` and `⟨M⟩_n = ∑_{k < n} E[Y (k + 1)² | ℱ k]` be
their sum and its predictable quadratic variation. Freedman's inequality, in the form of
Bercu–Delyon–Rio, bounds the probability that `M_n` is large while `⟨M⟩_n` is small:
`P(M_n ≥ x, ⟨M⟩_n ≤ y) ≤ exp (-x ^ 2 / (2 * (y + b * x / 3)))` for `x ≥ 0`. It is the martingale
form of Bernstein's inequality (`ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_ae_le`),
with the conditional variances in place of the variances.

## Main results

* `TauCeti.Probability.condExp_exp_mul_le_exp_of_ae_le`: the conditional Bernstein bound
  `E[exp (t X) | m] ≤ exp (t ^ 2 / (2 * (1 - t * b / 3)) * E[X ^ 2 | m])` for `X ≤ b` with
  `E[X | m] = 0`, `0 ≤ t` and `t * b < 3`;
* `TauCeti.Probability.integral_exp_mul_sum_sub_le_one`: for such `t`,
  `E exp (t M_n - t ^ 2 / (2 * (1 - t * b / 3)) * ⟨M⟩_n) ≤ 1`;
* `TauCeti.Probability.freedman`: **Freedman's inequality**.

The conditional exponential bound with the predictable quadratic variation follows the route of
B. Braams, `lean-MSBT` (<https://github.com/bjbraams/lean-MSBT>), file
`MSBT/ConfidenceSequencesAndTestMartingales/MartingaleBounds.lean`
(`condExp_exp_mul_le_exp_bennett`), here with Bernstein's quadratic majorant of the exponential in
place of Bennett's.

## References

* D. A. Freedman, *On tail probabilities for martingales*, Ann. Probab. 3 (1975), 100–118.
* B. Bercu, B. Delyon and E. Rio, *Concentration Inequalities for Sums and Martingales*,
  SpringerBriefs in Mathematics (2015), Theorem 3.10, (3.31).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Finset Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Conditional Bernstein bound.** If `X` is square integrable, `E[X | m] = 0` and `X ≤ b`
almost surely, then for `0 ≤ t` with `t * b < 3`,
`E[exp (t X) | m] ≤ exp (t ^ 2 / (2 * (1 - t * b / 3)) * E[X ^ 2 | m])` almost surely. No
finiteness of `μ` is assumed: unless `μ` is finite, `exp (t X)` is not integrable and the left
side is `0`. -/
theorem condExp_exp_mul_le_exp_of_ae_le {m : MeasurableSpace Ω} {X : Ω → ℝ} {b t : ℝ}
    (hX : MemLp X 2 μ) (hmean : μ[X | m] =ᵐ[μ] 0) (hb : ∀ᵐ ω ∂μ, X ω ≤ b) (ht : 0 ≤ t)
    (htb : t * b < 3) :
    μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ]
      fun ω ↦ exp (t ^ 2 / (2 * (1 - t * b / 3)) * μ[fun ω' ↦ X ω' ^ 2 | m] ω) := by
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  -- Unless `m ≤ mΩ` and `exp (t X)` is integrable, the left side is `0`.
  by_cases hm : m ≤ mΩ; swap
  · rw [condExp_of_not_le hm]; exact .of_forall fun ω ↦ (exp_pos _).le
  by_cases hexp : Integrable (fun ω ↦ exp (t * X ω)) μ; swap
  · rw [condExp_of_not_integrable hexp]; exact .of_forall fun ω ↦ (exp_pos _).le
  -- Then `1 ≤ exp t * exp (t X) + X ^ 2` is integrable, so `μ` is finite.
  have : IsFiniteMeasure μ := by
    refine (integrable_const_iff.1 (((hexp.const_mul (exp t)).add hX2).mono'
      (aestronglyMeasurable_const (b := (1 : ℝ))) (.of_forall fun ω ↦ ?_))).resolve_left
      one_ne_zero
    rw [norm_one, Pi.add_apply, ← exp_add]
    rcases le_or_gt (-1) (X ω) with h | h
    · linarith [one_le_exp (show 0 ≤ t + t * X ω by nlinarith), sq_nonneg (X ω)]
    · nlinarith [exp_pos (t + t * X ω)]
  have hXi : Integrable X μ := hX.integrable one_le_two
  rcases eq_zero_or_neZero μ with rfl | _
  · simp [EventuallyLE]
  have hb0 : 0 ≤ b := by
    have h := integral_mono_ae hXi (integrable_const b) hb
    rw [← integral_condExp hm, integral_congr_ae hmean, integral_const, smul_eq_mul] at h
    simpa using h
  set k : ℝ := t ^ 2 / (2 * (1 - t * b / 3))
  -- Pointwise, `exp (t X) ≤ 1 + t X + k X²` by `Real.exp_le_one_add_add_sq_div_of_le`.
  have hpt : ∀ᵐ ω ∂μ, exp (t * X ω) ≤ 1 + t * X ω + k * X ω ^ 2 := by
    filter_upwards [hb] with ω hω
    have := exp_le_one_add_add_sq_div_of_le (mul_le_mul_of_nonneg_left hω ht)
      (mul_nonneg ht hb0) htb
    convert this using 2
    ring
  have hint₁ : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const 1).add (hXi.const_mul t)
  have hint : Integrable (fun ω ↦ 1 + t * X ω + k * X ω ^ 2) μ := hint₁.add (hX2.const_mul k)
  have h1 := condExp_mono (m := m) hexp hint hpt
  have h2 := condExp_add hint₁ (hX2.const_mul k) m
  have h3 := condExp_add (integrable_const (1 : ℝ)) (hXi.const_mul t) m
  have h4 := condExp_smul (μ := μ) t X m
  have h5 := condExp_smul (μ := μ) k (fun ω ↦ X ω ^ 2) m
  rw [condExp_const hm] at h3
  filter_upwards [h1, h2, h3, h4, h5, hmean] with ω h1 h2 h3 h4 h5 h6
  -- The conditional expectation of the majorant is `1 + t E[X | m] + k E[X² | m]`.
  have h4' : μ[fun ω ↦ t * X ω | m] ω = t * μ[X | m] ω := h4
  have h5' : μ[fun ω ↦ k * X ω ^ 2 | m] ω = k * μ[fun ω' ↦ X ω' ^ 2 | m] ω := h5
  have h3' : μ[fun ω ↦ 1 + t * X ω | m] ω = 1 + t * μ[X | m] ω :=
    h3.trans (by rw [Pi.add_apply, h4'])
  refine h1.trans ((le_of_eq (h2.trans ?_)).trans (add_one_le_exp _))
  rw [Pi.add_apply, h3', h5', h6, Pi.zero_apply, mul_zero, add_zero, add_comm]

variable {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}

/-- The predictable quadratic variation `∑_{k < n} E[Y (k + 1)² | ℱ k]` is `ℱ j`-measurable for
`n ≤ j + 1`. -/
private theorem stronglyMeasurable_sum_condExp {n j : ℕ} (hnj : n ≤ j + 1) :
    StronglyMeasurable[ℱ j] fun ω ↦ ∑ k ∈ range n, μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω :=
  Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
    stronglyMeasurable_condExp.mono (ℱ.mono (by simp at hk; omega))

/-- The sum `∑_{k < n} Y (k + 1)` of a strongly adapted sequence is `ℱ n`-measurable. -/
private theorem stronglyMeasurable_sum_range (hY : StronglyAdapted ℱ Y) (n : ℕ) :
    StronglyMeasurable[ℱ n] fun ω ↦ ∑ k ∈ range n, Y (k + 1) ω :=
  Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ (hY (k + 1)).mono (ℱ.mono (by simp at hk; omega))

/-- The exponential supermartingale of Freedman's inequality is integrable. -/
private theorem integrable_exp_mul_sum_sub [IsFiniteMeasure μ]
    (hY : ∀ k, AEStronglyMeasurable (Y (k + 1)) μ) {b : ℝ} (hle : ∀ k, ∀ᵐ ω ∂μ, Y (k + 1) ω ≤ b)
    {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (n : ℕ) :
    Integrable (fun ω ↦ exp (t * ∑ k ∈ range n, Y (k + 1) ω -
      c * ∑ k ∈ range n, μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω)) μ := by
  have hV := stronglyMeasurable_sum_condExp (μ := μ) (Y := Y) (ℱ := ℱ) (Nat.le_succ n)
  refine integrable_exp_of_ae_le_add (g := fun _ ↦ 0)
    (((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hY k).aemeasurable).const_mul t).sub
      ((hV.mono (ℱ.le n)).measurable.aemeasurable.const_mul c))
    (integrable_const _) (t * (n * b)) ?_
  have hV0 : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω :=
    ae_all_iff.2 fun k ↦ condExp_nonneg (.of_forall fun ω ↦ sq_nonneg _)
  filter_upwards [ae_all_iff.2 hle, hV0] with ω hω hω0
  have hsum : ∑ k ∈ range n, Y (k + 1) ω ≤ n * b := by
    simpa using Finset.sum_le_sum fun k (_ : k ∈ range n) ↦ hω k
  have := mul_nonneg hc (Finset.sum_nonneg fun k (_ : k ∈ range n) ↦ hω0 k)
  nlinarith [mul_le_mul_of_nonneg_left hsum ht]

/-- **The exponential supermartingale of Freedman's inequality.** Let `Y (k + 1)` be square
integrable martingale differences bounded above by `b`. For `0 ≤ t` with `t * b < 3`, the
expectation of `exp (t M_n - t ^ 2 / (2 * (1 - t * b / 3)) * ⟨M⟩_n)` is at most `1`, where
`M_n = ∑_{k < n} Y (k + 1)` and `⟨M⟩_n = ∑_{k < n} E[Y (k + 1)² | ℱ k]`. -/
theorem integral_exp_mul_sum_sub_le_one [IsProbabilityMeasure μ] (hY : StronglyAdapted ℱ Y)
    (hL2 : ∀ k, MemLp (Y (k + 1)) 2 μ) (hmean : ∀ k, μ[Y (k + 1) | ℱ k] =ᵐ[μ] 0) {b : ℝ}
    (hle : ∀ k, ∀ᵐ ω ∂μ, Y (k + 1) ω ≤ b) {t : ℝ} (ht : 0 ≤ t) (htb : t * b < 3) (n : ℕ) :
    ∫ ω, exp (t * ∑ k ∈ range n, Y (k + 1) ω -
      t ^ 2 / (2 * (1 - t * b / 3)) * ∑ k ∈ range n, μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω) ∂μ
      ≤ 1 := by
  set c : ℝ := t ^ 2 / (2 * (1 - t * b / 3))
  have hc : 0 ≤ c := div_nonneg (sq_nonneg t) (by linarith)
  have hYm' (k : ℕ) : AEStronglyMeasurable (Y (k + 1)) μ :=
    ((hY (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable
  induction n with
  | zero => simp
  | succ n ih =>
    set q : Ω → ℝ := μ[fun ω' ↦ Y (n + 1) ω' ^ 2 | ℱ n]
    set W : Ω → ℝ := fun ω ↦ exp (t * Y (n + 1) ω - c * q ω)
    have hq : StronglyMeasurable[ℱ n] q := stronglyMeasurable_condExp
    have hq0 : 0 ≤ᵐ[μ] q := condExp_nonneg (.of_forall fun ω ↦ sq_nonneg _)
    have hexp : Integrable (fun ω ↦ exp (t * Y (n + 1) ω)) μ :=
      integrable_exp_of_ae_le_add (g := fun _ ↦ 0) ((hYm' n).aemeasurable.const_mul t)
        (integrable_const _) (t * b) <| (hle n).mono fun ω hω ↦ by nlinarith
    have hW : Integrable W μ :=
      integrable_exp_of_ae_le_add (g := fun _ ↦ 0) (((hYm' n).aemeasurable.const_mul t).sub
        ((hq.mono (ℱ.le n)).measurable.aemeasurable.const_mul c)) (integrable_const _) (t * b) <|
        by filter_upwards [hle n, hq0] with ω hω hω0; nlinarith [mul_nonneg hc hω0]
    -- `W = exp (-c q) * exp (t Y)`, whose first factor is `ℱ n`-measurable.
    have hWeq : W = (fun ω ↦ exp (-(c * q ω))) * fun ω ↦ exp (t * Y (n + 1) ω) := by
      ext ω; simp only [W, Pi.mul_apply, ← exp_add]; ring_nf
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ n) (μ := μ)
      (continuous_exp.comp_stronglyMeasurable (hq.const_mul c).neg) (hWeq ▸ hW) hexp
    have hcond := condExp_exp_mul_le_exp_of_ae_le (hL2 n) (hmean n) (hle n) ht htb
    have hZ := integrable_exp_mul_sum_sub (ℱ := ℱ) hYm' hle ht hc n
    have hsplit : ∀ ω, exp (t * ∑ k ∈ range (n + 1), Y (k + 1) ω -
        c * ∑ k ∈ range (n + 1), μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω) =
        exp (t * ∑ k ∈ range n, Y (k + 1) ω -
          c * ∑ k ∈ range n, μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω) * W ω := by
      intro ω; simp only [W, q, sum_range_succ, ← exp_add]; ring_nf
    simp_rw [hsplit]
    have hZW := integrable_exp_mul_sum_sub (ℱ := ℱ) hYm' hle ht hc (n + 1)
    simp only [hsplit] at hZW
    refine (TauCeti.MeasureTheory.integral_mul_le_of_condExp_le (K := 1) (ℱ.le n) ?_ hZ hW hZW
      ?_).trans (by rwa [one_mul])
    · exact (continuous_exp.comp_stronglyMeasurable (((stronglyMeasurable_sum_range hY n).const_mul
        t).sub ((stronglyMeasurable_sum_condExp (Nat.le_succ n)).const_mul c))).aestronglyMeasurable
    · filter_upwards [hpull, hcond] with ω h1 h2
      have h1' : μ[W | ℱ n] ω = exp (-(c * q ω)) * μ[fun ω ↦ exp (t * Y (n + 1) ω) | ℱ n] ω := by
        rw [hWeq]; exact h1
      rw [h1', one_mul]
      refine mul_le_of_le_one_right (exp_pos _).le ?_
      calc _ ≤ exp (-(c * q ω)) * exp (c * q ω) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]

/-- The Chernoff bound behind Freedman's inequality: Markov's inequality for the exponential
supermartingale bounds the probability that `M_n ≥ x` and `⟨M⟩_n ≤ y` by
`exp (-(t x - t ^ 2 / (2 * (1 - t * b / 3)) * y))`. -/
private theorem measureReal_le_exp_neg_mul_sub [IsProbabilityMeasure μ] (hY : StronglyAdapted ℱ Y)
    (hL2 : ∀ k, MemLp (Y (k + 1)) 2 μ) (hmean : ∀ k, μ[Y (k + 1) | ℱ k] =ᵐ[μ] 0) {b : ℝ}
    (hle : ∀ k, ∀ᵐ ω ∂μ, Y (k + 1) ω ≤ b) {t : ℝ} (ht : 0 ≤ t) (htb : t * b < 3) (n : ℕ)
    (x y : ℝ) :
    μ.real {ω | x ≤ ∑ k ∈ range n, Y (k + 1) ω ∧
        ∑ k ∈ range n, μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω ≤ y} ≤
      exp (-(t * x - t ^ 2 / (2 * (1 - t * b / 3)) * y)) := by
  set c := t ^ 2 / (2 * (1 - t * b / 3))
  have hc : 0 ≤ c := div_nonneg (sq_nonneg t) (by linarith)
  have hZ := integrable_exp_mul_sum_sub (ℱ := ℱ)
    (fun k ↦ ((hY (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable) hle ht hc n
  have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ (exp_pos _).le) hZ
    (exp (t * x - c * y))
  -- On the event, the supermartingale is at least `exp (t x - c y)`.
  have hsub : {ω | x ≤ ∑ k ∈ range n, Y (k + 1) ω ∧
      ∑ k ∈ range n, μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω ≤ y} ⊆
      {ω | exp (t * x - c * y) ≤ exp (t * ∑ k ∈ range n, Y (k + 1) ω -
        c * ∑ k ∈ range n, μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω)} := fun ω hω ↦
    exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hω.1 ht,
      mul_le_mul_of_nonneg_left hω.2 hc])
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ 1 / exp (t * x - c * y) := (le_div_iff₀' (exp_pos _)).2
      (hmk.trans (integral_exp_mul_sum_sub_le_one hY hL2 hmean hle ht htb n))
    _ = _ := by rw [one_div, ← exp_neg]

/-- **Freedman's inequality** (in the form of Bercu–Delyon–Rio, with `b x / 3`). Let `Y (k + 1)`
be square integrable martingale differences for the filtration `ℱ`, bounded above by `b`, and let
`M_n = ∑_{k < n} Y (k + 1)` and `⟨M⟩_n = ∑_{k < n} E[Y (k + 1)² | ℱ k]`. Then for `x ≥ 0` and
every `y`, `P(M_n ≥ x, ⟨M⟩_n ≤ y) ≤ exp (-x ^ 2 / (2 * (y + b * x / 3)))`. When
`y + b * x / 3 = 0` the right side is `exp 0 = 1` by the convention `x ^ 2 / 0 = 0`. -/
theorem freedman [IsProbabilityMeasure μ] (hY : StronglyAdapted ℱ Y)
    (hL2 : ∀ k, MemLp (Y (k + 1)) 2 μ) (hmean : ∀ k, μ[Y (k + 1) | ℱ k] =ᵐ[μ] 0) {b : ℝ}
    (hle : ∀ k, ∀ᵐ ω ∂μ, Y (k + 1) ω ≤ b) (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x ≤ ∑ k ∈ range n, Y (k + 1) ω ∧
        ∑ k ∈ range n, μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω ≤ y} ≤
      exp (-(x ^ 2 / (2 * (y + b * x / 3)))) := by
  rcases le_or_gt (y + b * x / 3) 0 with hD | hD
  · -- The right side is at least `1`.
    refine measureReal_le_one.trans (one_le_exp ?_)
    rw [neg_nonneg]
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith)
  -- For `y > 0`, take `t = x / D` with `D = y + b x / 3`; then `t x - c y = x ^ 2 / (2 D)`.
  have key {y : ℝ} (hy : 0 < y) (hD : 0 < y + b * x / 3) :
      μ.real {ω | x ≤ ∑ k ∈ range n, Y (k + 1) ω ∧
        ∑ k ∈ range n, μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω ≤ y} ≤
      exp (-(x ^ 2 / (2 * (y + b * x / 3)))) := by
    have htb : x / (y + b * x / 3) * b < 3 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
      linarith
    convert measureReal_le_exp_neg_mul_sub hY hL2 hmean hle (div_nonneg hx hD.le) htb n x y
      using 3
    set D := y + b * x / 3 with hDdef
    have h1 : 1 - x / D * b / 3 = y / D := by
      field_simp
      linarith
    rw [h1]
    field_simp
    ring
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · -- The event is null, since `⟨M⟩_n ≥ 0` almost surely.
    have hV0 : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ μ[fun ω' ↦ Y (k + 1) ω' ^ 2 | ℱ k] ω :=
      ae_all_iff.2 fun k ↦ condExp_nonneg (.of_forall fun ω ↦ sq_nonneg _)
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2 (hV0.mono fun ω hω h ↦
      (h.2.trans_lt hy).not_ge (sum_nonneg fun k _ ↦ hω k)),
      ENNReal.toReal_zero]
    exact (exp_pos _).le
  · -- Let `y` decrease to `0` in the bound for `y > 0`.
    have hcont : ContinuousAt (fun y' : ℝ ↦ exp (-(x ^ 2 / (2 * (y' + b * x / 3))))) 0 :=
      (continuousAt_const.div ((continuousAt_id.add continuousAt_const).const_mul 2)
        (by linarith : (0 : ℝ) < 2 * (0 + b * x / 3)).ne').neg.rexp
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with y' (hy' : 0 < y')
    refine le_trans (measureReal_mono ?_) (key hy' (by linarith))
    exact fun ω hω ↦ ⟨hω.1, hω.2.trans hy'.le⟩
  · exact key hy hD

end TauCeti.Probability
