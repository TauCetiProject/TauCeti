/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming

/-!
# The Fuk–Nagaev inequality for nonnegative summands

Let `X₁, …, Xₙ` be independent nonnegative random variables, `x ≥ 0`, `y > 0` and `0 ≤ t ≤ 1`. The
*Fuk–Nagaev inequality* bounds the probability that the sum is large while every summand is
small:

```text
P(X₁ + ⋯ + Xₙ ≥ x, max Xᵢ ≤ y) ≤ e^{x/y} (∑ᵢ E[Xᵢ^t; Xᵢ ≤ y] / (x y^{t-1}))^{x/y}.
```

Only the truncated moments of order `t ≤ 1` enter, so the bound applies to summands without a
mean. For heavy-tailed summands it says that a large sum without a large summand is very unlikely:
when `y = γ x` and the truncated moments are of order `y^t P(X > y)`, the bound is of order
`(n P(X > γ x))^{1/γ}`, a power `1/γ` of the probability that one summand exceeds `γ x`. This is
how local large deviation bounds for sums with a truncated maximum, and through them strong
renewal theorems with infinite mean, are proved.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_fukNagaev`: the inequality for independent
  nonnegative summands indexed by a finite set.
* `ProbabilityTheory.iIndepFun.measureReal_sum_range_ge_le_fukNagaev`: the case of `n` independent
  identically distributed summands, where the sum of the truncated moments is `n E[X^t; X ≤ y]`.
* `ProbabilityTheory.iIndepFun.exists_measureReal_sum_range_ge_le_tailFn`: for identically
  distributed summands whose tail `F((x, ∞))` is regularly varying with index `-α`, `α < 1`, and
  for `γ > 0`, `P(X 0 + ⋯ + X (n - 1) ≥ x, max X i ≤ γ x) ≤ e^{1/γ} (K n F((x, ∞)))^{1/γ}`.

## Implementation notes

The proof is the exponential Markov inequality applied to the truncated summands
`Xᵢ 1{Xᵢ ≤ y}`. By convexity, `e^{λu} - 1 ≤ (u / y)^t (e^{λy} - 1)` for `0 ≤ u ≤ y`, which bounds
the moment-generating function of a truncated summand by
`exp ((e^{λy} - 1) E[Xᵢ^t; Xᵢ ≤ y] / y^t)`; the choice `λ = y⁻¹ log (1 + x y^{t-1} / M)`, with `M`
the sum of the truncated moments, gives the bound.

## References

* S. V. Nagaev, *Large deviations of sums of independent random variables*, Ann. Probab. 7 (1979),
  745–789, Theorem 1.1.
* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, §3, Step 1.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- For `0 ≤ u ≤ y`, `λ ≥ 0` and `t ≤ 1`, `e^{λu} ≤ 1 + (u / y)^t (e^{λy} - 1)`: the chord bound
gives `e^{λu} - 1 ≤ (u / y) (e^{λy} - 1)`, and `u / y ≤ (u / y)^t` as `u / y ≤ 1`. -/
private theorem exp_mul_le_one_add_div_rpow_mul {l u y t : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (huy : u ≤ y) (hy : 0 < y) (ht : t ≤ 1) :
    Real.exp (l * u) ≤ 1 + (u / y) ^ t * (Real.exp (l * y) - 1) := by
  have ha0 : 0 ≤ u / y := div_nonneg hu hy.le
  have ha1 : u / y ≤ 1 := div_le_one_of_le₀ huy hy.le
  have hchord := Real.exp_mul_le_one_sub_mul ⟨ha0, ha1⟩ (l * y)
  rw [mul_assoc, mul_div_cancel₀ u hy.ne'] at hchord
  have hexp : 0 ≤ Real.exp (l * y) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hl hy.le))
  have hat : u / y ≤ (u / y) ^ t := Real.self_le_rpow_of_le_one ha0 ha1 ht
  nlinarith

/-- The truncation `u ↦ u 1{u ≤ y}` of a nonnegative number, as a real number. -/
private def trunc (y : ℝ) (u : ℝ≥0) : ℝ := if (u : ℝ) ≤ y then u else 0

private theorem measurable_trunc (y : ℝ) : Measurable (trunc y) :=
  Measurable.ite (measurableSet_le measurable_coe_nnreal_real measurable_const)
    measurable_coe_nnreal_real measurable_const

private theorem trunc_le (y : ℝ) (hy : 0 ≤ y) (u : ℝ≥0) : trunc y u ≤ y := by
  unfold trunc; split_ifs with h <;> assumption

private theorem trunc_nonneg (y : ℝ) (u : ℝ≥0) : 0 ≤ trunc y u := by
  unfold trunc; split_ifs <;> simp

/-- The moment-generating function of a truncated nonnegative variable at `λ ≥ 0` is at most
`1 + (e^{λy} - 1) E[Z^t; Z ≤ y] / y^t`, for `0 ≤ t ≤ 1`. -/
private theorem mgf_trunc_le [IsProbabilityMeasure P] {Z : Ω → ℝ≥0} (hZ : AEMeasurable Z P)
    {l y t : ℝ} (hl : 0 ≤ l) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    mgf (fun ω ↦ trunc y (Z ω)) P l ≤
      1 + (Real.exp (l * y) - 1) / y ^ t * ∫ ω in {ω | (Z ω : ℝ) ≤ y}, (Z ω : ℝ) ^ t ∂P := by
  set s : Set Ω := {ω | (Z ω : ℝ) ≤ y}
  set c : ℝ := (Real.exp (l * y) - 1) / y ^ t
  have hs : NullMeasurableSet s P :=
    hZ.nullMeasurable (measurableSet_le measurable_coe_nnreal_real measurable_const)
  have hZt : AEStronglyMeasurable (fun ω ↦ (Z ω : ℝ) ^ t) P :=
    (hZ.coe_nnreal_real.pow_const t).aestronglyMeasurable
  have hind : Integrable (s.indicator fun ω ↦ (Z ω : ℝ) ^ t) P := by
    refine Integrable.of_bound (hZt.indicator₀ hs) (y ^ t) (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ s
    · rw [indicator_of_mem hω, Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (Z ω).coe_nonneg hω ht.1
    · rw [indicator_of_notMem hω, norm_zero]; positivity
  have htr : AEMeasurable (fun ω ↦ trunc y (Z ω)) P := (measurable_trunc y).comp_aemeasurable hZ
  have hexp : Integrable (fun ω ↦ Real.exp (l * trunc y (Z ω))) P := by
    refine Integrable.of_bound
      (Real.measurable_exp.comp_aemeasurable (htr.const_mul l)).aestronglyMeasurable
      (Real.exp (l * y)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (trunc_le y hy.le _) hl)
  have hpt : ∀ ω, Real.exp (l * trunc y (Z ω)) ≤
      1 + c * s.indicator (fun ω ↦ (Z ω : ℝ) ^ t) ω := by
    intro ω
    by_cases hω : ω ∈ s
    · have hω' : (Z ω : ℝ) ≤ y := hω
      have htr : trunc y (Z ω) = Z ω := by simp [trunc, hω']
      rw [indicator_of_mem hω, htr]
      calc Real.exp (l * Z ω) ≤ 1 + ((Z ω : ℝ) / y) ^ t * (Real.exp (l * y) - 1) :=
            exp_mul_le_one_add_div_rpow_mul hl (Z ω).coe_nonneg hω' hy ht.2
        _ = 1 + c * (Z ω : ℝ) ^ t := by
            rw [Real.div_rpow (Z ω).coe_nonneg hy.le]
            simp only [c]
            ring
    · have hω' : ¬ (Z ω : ℝ) ≤ y := hω
      simp [indicator_of_notMem hω, trunc, hω']
  calc mgf (fun ω ↦ trunc y (Z ω)) P l
      = ∫ ω, Real.exp (l * trunc y (Z ω)) ∂P := rfl
    _ ≤ ∫ ω, (1 + c * s.indicator (fun ω ↦ (Z ω : ℝ) ^ t) ω) ∂P :=
        integral_mono hexp ((integrable_const _).add (hind.const_mul c)) hpt
    _ = 1 + c * ∫ ω in s, (Z ω : ℝ) ^ t ∂P := by
        rw [integral_add (integrable_const _) (hind.const_mul c), integral_const,
          integral_const_mul, integral_indicator₀ hs]
        simp

/-- The exponential Markov bound behind the Fuk–Nagaev inequality: for `λ ≥ 0`, the probability
that the sum is at least `x` while every summand is at most `y` is at most
`exp (-λ x + (e^{λy} - 1) M / y^t)`, with `M` the sum of the truncated moments of order `t`. -/
private theorem measureReal_sum_ge_le_exp {X : ι → Ω → ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (s : Finset ι) {l x y t : ℝ} (hl : 0 ≤ l) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} ≤
      Real.exp (-l * x + (Real.exp (l * y) - 1) / y ^ t *
        ∑ i ∈ s, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P) := by
  have := hindep.isProbabilityMeasure
  set Y : ι → Ω → ℝ := fun i ω ↦ trunc y (X i ω)
  set c : ℝ := (Real.exp (l * y) - 1) / y ^ t
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ (measurable_trunc y).comp_aemeasurable (hX i)
  have hYind : iIndepFun Y P := hindep.comp (fun _ ↦ trunc y) fun _ ↦ measurable_trunc y
  have hsub : {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} ⊆
      {ω | x ≤ ∑ i ∈ s, Y i ω} := by
    rintro ω ⟨hsum, hmax⟩
    refine hsum.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
    simp [Y, trunc, hmax i hi]
  have hint : Integrable (fun ω ↦ Real.exp (l * ∑ i ∈ s, Y i ω)) P :=
    integrable_exp_mul_of_le l (∑ _i ∈ s, y) hl (Finset.aemeasurable_fun_sum s fun i _ ↦ hY i)
      (ae_of_all _ fun ω ↦ Finset.sum_le_sum fun i _ ↦ trunc_le y hy.le _)
  calc P.real {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y}
      ≤ P.real {ω | x ≤ ∑ i ∈ s, Y i ω} := measureReal_mono hsub
    _ ≤ Real.exp (-l * x) * mgf (fun ω ↦ ∑ i ∈ s, Y i ω) P l := measure_ge_le_exp_mul_mgf x hl hint
    _ = Real.exp (-l * x) * ∏ i ∈ s, mgf (Y i) P l := by
        rw [← hYind.mgf_sum₀ hY s]
        congr 2
        ext ω
        simp
    _ ≤ Real.exp (-l * x) *
          ∏ i ∈ s, Real.exp (c * ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg)
          fun i _ ↦ ?_) (Real.exp_pos _).le
        exact (mgf_trunc_le (hX i) hl hy ht).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
    _ = Real.exp (-l * x + c * ∑ i ∈ s, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P) := by
        rw [← Real.exp_sum, ← Real.exp_add, Finset.mul_sum]

/-- If `x > 0` and `y ≤ 0`, nonnegative summands never have a sum at least `x` while each is at
most `y`. -/
private theorem measureReal_sum_ge_eq_zero_of_nonpos {X : ι → Ω → ℝ≥0} (s : Finset ι) {x y : ℝ}
    (hx : 0 < x) (hy : y ≤ 0) :
    P.real {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} = 0 := by
  have hempty : {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} = ∅ := by
    refine eq_empty_of_forall_notMem fun ω ⟨hsum, hmax⟩ ↦ ?_
    have h : ∑ i ∈ s, (X i ω : ℝ) ≤ ∑ _i ∈ s, (0 : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ (hmax i hi).trans hy
    rw [Finset.sum_const_zero] at h
    linarith
  rw [hempty, measureReal_empty]

/-- The Fuk–Nagaev inequality for `x, y > 0`. -/
private theorem measureReal_sum_ge_le_fukNagaev_of_pos {X : ι → Ω → ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (s : Finset ι) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} ≤
      Real.exp (x / y) * ((∑ i ∈ s, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P) /
        (x * y ^ (t - 1))) ^ (x / y) := by
  set M : ℝ := ∑ i ∈ s, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P
  have hM : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (X i ω).coe_nonneg t
  have hbound := fun l (hl : 0 ≤ l) ↦ measureReal_sum_ge_le_exp hindep hX s hl hy ht (x := x)
  have hxy : 0 < x * y ^ (t - 1) := mul_pos hx (Real.rpow_pos_of_pos hy _)
  rcases hM.eq_or_lt with hM0 | hMpos
  · -- With no truncated mass the event is null: let `λ → ∞` in `exp (-λ x)`.
    have hlim : Filter.Tendsto (fun l : ℝ ↦ Real.exp (-l * x)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_neg_atTop_atBot).atBot_mul_const hx)
    have hle : P.real {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} ≤ 0 :=
      ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨0, fun l hl ↦ by
        simpa [← hM0, M] using hbound l hl⟩)
    exact hle.trans (by positivity)
  · set a : ℝ := x * y ^ (t - 1) / M
    have ha : 0 < a := div_pos hxy hMpos
    set l : ℝ := Real.log (1 + a) / y
    have hl : 0 ≤ l := div_nonneg (Real.log_nonneg (by linarith)) hy.le
    have hly : l * y = Real.log (1 + a) := div_mul_cancel₀ _ hy.ne'
    have hexp : (Real.exp (l * y) - 1) / y ^ t * M = x / y := by
      rw [hly, Real.exp_log (by linarith), add_sub_cancel_left]
      simp only [a]
      rw [Real.rpow_sub hy, Real.rpow_one]
      field_simp
    refine (hbound l hl).trans ?_
    rw [hexp, add_comm, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hpow : Real.exp (-l * x) = ((1 + a)⁻¹) ^ (x / y) := by
      rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith),
        Real.rpow_def_of_pos (by linarith)]
      congr 1
      simp only [l]
      ring
    have hMa : M / (x * y ^ (t - 1)) = a⁻¹ := by simp only [a, inv_div]
    rw [hpow, hMa]
    exact Real.rpow_le_rpow (by positivity) (inv_anti₀ ha (by linarith)) (div_pos hx hy).le

/-- **The Fuk–Nagaev inequality for nonnegative summands.** Let `X i`, `i ∈ s`, be independent
nonnegative random variables, `x ≥ 0`, `0 ≤ t ≤ 1`, `y` real, and
`M = ∑ i ∈ s, E[X i ^ t; X i ≤ y]`. Then the probability that the sum is at least `x` while every
summand is at most `y` is at most `e^{x/y} (M / (x y^{t-1}))^{x/y}`. The bound has content for
`x, y > 0`; for `x = 0` or `y = 0` the right side is `1`, and for `x > 0 > y` both sides are `0`. -/
theorem measureReal_sum_ge_le_fukNagaev {X : ι → Ω → ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (s : Finset ι) {x y t : ℝ} (hx : 0 ≤ x)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} ≤
      Real.exp (x / y) * ((∑ i ∈ s, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P) /
        (x * y ^ (t - 1))) ^ (x / y) := by
  have := hindep.isProbabilityMeasure
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · -- The sets `{X i ≤ y}` are empty, so the truncated moments vanish.
    have hM : ∀ i, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P = 0 := fun i ↦ by
      rw [show {ω | (X i ω : ℝ) ≤ y} = ∅ from eq_empty_of_forall_notMem fun ω (hω : _ ≤ y) ↦
        (X i ω).coe_nonneg.not_gt (hω.trans_lt hy), Measure.restrict_empty, integral_zero_measure]
    rw [measureReal_sum_ge_eq_zero_of_nonpos s hx hy.le]
    simp only [hM, Finset.sum_const_zero, zero_div]
    positivity
  · simp
  · exact measureReal_sum_ge_le_fukNagaev_of_pos hindep hX s hx hy ht

/-- **The Fuk–Nagaev inequality for identically distributed nonnegative summands.** Let `X 0, X 1,
…` be independent identically distributed nonnegative random variables, `x ≥ 0` and `0 ≤ t ≤ 1`.
Then the probability that `X 0 + ⋯ + X (n - 1) ≥ x` while `X i ≤ y` for every
`i < n` is at most `e^{x/y} (n E[X 0 ^ t; X 0 ≤ y] / (x y^{t-1}))^{x/y}`. -/
theorem measureReal_sum_range_ge_le_fukNagaev {X : ℕ → Ω → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {x y t : ℝ} (hx : 0 ≤ x)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | x ≤ ∑ i ∈ Finset.range n, (X i ω : ℝ) ∧ ∀ i < n, (X i ω : ℝ) ≤ y} ≤
      Real.exp (x / y) *
        ((n * ∫ ω in {ω | (X 0 ω : ℝ) ≤ y}, (X 0 ω : ℝ) ^ t ∂P) / (x * y ^ (t - 1))) ^ (x / y) := by
  have hmom : ∀ i, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P =
      ∫ ω in {ω | (X 0 ω : ℝ) ≤ y}, (X 0 ω : ℝ) ^ t ∂P := by
    intro i
    have hg : Measurable fun u : ℝ≥0 ↦ {v : ℝ≥0 | (v : ℝ) ≤ y}.indicator (fun v ↦ (v : ℝ) ^ t) u :=
      (measurable_coe_nnreal_real.pow_const t).indicator
        (measurableSet_le measurable_coe_nnreal_real measurable_const)
    have hs : ∀ j, NullMeasurableSet {ω | (X j ω : ℝ) ≤ y} P := fun j ↦
      (hid j).aemeasurable_fst.nullMeasurable
        (measurableSet_le measurable_coe_nnreal_real measurable_const)
    rw [← integral_indicator₀ (hs i), ← integral_indicator₀ (hs 0)]
    exact ((hid i).comp hg).integral_eq
  have h := measureReal_sum_ge_le_fukNagaev hindep (fun i ↦ (hid i).aemeasurable_fst)
    (Finset.range n) (y := y) hx ht
  simpa [hmom] using h

/-- **The Fuk–Nagaev inequality for a regularly varying tail.** Let `X 0, X 1, …` be independent
identically distributed nonnegative random variables whose tail `F((x, ∞))` is regularly varying
with index `-α`, `α < 1`, and let `γ` be real. There is `K` such that, for every `n` and `x > 0`,
the probability that `X 0 + ⋯ + X (n - 1) ≥ x` while `X i ≤ γ x` for every `i < n` is at most
`e^{1/γ} (K n F((x, ∞)))^{1/γ}`. The bound has content for `γ > 0`; for `γ ≤ 0` the event is
empty. -/
theorem exists_measureReal_sum_range_ge_le_tailFn {X : ℕ → Ω → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {α : ℝ} (hα : α < 1)
    (hF : TauCeti.IsRegularlyVarying (-α) (TauCeti.tailFn (P.map (X 0)))) (γ : ℝ) :
    ∃ K, ∀ (n : ℕ) (x : ℝ), 0 < x →
      P.real {ω | x ≤ ∑ i ∈ Finset.range n, (X i ω : ℝ) ∧ ∀ i < n, (X i ω : ℝ) ≤ γ * x} ≤
        Real.exp γ⁻¹ * (K * n * TauCeti.tailFn (P.map (X 0)) x) ^ γ⁻¹ := by
  have := hindep.isProbabilityMeasure
  rcases le_or_gt γ 0 with hγ | hγ
  · refine ⟨0, fun n x hx ↦ ?_⟩
    have h := measureReal_sum_ge_eq_zero_of_nonpos (P := P) (X := X) (Finset.range n) hx
      (mul_nonpos_of_nonpos_of_nonneg hγ hx.le)
    simp only [Finset.mem_range] at h
    rw [h, zero_mul, zero_mul]
    positivity
  set F : Measure ℝ≥0 := P.map (X 0)
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have hanti := TauCeti.antitone_tailFn F
  have hpos := hF.pos_of_antitone hanti
  -- The truncated mean is dominated by the tail: `E[X 0; X 0 ≤ y] ≤ K₁ y F((y, ∞))`.
  obtain ⟨K₁, hK₁⟩ := TauCeti.exists_setIntegral_rpow_le_mul_tailFn F hF hα
  have hmom : ∀ y > 0, ∫ ω in {ω | (X 0 ω : ℝ) ≤ y}, (X 0 ω : ℝ) ^ (1 : ℝ) ∂P ≤
      max K₁ 0 * y * TauCeti.tailFn F y := by
    intro y hy
    have hS : MeasurableSet {u : ℝ≥0 | (u : ℝ) ≤ y} :=
      measurableSet_le measurable_coe_nnreal_real measurable_const
    have h := hK₁ y hy
    rw [setIntegral_map hS (measurable_coe_nnreal_real.pow_const _).aestronglyMeasurable hX0,
      Real.rpow_one] at h
    refine h.trans ?_
    gcongr
    · exact (hpos y).le
    · exact le_max_left _ _
  -- The tail at `γ x` is comparable with the tail at `x`: `F((γ x, ∞)) ≤ K₂ F((x, ∞))`.
  obtain ⟨K₂, hratio⟩ := TauCeti.exists_tailFn_mul_le_mul_tailFn F hF hγ
  refine ⟨max K₁ 0 * γ * K₂, fun n x hx ↦ ?_⟩
  have hγx : 0 < γ * x := mul_pos hγ hx
  have h := measureReal_sum_range_ge_le_fukNagaev hindep hid n hx.le
    (y := γ * x) (t := 1) ⟨zero_le_one, le_rfl⟩
  have hexp : x / (γ * x) = γ⁻¹ := by field_simp
  rw [hexp, sub_self, Real.rpow_zero, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (inv_nonneg.2 hγ.le))
    (Real.exp_pos _).le)
  · exact div_nonneg (mul_nonneg n.cast_nonneg
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (X 0 ω).coe_nonneg _)) hx.le
  · rw [div_le_iff₀ hx]
    calc (n : ℝ) * ∫ ω in {ω | (X 0 ω : ℝ) ≤ γ * x}, (X 0 ω : ℝ) ^ (1 : ℝ) ∂P
        ≤ n * (max K₁ 0 * (γ * x) * TauCeti.tailFn F (γ * x)) :=
          mul_le_mul_of_nonneg_left (hmom _ hγx) n.cast_nonneg
      _ ≤ n * (max K₁ 0 * (γ * x) * (K₂ * TauCeti.tailFn F x)) := by
          gcongr
          exact hratio x
      _ = max K₁ 0 * γ * K₂ * n * TauCeti.tailFn F x * x := by ring

end ProbabilityTheory.iIndepFun
