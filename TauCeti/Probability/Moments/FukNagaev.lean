/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Moments.Poisson.Chernoff
import TauCeti.Probability.Moments.Poisson.MGF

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
* `MeasureTheory.Measure.exists_measureReal_convolutionPower_restrict_Iic_Ici_le`: the same bound
  for the mass of `[y, ∞)` under the convolution powers of the restriction of a law `F` on `ℝ≥0`
  to `[0, γ y]`.

## Implementation notes

The proof is the exponential Markov inequality applied to the variables
`Yᵢ = (Xᵢ / y)^t 1{Xᵢ ≤ y}`, which take values in `[0, 1]` and have means
`E[Xᵢ^t; Xᵢ ≤ y] / y^t`. Their sum therefore has the Poisson moment bound
(`ProbabilityTheory.iIndepFun.mgf_sum_le_prod_of_mem_Icc`) with mean `m = M / y^t`, `M` the sum of
the truncated moments. Since `u ≤ u^t` on `[0, 1]`, on the event the sum of the `Yᵢ` is at least
`x / y`, and the Poisson Chernoff bound
`TauCeti.Probability.measureReal_ge_le_rpow_mul_exp_of_mgf_le` gives
`(m y / x)^{x/y} e^{x/y - m} ≤ e^{x/y} (M / (x y^{t-1}))^{x/y}`.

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

/-- If `x > 0` and `y ≤ 0`, nonnegative summands never have a sum at least `x` while each is at
most `y`. -/
private theorem measureReal_sum_ge_eq_zero_of_nonpos {X : ι → Ω → ℝ≥0} (s : Finset ι) {x y : ℝ}
    (hx : 0 < x) (hy : y ≤ 0) :
    P.real {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} = 0 := by
  have hempty : {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} = ∅ :=
    eq_empty_of_forall_notMem fun ω ⟨hsum, hmax⟩ ↦
      hx.not_ge (hsum.trans (Finset.sum_nonpos fun i hi ↦ (hmax i hi).trans hy))
  rw [hempty, measureReal_empty]

/-- For `t ≥ 0`, the truncated power `(u / y) ^ t 1{u ≤ y}` lies in `[0, 1]`. -/
private theorem indicator_div_rpow_mem_Icc {y t : ℝ} (ht : 0 ≤ t) (u : ℝ≥0) :
    {u : ℝ≥0 | (u : ℝ) ≤ y}.indicator (fun u ↦ ((u : ℝ) / y) ^ t) u ∈ Icc (0 : ℝ) 1 := by
  by_cases hu : (u : ℝ) ≤ y
  · have hy : 0 ≤ y := u.coe_nonneg.trans hu
    have hu0 : 0 ≤ (u : ℝ) / y := div_nonneg u.coe_nonneg hy
    rw [indicator_of_mem hu]
    exact ⟨Real.rpow_nonneg hu0 t, Real.rpow_le_one hu0 (div_le_one_of_le₀ hu hy) ht⟩
  · rw [indicator_of_notMem hu]
    exact ⟨le_rfl, zero_le_one⟩

/-- The Fuk–Nagaev inequality for `x, y > 0`. The variables `(Xᵢ / y) ^ t 1{Xᵢ ≤ y}` take values
in `[0, 1]`, so their sum has the Poisson moment bound with mean `M / y ^ t`; on the event, this
sum is at least `x / y`, and the Poisson Chernoff bound applies. -/
private theorem measureReal_sum_ge_le_fukNagaev_of_pos {X : ι → Ω → ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (s : Finset ι) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} ≤
      Real.exp (x / y) * ((∑ i ∈ s, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P) /
        (x * y ^ (t - 1))) ^ (x / y) := by
  have := hindep.isProbabilityMeasure
  set M : ℝ := ∑ i ∈ s, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂P
  have hM : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (X i ω).coe_nonneg t
  have hxy : 0 < x / y := div_pos hx hy
  have hratio : M / (x * y ^ (t - 1)) = M / y ^ t / (x / y) := by
    rw [Real.rpow_sub_one hy.ne']
    field_simp
  rw [hratio]
  set S : Set ℝ≥0 := {u : ℝ≥0 | (u : ℝ) ≤ y}
  set g : ℝ≥0 → ℝ := S.indicator fun u ↦ ((u : ℝ) / y) ^ t
  have hS : MeasurableSet S := measurableSet_le measurable_coe_nnreal_real measurable_const
  have hg : Measurable g := ((measurable_coe_nnreal_real.div_const y).pow_const t).indicator hS
  -- The mean of `g (X i)` is `E[X i ^ t; X i ≤ y] / y ^ t`.
  have hmean : ∑ i ∈ s, ∫ ω, g (X i ω) ∂P = M / y ^ t := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : NullMeasurableSet {ω | (X i ω : ℝ) ≤ y} P := (hX i).nullMeasurable hS
    simp_rw [g, ← indicator_comp_right (X i), Function.comp_def, S, preimage_ofPred_eq]
    rw [integral_indicator₀ hs, ← integral_div]
    exact setIntegral_congr_fun₀ hs fun ω _ ↦ Real.div_rpow (X i ω).coe_nonneg hy.le t
  have hpois := TauCeti.Probability.hasPoissonUpperMGF_iff.1 <|
    ((hindep.comp (fun _ ↦ g) fun _ ↦ hg).mgf_sum_le_prod_of_mem_Icc
      (s := s) (fun i _ ↦ hg.comp_aemeasurable (hX i))
      fun i _ ↦ ae_of_all _ fun ω ↦ indicator_div_rpow_mem_Icc ht.1 (X i ω)).2.1 _ hmean.le
  -- On the event, `x / y ≤ ∑ Xᵢ / y ≤ ∑ g (Xᵢ)`, since `u ≤ u ^ t` on `[0, 1]`.
  have hsub : {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} ⊆
      {ω | x / y ≤ ∑ i ∈ s, g (X i ω)} := by
    rintro ω ⟨hsum, hmax⟩
    refine ((div_le_div_iff_of_pos_right hy).2 hsum).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hu0 : 0 ≤ (X i ω : ℝ) / y := div_nonneg (X i ω).coe_nonneg hy.le
    rw [show g (X i ω) = ((X i ω : ℝ) / y) ^ t from indicator_of_mem (hmax i hi) _]
    exact Real.self_le_rpow_of_le_one hu0 (div_le_one_of_le₀ (hmax i hi) hy.le) ht.2
  refine (measureReal_mono hsub).trans ?_
  rcases le_or_gt (M / y ^ t) (x / y) with hmx | hmx
  · -- The Poisson Chernoff bound `(m / a) ^ a e^{a - m} ≤ e^a (m / a) ^ a`, `a = x / y`.
    refine (TauCeti.Probability.measureReal_ge_le_rpow_mul_exp_of_mgf_le
      (div_nonneg hM (Real.rpow_nonneg hy.le t)) hmx (fun l hl ↦ (hpois l hl).1)
      fun l hl ↦ (hpois l hl).2).trans ?_
    rw [mul_comm]
    gcongr
    exact sub_le_self _ (div_nonneg hM (Real.rpow_nonneg hy.le t))
  · -- Otherwise the right side is at least `1`.
    refine measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hxy.le) ?_)
    exact Real.one_le_rpow ((one_le_div hxy).2 hmx.le) hxy.le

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
    have h := ((hid i).comp hg).integral_eq
    simp_rw [Function.comp_def, ← indicator_comp_right (X i), ← indicator_comp_right (X 0),
      Function.comp_def, preimage_ofPred_eq] at h
    rwa [← integral_indicator₀ (hs i), ← integral_indicator₀ (hs 0)]
  have h := measureReal_sum_ge_le_fukNagaev hindep (fun i ↦ (hid i).aemeasurable_fst)
    (Finset.range n) (y := y) hx ht
  simpa [hmom] using h

/-- **The Fuk–Nagaev inequality for a regularly varying tail.** Let `X 0, X 1, …` be independent
identically distributed nonnegative random variables whose tail `F((x, ∞))` is regularly varying
with index `-α`, `α < 1`, and let `γ` be real. There is `K > 0` such that, for every `n` and
`x > 0`, the probability that `X 0 + ⋯ + X (n - 1) ≥ x` while `X i ≤ γ x` for every `i < n` is at
most `e^{1/γ} (K n F((x, ∞)))^{1/γ}`. The bound has content for `γ > 0`; for `γ ≤ 0` the event is
empty. -/
theorem exists_measureReal_sum_range_ge_le_tailFn {X : ℕ → Ω → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) {α : ℝ} (hα : α < 1)
    (hF : TauCeti.IsRegularlyVarying (-α) (TauCeti.tailFn (P.map (X 0)))) (γ : ℝ) :
    ∃ K > 0, ∀ (n : ℕ) (x : ℝ), 0 < x →
      P.real {ω | x ≤ ∑ i ∈ Finset.range n, (X i ω : ℝ) ∧ ∀ i < n, (X i ω : ℝ) ≤ γ * x} ≤
        Real.exp γ⁻¹ * (K * n * TauCeti.tailFn (P.map (X 0)) x) ^ γ⁻¹ := by
  have := hindep.isProbabilityMeasure
  rcases le_or_gt γ 0 with hγ | hγ
  · refine ⟨1, one_pos, fun n x hx ↦ ?_⟩
    have h := measureReal_sum_ge_eq_zero_of_nonpos (P := P) (X := X) (Finset.range n) hx
      (mul_nonpos_of_nonpos_of_nonneg hγ hx.le)
    simp only [Finset.mem_range] at h
    rw [h, one_mul]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (mul_nonneg n.cast_nonneg (TauCeti.tailFn_nonneg _ x)) _)
  set F : Measure ℝ≥0 := P.map (X 0)
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  -- The truncated mean is dominated by the tail: `E[X 0; X 0 ≤ y] ≤ K₁ y F((y, ∞))`.
  obtain ⟨K₁, hK₁pos, hK₁⟩ := TauCeti.exists_setIntegral_rpow_le_mul_tailFn F hF hα
  have hmom : ∀ y > 0, ∫ ω in {ω | (X 0 ω : ℝ) ≤ y}, (X 0 ω : ℝ) ^ (1 : ℝ) ∂P ≤
      K₁ * y * TauCeti.tailFn F y := by
    intro y hy
    have hS : MeasurableSet {u : ℝ≥0 | (u : ℝ) ≤ y} :=
      measurableSet_le measurable_coe_nnreal_real measurable_const
    have h := hK₁ y hy
    rw [setIntegral_map hS (measurable_coe_nnreal_real.pow_const _).aestronglyMeasurable hX0,
      Real.rpow_one] at h
    exact h
  -- The tail at `γ x` is comparable with the tail at `x`: `F((γ x, ∞)) ≤ K₂ F((x, ∞))`.
  obtain ⟨K₂, hK₂pos, hratio⟩ := TauCeti.exists_tailFn_mul_le_mul_tailFn F hF hγ
  refine ⟨K₁ * γ * K₂, by positivity, fun n x hx ↦ ?_⟩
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
        ≤ n * (K₁ * (γ * x) * TauCeti.tailFn F (γ * x)) :=
          mul_le_mul_of_nonneg_left (hmom _ hγx) n.cast_nonneg
      _ ≤ n * (K₁ * (γ * x) * (K₂ * TauCeti.tailFn F x)) := by
          gcongr
          exact hratio x
      _ = K₁ * γ * K₂ * n * TauCeti.tailFn F x * x := by ring

end ProbabilityTheory.iIndepFun

namespace MeasureTheory.Measure

open TauCeti

/-- **The Fuk–Nagaev inequality for a truncated convolution power.** If the tail of `F` is regularly
varying with index `-α`, `α < 1`, then for every `γ ≥ 0` there is `C > 0` such that for every
`y > 0` and every `j`, the `j`-th convolution power of the restriction of `F` to `[0, γ y]` gives
`[y, ∞)` a mass at most `C (j F((y, ∞))) ^ (1 / γ)`, where `1 / 0 = 0`. -/
theorem exists_measureReal_convolutionPower_restrict_Iic_Ici_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    (γ : ℝ≥0) :
    ∃ C > 0, ∀ y : ℝ≥0, 0 < y → ∀ j : ℕ,
      ((F.restrict (Iic (γ * y))).convolutionPower j).real (Ici y) ≤
        C * (j * tailFn F y) ^ (γ⁻¹ : ℝ) := by
  -- Realize `F` as the law of the coordinates of a product space.
  have hiid := F.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  obtain ⟨K, hK, hle⟩ := hiid.iIndepFun.exists_measureReal_sum_range_ge_le_tailFn
    (fun n ↦ hiid.identDistrib n 0) hα ((hiid.map_eq 0).symm ▸ hF) γ
  rw [hiid.map_eq 0] at hle
  refine ⟨Real.exp (γ : ℝ)⁻¹ * K ^ (γ⁻¹ : ℝ), by positivity, fun y hy j ↦ ?_⟩
  have h := (hiid.iIndepFun.restrict (Finset.range j)).measure_sum_mem_and_forall_mem
    (fun i _ ↦ hiid.hasLaw i) (measurableSet_Ici (a := y)) (measurableSet_Iic (a := γ * y))
  rw [Finset.card_range] at h
  rw [measureReal_def, ← h, mul_assoc,
    ← Real.mul_rpow hK.le (mul_nonneg j.cast_nonneg (tailFn_nonneg F _)), ← mul_assoc K]
  simpa [measureReal_def, ← NNReal.coe_le_coe] using hle j y (NNReal.coe_pos.2 hy)

end MeasureTheory.Measure
