/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Bounded
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.LpSeminorm.Exp

/-!
# Hoeffding's lemma: oscillation and conditional forms

Mathlib has Hoeffding's lemma for a random variable with values in a fixed interval. This file adds
a form for a function of bounded oscillation, and conditional forms. The conditional exponential
moment of an integrable, conditionally centered random variable is bounded when its values lie in an
interval of constant width whose end is known conditionally. The proof compares the exponential with
its chord over the interval, and then uses the two-point law on the ends, rather than regular
conditional distributions. So it needs no standard Borel space.

## Main results

* `MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le`: Hoeffding's lemma in
  oscillation form: an almost everywhere measurable real function of oscillation at most `C` on a
  probability space has centered exponential moment at most `exp ((C / 2) ^ 2 * t ^ 2 / 2)`.
* `Real.chord_exp_mul_le_exp`: the value at `0` of the chord of `x ↦ exp (t * x)` over `[a, b]` is
  at most `exp (((b - a) / 2) ^ 2 * t ^ 2 / 2)`.
* `MeasureTheory.Integrable.condExp_exp_mul_le`: the conditional exponential moment of an integrable
  and conditionally centered variable with values in `[A, A + c]`, where `A` is known conditionally.
* `TauCeti.Probability.integrable_exp_mul_of_mem_Icc_of_condExp_eq_zero`: such a variable has
  exponential moments at every rate, on a finite measure space.
* `TauCeti.Probability.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`: the conditional lemma
  for a fixed interval and Mathlib's kernel predicate, on a standard Borel space with a finite
  measure.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, Lemma 3.7
  (intervals depending on the past).
* The conditional lemma for intervals known conditionally is adapted from LML
  (https://github.com/anhhuyalex/LML at commit 3e9c56282aa894f8ba05cd008cd6d399a2104501,
  Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/Moments/SubGaussian/AzumaPredictable.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **Hoeffding's lemma, oscillation form.** If an almost everywhere measurable real function on a
probability space has oscillation at most `C`, then its centered exponential moment is at most
`exp ((C / 2) ^ 2 * t ^ 2 / 2)`. -/
theorem _root_.MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] {X : β → ℝ}
    (hX : AEMeasurable X ν) {C : ℝ} (hosc : ∀ a a', |X a - X a'| ≤ C) (t : ℝ) :
    ∫ a, Real.exp (t * (X a - ∫ a', X a' ∂ν)) ∂ν ≤ Real.exp ((C / 2) ^ 2 * t ^ 2 / 2) := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ν
  have hC : 0 ≤ C := (abs_nonneg _).trans (hosc (Classical.arbitrary β) (Classical.arbitrary β))
  set A : ℝ := sInf (Set.range X)
  have hbdd : BddBelow (Set.range X) := by
    refine ⟨X (Classical.arbitrary β) - C, ?_⟩
    rintro _ ⟨a, rfl⟩
    have := hosc (Classical.arbitrary β) a
    rw [abs_sub_le_iff] at this
    linarith [this.1]
  have hmem : ∀ a, X a ∈ Set.Icc A (A + C) := by
    intro a
    refine ⟨csInf_le hbdd ⟨a, rfl⟩, ?_⟩
    have hle : A ≥ X a - C := by
      apply le_csInf (Set.range_nonempty X)
      rintro _ ⟨a', rfl⟩
      have := hosc a a'
      rw [abs_sub_le_iff] at this
      linarith [this.1]
    linarith
  have hml := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := ν)
    hX (ae_of_all _ hmem)).mgf_le t
  have hexp : ((((‖(A + C) - A‖₊ / 2) ^ 2 : NNReal) : ℝ)) = (C / 2) ^ 2 := by
    rw [add_sub_cancel_left, Real.nnNorm_of_nonneg hC]
    push_cast
    ring
  rw [ProbabilityTheory.mgf, hexp] at hml
  exact hml

/-- The chord value `(b e^{ta} - a e^{tb}) / (b - a)` is at most `exp (((b - a) / 2) ^ 2 t ^ 2 / 2)`
for `a < b` with `a ≤ 0 ≤ b`, by Hoeffding's lemma applied to the mean-zero two-point law on
`{a, b}`. -/
private theorem chord_exp_mul_le_exp_of_nonpos_of_nonneg {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hab : a < b) (t : ℝ) :
    (b * exp (t * a) - a * exp (t * b)) / (b - a) ≤ exp ((‖b - a‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hp : b / (b - a) ∈ unitInterval :=
    ⟨div_nonneg hb hba.le, (div_le_one hba).2 (by linarith)⟩
  have hq : 1 - b / (b - a) = -a / (b - a) := by field_simp; ring
  have hI (f : ℝ → ℝ) : ∫ x, f x ∂bernoulliMeasure a b ⟨b / (b - a), hp⟩ =
      b / (b - a) * f a + -a / (b - a) * f b := by
    rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul, hq]
  have hae : ∀ᵐ x ∂bernoulliMeasure a b ⟨b / (b - a), hp⟩, id x ∈ Set.Icc a b :=
    ae_iff.2 (bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl
      (by simp [ha.trans hb]) (by simp [hab.le]))
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := id) (a := a) (b := b)
    aemeasurable_id hae (by
      rw [hI id]
      simp only [id]
      field_simp
      ring)
  have := hsub.mgf_le t
  simp only [mgf, id, hI] at this
  convert this using 2
  · field_simp; ring_nf
  · push_cast; rfl

/-- The chord value `(b e^{ta} - a e^{tb}) / (b - a)` is at most `exp (((b - a) / 2) ^ 2 t ^ 2 / 2)`
for `a < b`: for `a ≤ 0 ≤ b` by Hoeffding's lemma, and when `0` lies outside `[a, b]` already by
`1` (`Real.chord_exp_mul_le_one`). -/
private theorem chord_exp_mul_le_exp_of_lt {a b : ℝ} (hab : a < b) (t : ℝ) :
    (b * exp (t * a) - a * exp (t * b)) / (b - a) ≤ exp ((‖b - a‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  by_cases h : a ≤ 0 ∧ 0 ≤ b
  · exact chord_exp_mul_le_exp_of_nonpos_of_nonneg h.1 h.2 hab t
  · refine (chord_exp_mul_le_one ?_ t).trans (one_le_exp (by positivity))
    rcases not_and_or.1 h with ha | hb
    · have ha := not_le.1 ha
      exact mul_nonneg ha.le (ha.trans hab).le
    · have hb := not_le.1 hb
      exact mul_nonneg_of_nonpos_of_nonpos (hab.le.trans hb.le) hb.le

/-- The chord value `(b e^{ta} - a e^{tb}) / (b - a)` is at most `exp (((b - a) / 2) ^ 2 t ^ 2 / 2)`
for all real `a`, `b` and `t`: for `a ≤ 0 ≤ b` by Hoeffding's lemma applied to the mean-zero
two-point law on `{a, b}`, and when `0` lies outside the interval between them already by `1` and
convexity of `exp`. For `a = b` the left side is `0 / 0 = 0`. -/
theorem _root_.Real.chord_exp_mul_le_exp (a b t : ℝ) :
    (b * exp (t * a) - a * exp (t * b)) / (b - a) ≤ exp ((‖b - a‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  wlog hle : a ≤ b generalizing a b
  · have h := this b a (not_le.1 hle).le
    rw [← neg_div_neg_eq, neg_sub, neg_sub] at h
    rwa [← nnNorm_neg, neg_sub] at h
  rcases hle.eq_or_lt with rfl | hab
  · simp only [sub_self, div_zero]
    positivity
  · exact chord_exp_mul_le_exp_of_lt hab t

/-- On a finite measure space, an integrable and conditionally centered variable with values in
`[A, A + c]`, where `A` is known conditionally, has exponential moments at every rate, because it
takes values in `[-c, c]`. -/
theorem integrable_exp_mul_of_mem_Icc_of_condExp_eq_zero [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X A : Ω → ℝ} {c : ℝ} (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * X ω)) μ := by
  refine integrable_exp_mul_of_mem_Icc (a := -c) (b := c) hX.aemeasurable ?_
  filter_upwards [hX.abs_sub_condExp_le hm hA hbound, hmean] with ω h h0
  rw [h0, Pi.zero_apply, sub_zero] at h
  exact abs_le.1 h

/-- The slope of the chord of `x ↦ exp (t * x)` over an interval `[a, a + c]` that contains `0` is
at most `exp (|t| * c) / c` in absolute value. -/
private theorem abs_exp_sub_exp_div_le {a c : ℝ} (h : 0 ∈ Set.Icc a (a + c)) (t : ℝ) :
    |(exp (t * (a + c)) - exp (t * a)) / c| ≤ exp (|t| * c) / c := by
  have hc : 0 ≤ c := by linarith [h.1, h.2]
  have he {x : ℝ} (hx : |x| ≤ c) : exp (t * x) ≤ exp (|t| * c) := by
    simpa using exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le (c := t) (u := x) (v := 0)
      (by simpa using hx)
  have h1 := he (x := a) (abs_le.2 ⟨by linarith [h.2], h.1.trans hc⟩)
  have h2 := he (x := a + c) (abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩)
  rw [abs_div, abs_of_nonneg hc]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [exp_pos (t * (a + c))],
    by linarith [exp_pos (t * a)]⟩) hc

/-- The bound of `MeasureTheory.Integrable.condExp_exp_mul_le` for a finite measure and a
sub-σ-algebra. -/
private theorem condExp_exp_mul_le_of_isFiniteMeasure [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X A : Ω → ℝ} {c : ℝ} (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) (t : ℝ) :
    μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  have hA0 : ∀ᵐ ω ∂μ, 0 ∈ Set.Icc (A ω) (A ω + c) := by
    filter_upwards [hmean, hX.condExp_mem_Icc hm hA (hA.add aestronglyMeasurable_const) hbound]
      with ω h0 h
    rwa [h0] at h
  rcases le_or_gt c 0 with hc | hc
  · have hX0 : ∀ᵐ ω ∂μ, exp (t * X ω) = 1 := by
      filter_upwards [hbound, hA0] with ω hω h0
      rw [exp_eq_one_iff, mul_eq_zero]
      exact Or.inr (by linarith [hω.1, hω.2, h0.1, h0.2])
    refine (condExp_congr_ae hX0).trans_le ?_
    rw [condExp_const hm]
    exact .of_forall fun _ ↦ one_le_exp (by positivity)
  -- The chord of `x ↦ exp (t * x)` over `[A, A + c]` is `p + s * x`, with `p` and `s` bounded and
  -- known conditionally.
  let p : Ω → ℝ := fun ω ↦ ((A ω + c) * exp (t * A ω) - A ω * exp (t * (A ω + c))) / c
  let s : Ω → ℝ := fun ω ↦ (exp (t * (A ω + c)) - exp (t * A ω)) / c
  have hs : AEStronglyMeasurable[m] s μ :=
    (show Continuous fun a : ℝ ↦ (exp (t * (a + c)) - exp (t * a)) / c by fun_prop)
      |>.comp_aestronglyMeasurable hA
  have hp : AEStronglyMeasurable[m] p μ :=
    (show Continuous fun a : ℝ ↦ ((a + c) * exp (t * a) - a * exp (t * (a + c))) / c by fun_prop)
      |>.comp_aestronglyMeasurable hA
  have hsb : ∀ᵐ ω ∂μ, ‖s ω‖ ≤ exp (|t| * c) / c := by
    filter_upwards [hA0] with ω h using abs_exp_sub_exp_div_le h t
  have hpb : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
    filter_upwards [hA0] with ω h
    have h1 : 0 ≤ p ω := div_nonneg (sub_nonneg.2 <|
      (mul_nonpos_of_nonpos_of_nonneg h.1 (exp_pos _).le).trans
        (mul_nonneg h.2 (exp_pos _).le)) hc.le
    rw [Real.norm_of_nonneg h1]
    simpa only [add_sub_cancel_left] using chord_exp_mul_le_exp (A ω) (A ω + c) t
  have hpint : Integrable p μ := .of_bound (hp.mono hm) _ hpb
  have hsX : Integrable (s • X) μ := hX.bdd_mul (hs.mono hm) hsb
  have hchord : (fun ω ↦ exp (t * X ω)) ≤ᵐ[μ] p + s • X := by
    filter_upwards [hbound] with ω hω
    have h := exp_mul_le_add_mul (lt_add_of_pos_right (A ω) hc) hω t
    rw [add_sub_cancel_left] at h
    rwa [Pi.add_apply, Pi.smul_apply', smul_eq_mul]
  filter_upwards [condExp_mono (m := m)
      (integrable_exp_mul_of_mem_Icc_of_condExp_eq_zero (mΩ := mΩ) hm hX hA hbound hmean t)
      (hpint.add hsX) hchord, condExp_add hpint hsX m, condExp_of_aestronglyMeasurable' hm hp hpint,
    TauCeti.MeasureTheory.condExp_smul_eq_zero_of_condExp_eq_zero hs hsX hX hmean, hpb]
    with ω h1 h2 h3 h4 h5
  simp only [h2, Pi.add_apply, h3, h4, Pi.zero_apply, add_zero] at h1
  exact h1.trans ((Real.le_norm_self _).trans h5)

/-- **Conditional Hoeffding's lemma on a predictable interval**, without regular conditional
distributions: the conditional exponential moment of an integrable, conditionally centered random
variable with values in `[A, A + c]`, where the end `A` is known conditionally and the width `c` is
constant. Neither `m ≤ mΩ` nor finiteness of `μ` is assumed. Without `m ≤ mΩ` the left side is `0`
by Mathlib's convention, so the inequality says nothing about a conditional moment. It is also `0`
when `μ` is infinite, because `exp (t X)` is then not integrable. -/
theorem _root_.MeasureTheory.Integrable.condExp_exp_mul_le {m : MeasurableSpace Ω} {X A : Ω → ℝ}
    {c : ℝ} (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) (t : ℝ) :
    μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  -- Unless `m ≤ mΩ` and `exp (t X)` is integrable, the left side is `0`.
  by_cases hm : m ≤ mΩ; swap
  · rw [condExp_of_not_le hm]; exact .of_forall fun _ ↦ (exp_pos _).le
  by_cases hexp : Integrable (fun ω ↦ exp (t * X ω)) μ; swap
  · rw [condExp_of_not_integrable hexp]; exact .of_forall fun _ ↦ (exp_pos _).le
  have := (memLp_one_iff_integrable.2 hX).isFiniteMeasure_of_integrable_exp_mul one_ne_zero
    hexp
  exact condExp_exp_mul_le_of_isFiniteMeasure (mΩ := mΩ) hm hX hA hbound hmean t

/-- An almost everywhere measurable and conditionally centered random variable whose values lie in
`[a, b]` is conditionally sub-Gaussian with parameter `(‖b - a‖₊ / 2) ^ 2`, on a standard Borel
space with a finite measure. -/
theorem hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero [StandardBorelSpace Ω]
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ} {a b : ℝ}
    (hX : AEMeasurable X μ) (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hmean : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖b - a‖₊ / 2) ^ 2) μ := by
  have hint (t : ℝ) : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX hbound
  rw [HasCondSubgaussianMGF]
  refine Kernel.HasSubgaussianMGF.of_rat (fun t ↦ ?_) fun q ↦ ?_
  · rw [condExpKernel_comp_trim (mΩ := mΩ) hm]
    exact hint t
  · have h := (Integrable.of_mem_Icc a b hX hbound).condExp_exp_mul_le (mΩ := mΩ) (m := m)
      (A := fun _ ↦ a) (c := b - a) aestronglyMeasurable_const
      (by simpa only [add_sub_cancel] using hbound) hmean q
    filter_upwards [condExp_ae_eq_trim_integral_condExpKernel (mΩ := mΩ) hm (hint q),
      (stronglyMeasurable_condExp.ae_le_trim_iff hm stronglyMeasurable_const).2 h] with ω h1 h2
    rw [h1] at h2
    simpa [mgf] using h2

end TauCeti.Probability
