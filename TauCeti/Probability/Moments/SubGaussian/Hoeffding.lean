/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Algebra.Order.Group.Bounds
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Bounded
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.LpSeminorm.Exp
import TauCeti.MeasureTheory.Function.SpecialFunctions.ExpChord
import TauCeti.Probability.Moments.SubGaussian.Basic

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
* `Real.expChordIntercept_le_exp`: the same bound for the intercept of the chord, `a = b` and
  `b < a` included.
* `MeasureTheory.Integrable.condExp_exp_mul_le`: the conditional exponential moment of an integrable
  and conditionally centered variable with values in `[A, A + c]`, where `A` is known conditionally,
  is at most `exp ((|c| / 2) ^ 2 * t ^ 2 / 2)` at the rate `t`.
* `TauCeti.Probability.integrable_exp_mul_of_mem_Icc_of_condExp_eq_zero`: such a variable has
  exponential moments at every rate, on a finite measure space.
* `TauCeti.Probability.hasCondSubgaussianMGF_of_predictable_mem_Icc_of_condExp_eq_zero`: the
  conditional lemma for Mathlib's kernel predicate, on a standard Borel space with a finite measure,
  and `TauCeti.Probability.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`, its case of a fixed
  interval.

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
  set A : ℝ := ⨅ a, X a
  have hmem (a : β) : X a ∈ Set.Icc A (A + C) := TauCeti.mem_Icc_iInf_of_abs_sub_le hosc a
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

/-- The intercept of the chord of `x ↦ exp (t * x)` over `[a, b]` is at most
`exp (((b - a) / 2) ^ 2 * t ^ 2 / 2)`, for all real `a`, `b` and `t`. -/
theorem _root_.Real.expChordIntercept_le_exp (t a b : ℝ) :
    expChordIntercept t a b ≤ exp ((‖b - a‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [expChordIntercept_of_lt h]
    exact chord_exp_mul_le_exp a b t
  · refine le_trans ?_ (one_le_exp (by positivity))
    have h := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (t * a)) (exp_pos (t * a)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    rw [expChordIntercept_self]
    linarith only [h]
  · rw [expChordIntercept_of_gt h]
    positivity

/-- On a finite measure space, an integrable and conditionally centered variable with values in
`[A, A + c]`, where `A` is known conditionally, has exponential moments at every rate, because it
takes values in `[-c, c]`. -/
theorem integrable_exp_mul_of_mem_Icc_of_condExp_eq_zero [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X A : Ω → ℝ} {c : ℝ} (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * X ω)) μ := by
  refine integrable_exp_mul_of_mem_Icc (a := -c) (b := c) hX.aemeasurable ?_
  filter_upwards [hX.abs_sub_condExp_le hm hA (hA.add aestronglyMeasurable_const) hbound, hmean]
    with ω h h0
  rw [h0, Pi.zero_apply, sub_zero, Pi.add_apply, add_sub_cancel_left] at h
  exact abs_le.1 h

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
  -- The chord of `x ↦ exp (t * x)` over `[A, A + c]` is `p + s * x`, with `p` and `s` bounded and
  -- known conditionally.
  let p : Ω → ℝ := fun ω ↦ expChordIntercept t (A ω) (A ω + c)
  let s : Ω → ℝ := fun ω ↦ expChordSlope t (A ω) (A ω + c)
  have hs : AEStronglyMeasurable[m] s μ := by
    obtain ⟨A', hA', h⟩ := hA
    exact ⟨fun ω ↦ expChordSlope t (A' ω) (A' ω + c), (Measurable.expChordSlope measurable_const
      hA'.measurable (hA'.measurable.add_const c)).stronglyMeasurable,
      h.mono fun ω h ↦ by simp only [s, h]⟩
  have hp : AEStronglyMeasurable[m] p μ := by
    obtain ⟨A', hA', h⟩ := hA
    exact ⟨fun ω ↦ expChordIntercept t (A' ω) (A' ω + c), (Measurable.expChordIntercept
      measurable_const hA'.measurable (hA'.measurable.add_const c)).stronglyMeasurable,
      h.mono fun ω h ↦ by simp only [p, h]⟩
  have hsb : ∀ᵐ ω ∂μ, ‖s ω‖ ≤ |t| * exp (|t| * c) := by
    filter_upwards [hA0] with ω h
    have he {x : ℝ} (hx : |x| ≤ c) : t * x ≤ |t| * c :=
      (le_abs_self _).trans ((abs_mul t x).trans_le (mul_le_mul_of_nonneg_left hx (abs_nonneg t)))
    refine (abs_expChordSlope_le _ _ _).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (max_le (he ?_) (he ?_))) (abs_nonneg t))
    · exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1, h.2]⟩
    · exact abs_le.2 ⟨by linarith [h.1, h.2], by linarith [h.1]⟩
  have hpX : ∀ᵐ ω ∂μ, exp (t * X ω) ≤ p ω + s ω * X ω := hbound.mono fun ω h ↦
    (exp_mul_le_add_mul_and_add_mul_le_exp_mul t (A ω) (A ω + c) (X ω)).1 h.1 h.2
  have hpb : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
    filter_upwards [hA0] with ω h
    have h1 := (exp_mul_le_add_mul_and_add_mul_le_exp_mul t (A ω) (A ω + c) 0).1 h.1 h.2
    rw [mul_zero, mul_zero, add_zero] at h1
    rw [Real.norm_of_nonneg ((exp_pos 0).le.trans h1)]
    simpa only [add_sub_cancel_left] using expChordIntercept_le_exp t (A ω) (A ω + c)
  have hpint : Integrable p μ := .of_bound (hp.mono hm) _ hpb
  have hsX : Integrable (s • X) μ := hX.bdd_mul (hs.mono hm) hsb
  filter_upwards [condExp_mono (m := m)
      (integrable_exp_mul_of_mem_Icc_of_condExp_eq_zero (mΩ := mΩ) hm hX hA hbound hmean t)
      (hpint.add hsX) hpX, condExp_add hpint hsX m, condExp_of_aestronglyMeasurable' hm hp hpint,
    TauCeti.MeasureTheory.condExp_smul_eq_zero_of_condExp_eq_zero hs hsX hX hmean, hpb]
    with ω h1 h2 h3 h4 h5
  simp only [h2, Pi.add_apply, h3, h4, Pi.zero_apply, add_zero] at h1
  exact h1.trans ((Real.le_norm_self _).trans h5)

/-- **Conditional Hoeffding's lemma on a predictable interval**, without regular conditional
distributions: the conditional exponential moment of an integrable, conditionally centered random
variable with values in `[A, A + c]`, where the end `A` is known conditionally and the width `c` is
constant, is at most `exp ((|c| / 2) ^ 2 * t ^ 2 / 2)` at every rate `t`, almost everywhere. Neither
`m ≤ mΩ` nor finiteness of `μ` is assumed. Without `m ≤ mΩ` the left side is `0` by Mathlib's
convention, so the inequality says nothing about a conditional moment. It is also `0` when `μ` is
infinite, because `exp (t X)` is then not integrable. -/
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

/-- **Conditional Hoeffding's lemma for Mathlib's kernel predicate, on a predictable interval.** On
a standard Borel space with a finite measure, an integrable and conditionally centered random
variable with values in `[A, A + c]`, where the end `A` is known conditionally and the width `c` is
constant, is conditionally sub-Gaussian with parameter `(‖c‖₊ / 2) ^ 2`. -/
theorem hasCondSubgaussianMGF_of_predictable_mem_Icc_of_condExp_eq_zero [StandardBorelSpace Ω]
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X A : Ω → ℝ} {c : ℝ}
    (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖c‖₊ / 2) ^ 2) μ :=
  hasCondSubgaussianMGF_iff_condExp_exp_mul_le.2
    ⟨integrable_exp_mul_of_mem_Icc_of_condExp_eq_zero (mΩ := mΩ) hm hX hA hbound hmean,
      fun t ↦ by simpa using hX.condExp_exp_mul_le (mΩ := mΩ) hA hbound hmean t⟩

/-- An almost everywhere measurable and conditionally centered random variable whose values lie in
`[a, b]` is conditionally sub-Gaussian with parameter `(‖b - a‖₊ / 2) ^ 2`, on a standard Borel
space with a finite measure. -/
theorem hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero [StandardBorelSpace Ω]
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ} {a b : ℝ}
    (hX : AEMeasurable X μ) (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hmean : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖b - a‖₊ / 2) ^ 2) μ :=
  hasCondSubgaussianMGF_of_predictable_mem_Icc_of_condExp_eq_zero (mΩ := mΩ) hm (A := fun _ ↦ a)
    (.of_mem_Icc a b hX hbound) aestronglyMeasurable_const
    (by simpa only [add_sub_cancel] using hbound) hmean

end TauCeti.Probability
