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
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.LpSeminorm.Exp
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Azuma-Hoeffding inequality

This file proves the Azuma-Hoeffding tail bound for a finite sum of bounded martingale
differences, on an arbitrary measurable space with a measure of total mass at most `1`. A
conditional form of Hoeffding's lemma bounds the conditional exponential moment of each bounded,
conditionally centered increment, using a chord bound and the two-point law rather than regular
conditional distributions. Induction on the partial sums then shows that the sum is sub-Gaussian,
and the Chernoff bound gives the tail.

In the sub-Gaussian bound for the sum
(`TauCeti.Probability.hasSubgaussianMGF_sum_range_of_predictable_mem_Icc`) the interval containing
an increment may depend on the past: only its width has to be constant. The tail bounds below are
stated for deterministic intervals. Only `hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`,
whose conclusion is Mathlib's kernel predicate, needs a standard Borel space.

## Main results

* `MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le` — Hoeffding's lemma in
  oscillation form: a real function of oscillation at most `C` on a probability space has centered
  exponential moment at most `exp ((C / 2) ^ 2 * t ^ 2 / 2)`;
* `TauCeti.Probability.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero` — conditional
  Hoeffding's lemma for an arbitrary interval;
* `MeasureTheory.Integrable.condExp_exp_mul_le` — the same bound on the conditional exponential
  moment without a standard Borel space, for an interval of constant width whose ends are known
  conditionally;
* `ProbabilityTheory.HasSubgaussianMGF.add_of_condExp_exp_mul_le` — adding a variable whose
  conditional exponential moments are those of a sub-Gaussian variable adds the variance proxies;
* `TauCeti.Probability.hasSubgaussianMGF_sum_range_of_predictable_mem_Icc` — the sum of martingale
  differences with values in predictable intervals of constant widths is sub-Gaussian;
* `TauCeti.Probability.measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences` — the
  one-sided Azuma-Hoeffding inequality with interval bounds;
* `TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences` — the
  one-sided Azuma-Hoeffding inequality for increments with `|Y i| ≤ b i`;
* `TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_mem_Icc_martingale_differences` — its
  two-sided interval-bounded form;
* `TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences` — the
  two-sided bounded-increment form.

## References

* K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku Mathematical Journal 19
  (1967), 357-367.
* C. McDiarmid, *On the method of bounded differences*, in *Surveys in Combinatorics*, 1989,
  London Math. Soc. Lecture Note Ser. 141, Cambridge Univ. Press (1989), 148-188.
* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, Lemma 3.7
  and Corollary 3.9 (intervals depending on the past).
* The statements for predictable intervals are adapted from LML
  (https://github.com/anhhuyalex/LML at commit 3e9c56282aa894f8ba05cd008cd6d399a2104501,
  Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/Moments/SubGaussian/AzumaPredictable.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal NNReal

namespace TauCeti.Probability

open MeasureTheory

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

/-- A conditionally centered random variable whose values lie in `[a, b]` is conditionally
sub-Gaussian with parameter `((‖b - a‖₊ / 2) ^ 2)`. -/
theorem hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero [StandardBorelSpace Ω]
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ} {a b : ℝ}
    (hX : Measurable[mΩ] X) (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b)
    (hmean : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖b - a‖₊ / 2) ^ 2) μ := by
  have hX_int : Integrable X μ := Integrable.of_mem_Icc a b hX.aemeasurable hbound
  have hmean_trim : μ[X | m] =ᵐ[μ.trim hm] 0 :=
    (stronglyMeasurable_condExp.ae_eq_trim_iff hm stronglyMeasurable_const).2 hmean
  have hzero_kernel :
      ∀ᵐ ω ∂μ.trim hm, ∫ y, X y ∂condExpKernel (mΩ := mΩ) μ m ω = 0 := by
    exact (condExp_ae_eq_trim_integral_condExpKernel (mΩ := mΩ) hm hX_int).symm.trans
      hmean_trim
  have hbound_kernel :
      ∀ᵐ ω ∂μ.trim hm, ∀ᵐ y ∂condExpKernel (mΩ := mΩ) μ m ω,
        X y ∈ Set.Icc a b := by
    have hcomp : condExpKernel (mΩ := mΩ) μ m ∘ₘ μ.trim hm = μ :=
      condExpKernel_comp_trim (mΩ := mΩ) hm
    apply Measure.ae_ae_of_ae_comp
    rw [hcomp]
    exact hbound
  -- The conditional predicate is the kernel-level sub-Gaussian bound.
  change Kernel.HasSubgaussianMGF X ((‖b - a‖₊ / 2) ^ 2)
    (condExpKernel (mΩ := mΩ) μ m) (μ.trim hm)
  refine Kernel.HasSubgaussianMGF.of_rat ?_ ?_
  · intro t
    rw [condExpKernel_comp_trim (mΩ := mΩ) hm]
    exact integrable_exp_mul_of_mem_Icc hX.aemeasurable hbound
  · intro q
    filter_upwards [hzero_kernel, hbound_kernel] with ω hzero hω
    have : IsProbabilityMeasure (condExpKernel (mΩ := mΩ) μ m ω) :=
      (inferInstance : IsMarkovKernel (condExpKernel (mΩ := mΩ) μ m)).isProbabilityMeasure ω
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      hX.aemeasurable hω hzero
    exact hsub.mgf_le q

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
    rwa [← neg_div_neg_eq, neg_sub, neg_sub, ← nnNorm_neg, neg_sub] at h
  rcases hle.eq_or_lt with rfl | hab
  · simp only [sub_self, div_zero]
    positivity
  · exact chord_exp_mul_le_exp_of_lt hab t

/-- A conditionally centered variable with values in `[A, A + c]`, where `A` is known conditionally,
satisfies `A ≤ 0 ≤ A + c`. -/
private theorem ae_zero_mem_Icc_of_condExp_eq_zero [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X A : Ω → ℝ} {c : ℝ} (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, 0 ∈ Set.Icc (A ω) (A ω + c) := by
  filter_upwards [hmean, hX.ae_le_condExp hm hA (hbound.mono fun _ h ↦ h.1),
    hX.condExp_ae_le hm (hA.add aestronglyMeasurable_const) (hbound.mono fun _ h ↦ h.2)]
    with ω h0 h1 h2
  rw [h0] at h1 h2
  exact ⟨h1, h2⟩

/-- A conditionally centered variable with values in `[A, A + c]`, where `A` is known conditionally,
has exponential moments at every rate, because it takes values in `[-c, c]`. -/
private theorem integrable_exp_mul_of_condExp_eq_zero [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X A : Ω → ℝ} {c : ℝ} (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * X ω)) μ := by
  refine integrable_exp_mul_of_mem_Icc (a := -c) (b := c) hX.aemeasurable ?_
  filter_upwards [hbound, ae_zero_mem_Icc_of_condExp_eq_zero (mΩ := mΩ) hm hX hA hbound hmean]
    with ω hω h
  exact ⟨(neg_le_iff_add_nonneg.2 h.2).trans hω.1, hω.2.trans (add_le_of_nonpos_left h.1)⟩

/-- The bound of `MeasureTheory.Integrable.condExp_exp_mul_le` for a finite measure and a
sub-σ-algebra. -/
private theorem condExp_exp_mul_le_of_isFiniteMeasure [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X A : Ω → ℝ} {c : ℝ} (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) (t : ℝ) :
    μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  have hA0 := ae_zero_mem_Icc_of_condExp_eq_zero (mΩ := mΩ) hm hX hA hbound hmean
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
    filter_upwards [hA0] with ω h
    have he {x : ℝ} (hx : |x| ≤ c) : exp (t * x) ≤ exp (|t| * c) := by
      simpa using exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le (c := t) (u := x) (v := 0)
        (by simpa using hx)
    have h1 := he (x := A ω) (abs_le.2 ⟨by linarith [h.2], h.1.trans hc.le⟩)
    have h2 := he (x := A ω + c) (abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [exp_pos (t * (A ω + c))],
      by linarith [exp_pos (t * A ω)]⟩) hc.le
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
    exact h
  filter_upwards [condExp_mono (m := m)
      (integrable_exp_mul_of_condExp_eq_zero (mΩ := mΩ) hm hX hA hbound hmean t)
      (hpint.add hsX) hchord, condExp_add hpint hsX m, condExp_of_aestronglyMeasurable' hm hp hpint,
    TauCeti.MeasureTheory.condExp_smul_eq_zero_of_condExp_eq_zero hs hsX hX hmean, hpb]
    with ω h1 h2 h3 h4 h5
  rw [h2, Pi.add_apply, h3, h4, Pi.zero_apply, add_zero] at h1
  exact h1.trans ((Real.le_norm_self _).trans h5)

/-- **Conditional Hoeffding's lemma on a predictable interval**, without regular conditional
distributions: the conditional exponential moment of a conditionally centered random variable with
values in `[A, A + c]`, where the end `A` is known conditionally and the width `c` is constant.
Neither `m ≤ mΩ` nor finiteness of `μ` is assumed. Without `m ≤ mΩ` the left side is `0` by
Mathlib's convention, so the inequality says nothing about a conditional moment. It is also `0`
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

/-- **Adding a conditionally sub-Gaussian variable.** Let `S` be sub-Gaussian and known
conditionally, and let `X` have exponential moments at every rate. If the conditional exponential
moments of `X` are at most `exp (w * t ^ 2 / 2)`, then `S + X` is sub-Gaussian and the variance
proxies add up. This is `ProbabilityTheory.HasSubgaussianMGF_add_of_HasCondSubgaussianMGF` without
a standard Borel space. -/
theorem _root_.ProbabilityTheory.HasSubgaussianMGF.add_of_condExp_exp_mul_le
    {m : MeasurableSpace Ω} {S X : Ω → ℝ} {v w : ℝ≥0} (hS : HasSubgaussianMGF S v μ) (hm : m ≤ mΩ)
    (hSm : AEStronglyMeasurable[m] S μ) (hX : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hXm : ∀ t, μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp (w * t ^ 2 / 2)) :
    HasSubgaussianMGF (fun ω ↦ S ω + X ω) (v + w) μ := by
  have : IsFiniteMeasure μ := @HasSubgaussianMGF.isFiniteMeasure Ω mΩ μ S v hS
  have hZ (t : ℝ) : AEStronglyMeasurable[m] (fun ω ↦ exp (t * S ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hSm.const_mul t)
  -- The product is at most the sum of the squares, which are exponentials at the rate `2 * t`.
  have hZW (t : ℝ) : Integrable (fun ω ↦ exp (t * S ω) * exp (t * X ω)) μ := by
    refine ((hS.integrable_exp_mul (2 * t)).add (hX (2 * t))).mono'
      (((hZ t).mono hm).mul (hX t).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    have hsq (x : ℝ) : exp (2 * t * x) = exp (t * x) ^ 2 := by rw [← exp_natCast_mul]; ring_nf
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, hsq, hsq]
    nlinarith [sq_nonneg (exp (t * S ω) - exp (t * X ω)), sq_nonneg (exp (t * S ω)),
      sq_nonneg (exp (t * X ω))]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [mul_add, exp_add] using hZW t
  · have hmul : mgf (fun ω ↦ S ω + X ω) μ t = ∫ ω, exp (t * S ω) * exp (t * X ω) ∂μ := by
      simp [mgf, mul_add, exp_add]
    rw [hmul]
    calc _ ≤ exp (w * t ^ 2 / 2) * ∫ ω, exp (t * S ω) ∂μ :=
          integral_mul_le_of_condExp_le hm (hZ t) (hS.integrable_exp_mul t) (hX t) (hZW t) <| by
            filter_upwards [hXm t] with ω hω
            rw [mul_comm _ (exp (t * S ω))]
            exact mul_le_mul_of_nonneg_left hω (exp_pos _).le
      _ ≤ exp (w * t ^ 2 / 2) * exp (v * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hS.mgf_le t) (exp_pos _).le
      _ = _ := by rw [← exp_add]; push_cast; ring_nf

/-- A conditionally centered increment on a predictable interval of width `c` adds `(c / 2) ^ 2` to
the variance proxy of a sub-Gaussian `m`-measurable random variable. -/
theorem _root_.ProbabilityTheory.HasSubgaussianMGF.add_of_condExp_eq_zero {m : MeasurableSpace Ω}
    {S X A : Ω → ℝ} {v : ℝ≥0} {c : ℝ} (hS : HasSubgaussianMGF S v μ) (hm : m ≤ mΩ)
    (hSm : AEStronglyMeasurable[m] S μ) (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ S ω + X ω) (v + (‖c‖₊ / 2) ^ 2) μ := by
  have : IsFiniteMeasure μ := @HasSubgaussianMGF.isFiniteMeasure Ω mΩ μ S v hS
  exact hS.add_of_condExp_exp_mul_le (mΩ := mΩ) hm hSm
    (integrable_exp_mul_of_condExp_eq_zero (mΩ := mΩ) hm hX hA hbound hmean) fun t ↦ by
      simpa using hX.condExp_exp_mul_le (mΩ := mΩ) hA hbound hmean t

/-- **Azuma-Hoeffding inequality with predictable intervals.** Let the increments `Y i`, `i < n`, be
integrable, with conditional mean zero at time `i` and values in `[A i, A i + c i]`, where the end
`A i` is known at time `i` and the width `c i` is constant. Let `Y i` be known at time `i + 1` for
`i < n - 1`; the last increment need not be. Then `∑ i < n, Y i` is sub-Gaussian with the sum of the
Hoeffding variance proxies `(c i / 2) ^ 2`. The measure may have any total mass at most `1`. -/
theorem hasSubgaussianMGF_sum_range_of_predictable_mem_Icc (hμ : μ Set.univ ≤ 1)
    {ℱ : Filtration ℕ mΩ} {Y A : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ (i + 1)] (Y i) μ) (hint : ∀ i < n, Integrable (Y i) μ)
    (hA : ∀ i < n, AEStronglyMeasurable[ℱ i] (A i) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (A i ω) (A i ω + c i))
    (hmean : ∀ i < n, μ[Y i | ℱ i] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, (‖c i‖₊ / 2) ^ 2) μ := by
  induction n with
  | zero => simpa using hμ
  | succ n hn =>
    have hS := hn (fun i hi ↦ hY i (by lia)) (fun i hi ↦ hint i (by lia))
      (fun i hi ↦ hA i (by lia)) (fun i hi ↦ hbound i (by lia)) fun i hi ↦ hmean i (by lia)
    have hSm : AEStronglyMeasurable[ℱ n] (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) μ := by
      -- `Finset.aestronglyMeasurable_fun_sum` is only stated for the σ-algebra of the measure.
      rw [← Finset.sum_fn]
      refine Finset.sum_induction _ (AEStronglyMeasurable[ℱ n] · μ) (fun _ _ ↦ .add)
        aestronglyMeasurable_zero fun i hi ↦ ?_
      have hi := Finset.mem_range.1 hi
      exact (hY i (by lia)).mono (ℱ.mono hi)
    simp_rw [Finset.sum_range_succ _ n]
    exact hS.add_of_condExp_eq_zero (mΩ := mΩ) (ℱ.le n) hSm
      (hint n n.lt_succ_self) (hA n n.lt_succ_self) (hbound n n.lt_succ_self)
      (hmean n n.lt_succ_self)

/-- A sum of conditionally centered bounded increments is sub-Gaussian with the sum of the
Hoeffding variance proxies. The last increment need only be almost everywhere measurable, and the
measure may have any total mass at most `1`. -/
theorem hasSubgaussianMGF_sum_range_of_mem_Icc (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : ∀ i < n, AEMeasurable (Y i) μ) (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hmean0 : 0 < n → ∫ ω, Y 0 ω ∂μ = 0) (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, (‖b i - a i‖₊ / 2) ^ 2) μ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  -- Shift the filtration by one step and start it at the trivial σ-algebra.
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun i ↦ Nat.casesOn i ⊥ ℱ
      mono' := monotone_nat_of_le_succ fun i ↦ by
        cases i with
        | zero => exact bot_le
        | succ i => exact ℱ.mono i.le_succ
      le' := fun i ↦ by
        cases i with
        | zero => exact bot_le
        | succ i => exact ℱ.le i }
  have h𝒢0 : 𝒢 0 = ⊥ := rfl
  have h𝒢 (i : ℕ) : 𝒢 (i + 1) = ℱ i := rfl
  refine hasSubgaussianMGF_sum_range_of_predictable_mem_Icc hμ (ℱ := 𝒢) (A := fun i _ ↦ a i)
    (c := fun i ↦ b i - a i) n (fun i hi ↦ ?_)
    (fun i hi ↦ .of_mem_Icc (a i) (b i) (hYm i hi) (hbound i hi))
    (fun _ _ ↦ aestronglyMeasurable_const) (fun i hi ↦ ?_) fun i hi ↦ ?_
  · rw [h𝒢]
    exact hY i hi
  · simpa only [add_sub_cancel] using hbound i hi
  · cases i with
    | zero =>
      rw [h𝒢0]
      filter_upwards [condExp_bot_ae_eq (μ := μ) (Y 0)] with ω h
      rw [h, hmean0 hi, smul_zero, Pi.zero_apply]
    | succ i =>
      rw [h𝒢]
      exact hmean i (by lia)

/-- **Azuma-Hoeffding inequality for interval-bounded martingale differences.** Let `Y i`, `i < n`,
be conditionally centered increments in `[a i, b i]` almost surely, each known at time `i` except
possibly the last one, on a space of total mass at most `1`. Then the upper tail is bounded using
Hoeffding's variance proxy `∑ i < n, ((‖b i - a i‖₊ / 2) ^ 2)`. -/
theorem measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
    (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : ∀ i < n, AEMeasurable (Y i) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hmean0 : 0 < n → ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      exp (-ε ^ 2 /
        (2 * ∑ i ∈ Finset.range n, ((‖b i - a i‖₊ / 2) ^ 2 : ℝ))) := by
  simpa using
    (hasSubgaussianMGF_sum_range_of_mem_Icc hμ n hY hYm hbound hmean0 hmean).measure_ge_le hε

/-- **Azuma-Hoeffding inequality.** Let `Y i`, `i < n`, be martingale differences with `|Y i| ≤ b i`
almost surely, mean zero at time zero, and conditional mean zero at each later step. Each of them is
known at time `i`, except possibly the last one, and the total mass is at most `1`. Then the upper
tail of the sum is bounded by `exp (-ε ^ 2 / (2 * ∑ i < n, b i ^ 2))`. -/
theorem measureReal_sum_range_ge_le_of_bounded_martingale_differences
    (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0}
    (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : ∀ i < n, AEMeasurable (Y i) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean0 : 0 < n → ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2)) := by
  have hIcc : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-(b i : ℝ)) (b i : ℝ) := by
    intro i hi
    filter_upwards [hbound i hi] with ω hω
    exact abs_le.mp hω
  have hterm (i : ℕ) :
      ((‖(b i : ℝ) - -(b i : ℝ)‖₊ / 2) ^ 2 : ℝ) = (b i : ℝ) ^ 2 := by
    simp only [coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add]
    rw [abs_of_nonneg (by positivity : 0 ≤ (b i : ℝ) + (b i : ℝ))]
    ring
  have hbound' := measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
      (a := fun i => -(b i : ℝ)) (b := fun i => (b i : ℝ))
      hμ n hY hYm hIcc hmean0 hmean hε
  simp_rw [hterm] at hbound'
  exact hbound'

/-- **Two-sided Azuma-Hoeffding inequality for interval-bounded martingale differences.** Under
the assumptions of the one-sided interval theorem, the absolute value of the sum exceeds `ε` with
probability at most twice its one-sided bound. -/
theorem measureReal_abs_sum_range_ge_le_of_mem_Icc_martingale_differences
    (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : ∀ i < n, AEMeasurable (Y i) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hmean0 : 0 < n → ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * exp (-ε ^ 2 /
        (2 * ∑ i ∈ Finset.range n, ((‖b i - a i‖₊ / 2) ^ 2 : ℝ))) := by
  have hneg_bound : ∀ i < n, ∀ᵐ ω ∂μ, -Y i ω ∈ Set.Icc (-b i) (-a i) := by
    intro i hi
    filter_upwards [hbound i hi] with ω hω
    exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have hneg_mean0 (hn : 0 < n) : ∫ ω, -Y 0 ω ∂μ = 0 := by
    rw [integral_neg, hmean0 hn, neg_zero]
  have hneg_mean : ∀ i < n - 1, μ[-Y (i + 1) | ℱ i] =ᵐ[μ] 0 := by
    intro i hi
    calc
      μ[-Y (i + 1) | ℱ i] =ᵐ[μ] -μ[Y (i + 1) | ℱ i] := condExp_neg _ _
      _ =ᵐ[μ] 0 := by simpa using (hmean i hi).neg
  have hupper := measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
    hμ n hY hYm hbound hmean0 hmean hε
  have hlower := measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
    (a := fun i => -b i) (b := fun i => -a i)
    hμ n (fun i hi ↦ (hY i hi).neg) (fun i hi ↦ (hYm i hi).neg) hneg_bound hneg_mean0 hneg_mean hε
  have hwidth (i : ℕ) : abs (-a i + b i) = abs (b i - a i) := by
    congr 1
    ring
  have hlower' :
      μ.real {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω} ≤
        exp (-ε ^ 2 /
          (2 * ∑ i ∈ Finset.range n, ((‖b i - a i‖₊ / 2) ^ 2 : ℝ))) := by
    simpa [hwidth] using hlower
  calc
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|}
      ≤ μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} +
          μ.real {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ _ := (add_le_add hupper hlower').trans (le_of_eq (by ring))

/-- **Two-sided Azuma-Hoeffding inequality.** Under the assumptions of
`measureReal_sum_range_ge_le_of_bounded_martingale_differences`, the absolute value of the sum
exceeds `ε` with probability at most twice the one-sided bound. -/
theorem measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
    (hμ : μ Set.univ ≤ 1) {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0}
    (n : ℕ) (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ i] (Y i) μ)
    (hYm : ∀ i < n, AEMeasurable (Y i) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean0 : 0 < n → ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2)) := by
  have hIcc : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-(b i : ℝ)) (b i : ℝ) := by
    intro i hi
    filter_upwards [hbound i hi] with ω hω
    exact abs_le.mp hω
  have hterm (i : ℕ) :
      ((‖(b i : ℝ) - -(b i : ℝ)‖₊ / 2) ^ 2 : ℝ) = (b i : ℝ) ^ 2 := by
    simp only [coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add]
    rw [abs_of_nonneg (by positivity : 0 ≤ (b i : ℝ) + (b i : ℝ))]
    ring
  have hbound' := measureReal_abs_sum_range_ge_le_of_mem_Icc_martingale_differences
    (a := fun i => -(b i : ℝ)) (b := fun i => (b i : ℝ))
    hμ n hY hYm hIcc hmean0 hmean hε
  simp_rw [hterm] at hbound'
  exact hbound'

end TauCeti.Probability
