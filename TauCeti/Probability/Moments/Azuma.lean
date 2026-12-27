/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Azuma-Hoeffding inequality

This file proves the Azuma-Hoeffding tail bound for a finite sum of bounded martingale
differences, on an arbitrary probability space. A conditional form of Hoeffding's lemma bounds the
conditional exponential moment of each bounded, conditionally centered increment, using a chord
bound and the two-point law rather than regular conditional distributions. Induction on the
partial sums then shows that the sum is sub-Gaussian, and the Chernoff bound gives the tail.
The interval containing an increment may depend on the past: only its width has to be constant.
Only `hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`, whose conclusion is Mathlib's kernel
predicate, needs a standard Borel space.

## Main results

* `MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le` — Hoeffding's lemma in
  oscillation form: a real function of oscillation at most `C` on a probability space has centered
  exponential moment at most `exp ((C / 2) ^ 2 * t ^ 2 / 2)`;
* `TauCeti.Probability.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero` — conditional
  Hoeffding's lemma for an arbitrary interval;
* `TauCeti.Probability.condExp_exp_mul_le` — the same bound on the conditional exponential moment
  without a standard Borel space, for an interval of constant width whose ends are known
  conditionally;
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

/-- The exponential of `t * x` is at most `exp (|t| * c)` when `|x| ≤ c`. -/
private theorem exp_mul_le_exp_abs_mul {x c : ℝ} (hx : |x| ≤ c) (t : ℝ) :
    exp (t * x) ≤ exp (|t| * c) :=
  exp_le_exp.2 <| (le_abs_self _).trans <|
    (abs_mul t x).trans_le (mul_le_mul_of_nonneg_left hx (abs_nonneg t))

/-- A conditionally centered variable with values in `[A, A + c]`, where `A` is known conditionally,
satisfies `-c ≤ A ≤ 0`. -/
private theorem ae_mem_Icc_neg_zero_of_condExp_eq_zero [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X A : Ω → ℝ} {c : ℝ} (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, A ω ∈ Set.Icc (-c) 0 := by
  have hAint : Integrable A μ := by
    refine (hX.norm.add (integrable_const |c|)).mono' (hA.mono hm) (hbound.mono fun ω hω ↦ ?_)
    rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    constructor <;>
      linarith [hω.1, hω.2, le_abs_self c, neg_abs_le c, le_abs_self (X ω), neg_abs_le (X ω)]
  have hAc : Integrable (A + fun _ ↦ c) μ := hAint.add (integrable_const c)
  filter_upwards [hmean, condExp_mono (m := m) hAint hX (hbound.mono fun _ h ↦ h.1),
    condExp_mono (m := m) hX hAc (hbound.mono fun _ h ↦ h.2),
    condExp_of_aestronglyMeasurable' hm hA hAint,
    condExp_of_aestronglyMeasurable' hm (hA.add aestronglyMeasurable_const) hAc]
    with ω h0 h1 h2 h3 h4
  rw [h3, h0] at h1
  rw [h4, h0, Pi.add_apply] at h2
  exact ⟨neg_le_iff_add_nonneg.2 h2, h1⟩

/-- The bound of `condExp_exp_mul_le` for a finite measure, a sub-σ-algebra and an integrable
exponential. -/
private theorem condExp_exp_mul_le_of_isFiniteMeasure [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X A : Ω → ℝ} {c : ℝ} (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) {t : ℝ}
    (hexp : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  have hA0 := ae_mem_Icc_neg_zero_of_condExp_eq_zero (mΩ := mΩ) hm hX hA hbound hmean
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
    have h1 := exp_mul_le_exp_abs_mul (x := A ω) (abs_le.2 ⟨h.1, h.2.trans hc.le⟩) t
    have h2 := exp_mul_le_exp_abs_mul (x := A ω + c) (c := c)
      (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) t
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [exp_pos (t * (A ω + c))],
      by linarith [exp_pos (t * A ω)]⟩) hc.le
  have hpb : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
    filter_upwards [hA0] with ω h
    have h1 : 0 ≤ p ω := div_nonneg (sub_nonneg.2 <|
      (mul_nonpos_of_nonpos_of_nonneg h.2 (exp_pos _).le).trans
        (mul_nonneg (by linarith [h.1]) (exp_pos _).le)) hc.le
    rw [Real.norm_of_nonneg h1]
    simpa only [add_sub_cancel_left] using chord_exp_mul_le_exp (A ω) (A ω + c) t
  have hpint : Integrable p μ := .of_bound (hp.mono hm) _ hpb
  have hsX : Integrable (s * X) μ := hX.bdd_mul (hs.mono hm) hsb
  have hchord : (fun ω ↦ exp (t * X ω)) ≤ᵐ[μ] p + s * X := by
    filter_upwards [hbound] with ω hω
    have h := exp_mul_le_add_mul (lt_add_of_pos_right (A ω) hc) hω t
    rw [add_sub_cancel_left] at h
    exact h
  filter_upwards [condExp_mono (m := m) hexp (hpint.add hsX) hchord, condExp_add hpint hsX m,
    condExp_of_aestronglyMeasurable' hm hp hpint,
    condExp_mul_of_aestronglyMeasurable_left hs hsX hX, hmean, hpb] with ω h1 h2 h3 h4 h5 h6
  simp only [h2, h3, h4, h5, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, mul_zero, add_zero] at h1
  exact h1.trans ((le_abs_self _).trans h6)

/-- **Conditional Hoeffding's lemma on a predictable interval**, without regular conditional
distributions: the conditional exponential moment of a conditionally centered random variable with
values in `[A, A + c]`, where the end `A` is known conditionally and the width `c` is constant. No
finiteness of `μ` is assumed: unless `μ` is finite, `exp (t X)` is not integrable and the left side
is `0`. -/
theorem condExp_exp_mul_le {m : MeasurableSpace Ω} {X A : Ω → ℝ} {c : ℝ} (hX : Integrable X μ)
    (hA : AEStronglyMeasurable[m] A μ) (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c))
    (hmean : μ[X | m] =ᵐ[μ] 0) (t : ℝ) :
    μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  -- Unless `m ≤ mΩ` and `exp (t X)` is integrable, the left side is `0`.
  by_cases hm : m ≤ mΩ; swap
  · rw [condExp_of_not_le hm]; exact .of_forall fun _ ↦ (exp_pos _).le
  by_cases hexp : Integrable (fun ω ↦ exp (t * X ω)) μ; swap
  · rw [condExp_of_not_integrable hexp]; exact .of_forall fun _ ↦ (exp_pos _).le
  have := (memLp_one_iff_integrable.2 hX).isFiniteMeasure_of_integrable_exp_mul one_ne_zero
    hexp
  exact condExp_exp_mul_le_of_isFiniteMeasure (mΩ := mΩ) hm hX hA hbound hmean hexp

/-- A conditionally centered increment on a predictable interval of width `c` adds `(c / 2) ^ 2` to
the variance proxy of a sub-Gaussian `m`-measurable random variable. -/
theorem hasSubgaussianMGF_add_of_condExp_eq_zero {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {S X A : Ω → ℝ} {v : ℝ≥0} {c : ℝ} (hS : HasSubgaussianMGF S v μ)
    (hSm : AEStronglyMeasurable[m] S μ) (hX : Integrable X μ) (hA : AEStronglyMeasurable[m] A μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (A ω) (A ω + c)) (hmean : μ[X | m] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ S ω + X ω) (v + (‖c‖₊ / 2) ^ 2) μ := by
  have : IsFiniteMeasure μ :=
    (integrable_const_iff.1 (by simpa using hS.integrable_exp_mul 0)).resolve_left
      (one_ne_zero (α := ℝ))
  have hXc : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-c) c := by
    filter_upwards [hbound, ae_mem_Icc_neg_zero_of_condExp_eq_zero (mΩ := mΩ) hm hX hA hbound hmean]
      with ω hω h
    exact ⟨h.1.trans hω.1, hω.2.trans (by linarith [h.2])⟩
  have hZ (t : ℝ) : AEStronglyMeasurable[m] (fun ω ↦ exp (t * S ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hSm.const_mul t)
  have hWint (t : ℝ) : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX.aemeasurable hXc
  have hZW (t : ℝ) : Integrable (fun ω ↦ exp (t * S ω) * exp (t * X ω)) μ := by
    refine (hS.integrable_exp_mul t).mul_bdd (c := exp (|t| * c)) (hWint t).aestronglyMeasurable ?_
    filter_upwards [hXc] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_mul_le_exp_abs_mul (abs_le.2 hω) t
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [mul_add, exp_add] using hZW t
  · have hmul : mgf (fun ω ↦ S ω + X ω) μ t = ∫ ω, exp (t * S ω) * exp (t * X ω) ∂μ := by
      simp [mgf, mul_add, exp_add]
    rw [hmul]
    calc _ ≤ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) * ∫ ω, exp (t * S ω) ∂μ :=
          integral_mul_le_of_condExp_le hm (hZ t) (hS.integrable_exp_mul t) (hWint t) (hZW t) <| by
            filter_upwards [condExp_exp_mul_le (mΩ := mΩ) hX hA hbound hmean t] with ω hω
            rw [mul_comm _ (exp (t * S ω))]
            exact mul_le_mul_of_nonneg_left hω (exp_pos _).le
      _ ≤ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) * exp (v * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hS.mgf_le t) (exp_pos _).le
      _ = _ := by rw [← exp_add]; push_cast; ring_nf

/-- **Azuma-Hoeffding inequality with predictable intervals.** Let `Y i` be known at time `i + 1`,
have conditional mean zero at time `i`, and lie in `[A i, A i + c i]`, where the end `A i` is known
at time `i` and the width `c i` is constant. Then `∑ i < n, Y i` is sub-Gaussian with the sum of the
Hoeffding variance proxies `(c i / 2) ^ 2`. -/
theorem hasSubgaussianMGF_sum_range_of_predictable_mem_Icc [IsZeroOrProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Y A : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hY : ∀ i < n - 1, AEStronglyMeasurable[ℱ (i + 1)] (Y i) μ) (hint : ∀ i < n, Integrable (Y i) μ)
    (hA : ∀ i < n, AEStronglyMeasurable[ℱ i] (A i) μ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (A i ω) (A i ω + c i))
    (hmean : ∀ i < n, μ[Y i | ℱ i] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, (‖c i‖₊ / 2) ^ 2) μ := by
  induction n with
  | zero => simp
  | succ n hn =>
    have hS := hn (fun i hi ↦ hY i (by lia)) (fun i hi ↦ hint i (by lia))
      (fun i hi ↦ hA i (by lia)) (fun i hi ↦ hbound i (by lia)) fun i hi ↦ hmean i (by lia)
    have hSm : AEStronglyMeasurable[ℱ n] (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) μ := by
      rw [← Finset.sum_fn]
      refine Finset.sum_induction _ (AEStronglyMeasurable[ℱ n] · μ) (fun _ _ ↦ .add)
        aestronglyMeasurable_zero fun i hi ↦ ?_
      have hi := Finset.mem_range.1 hi
      exact (hY i (by lia)).mono (ℱ.mono hi)
    simp_rw [Finset.sum_range_succ _ n]
    exact hasSubgaussianMGF_add_of_condExp_eq_zero (mΩ := mΩ) (ℱ.le n) hS hSm
      (hint n n.lt_succ_self) (hA n n.lt_succ_self) (hbound n n.lt_succ_self)
      (hmean n n.lt_succ_self)

/-- A sum of conditionally centered bounded increments is sub-Gaussian with the sum of the
Hoeffding variance proxies. -/
theorem hasSubgaussianMGF_sum_range_of_mem_Icc [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (h_adapted : StronglyAdapted ℱ Y) (n : ℕ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hmean0 : ∫ ω, Y 0 ω ∂μ = 0) (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, (‖b i - a i‖₊ / 2) ^ 2) μ := by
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
  refine hasSubgaussianMGF_sum_range_of_predictable_mem_Icc (ℱ := 𝒢) (A := fun i _ ↦ a i)
    (c := fun i ↦ b i - a i) n (fun i _ ↦ (h_adapted i).aestronglyMeasurable)
    (fun i hi ↦ .of_mem_Icc (a i) (b i) ((h_adapted i).mono (ℱ.le i)).measurable.aemeasurable
      (hbound i hi)) (fun _ _ ↦ aestronglyMeasurable_const) (fun i hi ↦ ?_) fun i hi ↦ ?_
  · simpa only [add_sub_cancel] using hbound i hi
  · cases i with
    | zero =>
      refine .of_eq ?_
      exact (condExp_bot (Y 0)).trans (funext fun _ ↦ hmean0)
    | succ i => exact hmean i (by lia)

/-- **Azuma-Hoeffding inequality for interval-bounded martingale differences.** Let `Y i` be a
strongly adapted sequence with conditionally centered increments in `[a i, b i]` almost surely.
Then the upper tail is bounded using Hoeffding's variance proxy
`∑ i < n, ((‖b i - a i‖₊ / 2) ^ 2)`. -/
theorem measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (h_adapted : StronglyAdapted ℱ Y) (n : ℕ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hmean0 : ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      exp (-ε ^ 2 /
        (2 * ∑ i ∈ Finset.range n, ((‖b i - a i‖₊ / 2) ^ 2 : ℝ))) := by
  simpa using (hasSubgaussianMGF_sum_range_of_mem_Icc h_adapted n hbound hmean0 hmean).measure_ge_le
    hε

/-- **Azuma-Hoeffding inequality.** Let `Y i` be a strongly adapted sequence of martingale
differences with `|Y i| ≤ b i` almost surely, mean zero at time zero, and conditional mean zero at
each later step. Then the upper tail of the sum of its first `n` terms is bounded by
`exp (-ε ^ 2 / (2 * ∑ i < n, b i ^ 2))`. -/
theorem measureReal_sum_range_ge_le_of_bounded_martingale_differences
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0}
    (h_adapted : StronglyAdapted ℱ Y) (n : ℕ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean0 : ∫ ω, Y 0 ω ∂μ = 0)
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
      h_adapted n hIcc hmean0 hmean hε
  simp_rw [hterm] at hbound'
  exact hbound'

/-- **Two-sided Azuma-Hoeffding inequality for interval-bounded martingale differences.** Under
the assumptions of the one-sided interval theorem, the absolute value of the sum exceeds `ε` with
probability at most twice its one-sided bound. -/
theorem measureReal_abs_sum_range_ge_le_of_mem_Icc_martingale_differences
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (h_adapted : StronglyAdapted ℱ Y) (n : ℕ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hmean0 : ∫ ω, Y 0 ω ∂μ = 0)
    (hmean : ∀ i < n - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * exp (-ε ^ 2 /
        (2 * ∑ i ∈ Finset.range n, ((‖b i - a i‖₊ / 2) ^ 2 : ℝ))) := by
  have hneg_adapted : StronglyAdapted ℱ (fun i ω ↦ -Y i ω) := by
    intro i
    exact (h_adapted i).neg
  have hneg_bound : ∀ i < n, ∀ᵐ ω ∂μ, -Y i ω ∈ Set.Icc (-b i) (-a i) := by
    intro i hi
    filter_upwards [hbound i hi] with ω hω
    exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have hneg_mean0 : ∫ ω, -Y 0 ω ∂μ = 0 := by
    simp [integral_neg, hmean0]
  have hneg_mean : ∀ i < n - 1, μ[-Y (i + 1) | ℱ i] =ᵐ[μ] 0 := by
    intro i hi
    calc
      μ[-Y (i + 1) | ℱ i] =ᵐ[μ] -μ[Y (i + 1) | ℱ i] := condExp_neg _ _
      _ =ᵐ[μ] 0 := by simpa using (hmean i hi).neg
  have hupper := measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
    h_adapted n hbound hmean0 hmean hε
  have hlower := measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
    (a := fun i => -b i) (b := fun i => -a i)
    hneg_adapted n hneg_bound hneg_mean0 hneg_mean hε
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
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {b : ℕ → ℝ≥0}
    (h_adapted : StronglyAdapted ℱ Y) (n : ℕ)
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ))
    (hmean0 : ∫ ω, Y 0 ω ∂μ = 0)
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
    h_adapted n hIcc hmean0 hmean hε
  simp_rw [hterm] at hbound'
  exact hbound'

end TauCeti.Probability
