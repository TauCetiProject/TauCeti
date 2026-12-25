/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Bounded

/-!
# Poisson moment bounds for sums of `[0, 1]`-valued variables

A real random variable `S` has the *upper Poisson moment bound* with parameter `m` when, for
every `t ≥ 0`, `exp (t S)` is integrable and `E exp (t S) ≤ exp (m (e^t - 1))`; the right-hand
side is the moment generating function of the Poisson law of mean `m`. The *lower* bound is the
same inequality for every `t ≤ 0`. Chernoff's method turns either bound into a tail bound for `S`
that uses nothing else about `S`.

This file proves that a sum `S = ∑ i ∈ s, X i` of variables with values in `[0, 1]` has such
bounds in two cases:

* the `X i` are independent with means `p i`: then `E exp (t S) ≤ ∏ i ∈ s, (1 + p i (e^t - 1))`
  for every real `t`, so `S` has the upper bound with every parameter `m ≥ ∑ p i` and the lower
  bound with every parameter `m ≤ ∑ p i`;
* the `X i` satisfy `E ∏ i ∈ T, X i ≤ ∏ i ∈ T, q i` for every `T ⊆ s` (the Panconesi-Srinivasan
  condition): then `E exp (t S) ≤ ∏ i ∈ s, (1 + q i (e^t - 1))` for every `t ≥ 0`, so `S` has the
  upper bound with parameter `∑ q i`.

Both predicates hold under the zero measure, and each holds for `S` under a pushforward law
`ν.map Y` exactly when it holds for `S ∘ Y` under `ν`. The Poisson law `Po(ℝ, r)` itself has both
bounds with parameter `r`, with equality in the moment generating function.

Under a finite measure, the two predicates give the hypotheses of the tail bounds
`TauCeti.Probability.measureReal_ge_le_rpow_mul_exp_of_mgf_le` and
`TauCeti.Probability.measureReal_le_le_rpow_mul_exp_of_mgf_le`.

## Main definitions

* `TauCeti.Probability.HasPoissonUpperMGF`: the upper Poisson moment bound.
* `TauCeti.Probability.HasPoissonLowerMGF`: the lower Poisson moment bound.

## Main statements

* `ProbabilityTheory.iIndepFun.mgf_sum_le_prod_of_mem_Icc`: the bound for independent sums.
* `TauCeti.Probability.mgf_sum_le_prod_of_cylinder`: the bound under the Panconesi-Srinivasan
  condition.
* `TauCeti.Probability.hasPoissonUpperMGF_id_map_cast_poissonMeasure`,
  `TauCeti.Probability.hasPoissonLowerMGF_id_map_cast_poissonMeasure`: the Poisson law itself.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018), Section 2.3,
  Theorem 2.3.1.
* M. Mitzenmacher and E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University Press
  (2017), Chapter 4.
* R. Impagliazzo and V. Kabanets, *Constructive proofs of concentration bounds*, APPROX-RANDOM
  2010, LNCS 6302, 617-631, Theorem 1.1.
* A. Panconesi and A. Srinivasan, *Randomized distributed edge coloring via an extension of the
  Chernoff-Hoeffding bounds*, SIAM J. Comput. 26 (1997), 350-368.
-/

public section

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace TauCeti.Probability

/-- `S` has the upper Poisson moment bound with parameter `m` under `μ`: for every `t ≥ 0`,
`exp (t S)` is integrable and `E exp (t S) ≤ exp (m (e^t - 1))`, the moment generating function
of the Poisson law with mean `m`. -/
def HasPoissonUpperMGF (S : Ω → ℝ) (m : ℝ) (μ : Measure Ω) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    Integrable (fun ω ↦ exp (t * S ω)) μ ∧ mgf S μ t ≤ exp (m * (exp t - 1))

/-- `S` has the lower Poisson moment bound with parameter `m` under `μ`: for every `t ≤ 0`,
`exp (t S)` is integrable and `E exp (t S) ≤ exp (m (e^t - 1))`. -/
def HasPoissonLowerMGF (S : Ω → ℝ) (m : ℝ) (μ : Measure Ω) : Prop :=
  ∀ t : ℝ, t ≤ 0 →
    Integrable (fun ω ↦ exp (t * S ω)) μ ∧ mgf S μ t ≤ exp (m * (exp t - 1))

variable {S : Ω → ℝ} {m m' : ℝ}

/-- Unfold `HasPoissonUpperMGF`. -/
theorem hasPoissonUpperMGF_iff :
    HasPoissonUpperMGF S m μ ↔ ∀ t : ℝ, 0 ≤ t →
      Integrable (fun ω ↦ exp (t * S ω)) μ ∧ mgf S μ t ≤ exp (m * (exp t - 1)) :=
  Iff.rfl

/-- Unfold `HasPoissonLowerMGF`. -/
theorem hasPoissonLowerMGF_iff :
    HasPoissonLowerMGF S m μ ↔ ∀ t : ℝ, t ≤ 0 →
      Integrable (fun ω ↦ exp (t * S ω)) μ ∧ mgf S μ t ≤ exp (m * (exp t - 1)) :=
  Iff.rfl

/-- The upper Poisson moment bound gives the integrability of `exp (t S)` at each `t ≥ 0`. -/
theorem HasPoissonUpperMGF.integrable_exp_mul (h : HasPoissonUpperMGF S m μ) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (fun ω ↦ exp (t * S ω)) μ :=
  (hasPoissonUpperMGF_iff.1 h t ht).1

/-- The upper Poisson moment bound gives `E exp (t S) ≤ exp (m (e^t - 1))` at each `t ≥ 0`. -/
theorem HasPoissonUpperMGF.mgf_le (h : HasPoissonUpperMGF S m μ) {t : ℝ} (ht : 0 ≤ t) :
    mgf S μ t ≤ exp (m * (exp t - 1)) :=
  (hasPoissonUpperMGF_iff.1 h t ht).2

/-- The lower Poisson moment bound gives the integrability of `exp (t S)` at each `t ≤ 0`. -/
theorem HasPoissonLowerMGF.integrable_exp_mul (h : HasPoissonLowerMGF S m μ) {t : ℝ}
    (ht : t ≤ 0) : Integrable (fun ω ↦ exp (t * S ω)) μ :=
  (hasPoissonLowerMGF_iff.1 h t ht).1

/-- The lower Poisson moment bound gives `E exp (t S) ≤ exp (m (e^t - 1))` at each `t ≤ 0`. -/
theorem HasPoissonLowerMGF.mgf_le (h : HasPoissonLowerMGF S m μ) {t : ℝ} (ht : t ≤ 0) :
    mgf S μ t ≤ exp (m * (exp t - 1)) :=
  (hasPoissonLowerMGF_iff.1 h t ht).2

/-- At `t = 0` the upper Poisson moment bound gives `μ(Ω) ≤ 1`. -/
theorem HasPoissonUpperMGF.measureReal_univ_le_one (h : HasPoissonUpperMGF S m μ) :
    μ.real Set.univ ≤ 1 := by
  simpa [mgf_zero'] using h.mgf_le le_rfl

/-- At `t = 0` the lower Poisson moment bound gives `μ(Ω) ≤ 1`. -/
theorem HasPoissonLowerMGF.measureReal_univ_le_one (h : HasPoissonLowerMGF S m μ) :
    μ.real Set.univ ≤ 1 := by
  simpa [mgf_zero'] using h.mgf_le le_rfl

/-- The upper Poisson moment bound forces `μ` to be a finite measure, since at `t = 0` it includes
the integrability of the constant `1`. -/
theorem HasPoissonUpperMGF.isFiniteMeasure (h : HasPoissonUpperMGF S m μ) : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using h.integrable_exp_mul le_rfl)

/-- The lower Poisson moment bound forces `μ` to be a finite measure, since at `t = 0` it includes
the integrability of the constant `1`. -/
theorem HasPoissonLowerMGF.isFiniteMeasure (h : HasPoissonLowerMGF S m μ) : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using h.integrable_exp_mul le_rfl)

/-- The upper Poisson moment bound with parameter `m` implies it with every parameter `m' ≥ m`. -/
theorem HasPoissonUpperMGF.mono (h : HasPoissonUpperMGF S m μ) (hm : m ≤ m') :
    HasPoissonUpperMGF S m' μ := by
  rw [hasPoissonUpperMGF_iff] at h ⊢
  refine fun t ht ↦ ⟨(h t ht).1, (h t ht).2.trans (exp_le_exp.2 ?_)⟩
  exact mul_le_mul_of_nonneg_right hm (sub_nonneg.2 (one_le_exp ht))

/-- The lower Poisson moment bound with parameter `m` implies it with every parameter `m' ≤ m`. -/
theorem HasPoissonLowerMGF.mono (h : HasPoissonLowerMGF S m μ) (hm : m' ≤ m) :
    HasPoissonLowerMGF S m' μ := by
  rw [hasPoissonLowerMGF_iff] at h ⊢
  refine fun t ht ↦ ⟨(h t ht).1, (h t ht).2.trans (exp_le_exp.2 ?_)⟩
  exact mul_le_mul_of_nonpos_right hm (sub_nonpos.2 (exp_le_one_iff.2 ht))

/-- Under the zero measure every variable has the upper Poisson moment bound, with every
parameter. -/
@[simp]
theorem hasPoissonUpperMGF_zero_measure : HasPoissonUpperMGF S m (0 : Measure Ω) :=
  hasPoissonUpperMGF_iff.2 fun _ _ ↦ ⟨integrable_zero_measure, by simp [(exp_pos _).le]⟩

/-- Under the zero measure every variable has the lower Poisson moment bound, with every
parameter. -/
@[simp]
theorem hasPoissonLowerMGF_zero_measure : HasPoissonLowerMGF S m (0 : Measure Ω) :=
  hasPoissonLowerMGF_iff.2 fun _ _ ↦ ⟨integrable_zero_measure, by simp [(exp_pos _).le]⟩

section Map

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'} {Y : Ω' → Ω}

/-- `S` has the upper Poisson moment bound under the law `ν.map Y` exactly when `S ∘ Y` has it
under `ν`. -/
theorem hasPoissonUpperMGF_map (hY : AEMeasurable Y ν) (hS : AEMeasurable S (ν.map Y)) :
    HasPoissonUpperMGF S m (ν.map Y) ↔ HasPoissonUpperMGF (S ∘ Y) m ν := by
  have h (t : ℝ) : AEStronglyMeasurable (fun ω ↦ exp (t * S ω)) (ν.map Y) :=
    (hS.const_mul t).exp.aestronglyMeasurable
  simp only [hasPoissonUpperMGF_iff, mgf_map hY (h _), integrable_map_measure (h _) hY,
    Function.comp_def]

/-- `S` has the lower Poisson moment bound under the law `ν.map Y` exactly when `S ∘ Y` has it
under `ν`. -/
theorem hasPoissonLowerMGF_map (hY : AEMeasurable Y ν) (hS : AEMeasurable S (ν.map Y)) :
    HasPoissonLowerMGF S m (ν.map Y) ↔ HasPoissonLowerMGF (S ∘ Y) m ν := by
  have h (t : ℝ) : AEStronglyMeasurable (fun ω ↦ exp (t * S ω)) (ν.map Y) :=
    (hS.const_mul t).exp.aestronglyMeasurable
  simp only [hasPoissonLowerMGF_iff, mgf_map hY (h _), integrable_map_measure (h _) hY,
    Function.comp_def]

end Map

/-- Under the real Poisson law `Po(ℝ, r)` the identity has the upper Poisson moment bound with
parameter `r`; its moment generating function is `exp (r (e^t - 1))`, so the bound is an
equality. -/
theorem hasPoissonUpperMGF_id_map_cast_poissonMeasure (r : NNReal) :
    HasPoissonUpperMGF (fun x : ℝ ↦ x) r Po(ℝ, r) :=
  hasPoissonUpperMGF_iff.2 fun t _ ↦ ⟨integrable_exp_mul_id_map_cast_poissonMeasure r t,
    (congrFun (mgf_id_map_cast_poissonMeasure r) t).le⟩

/-- Under the real Poisson law `Po(ℝ, r)` the identity has the lower Poisson moment bound with
parameter `r`; its moment generating function is `exp (r (e^t - 1))`, so the bound is an
equality. -/
theorem hasPoissonLowerMGF_id_map_cast_poissonMeasure (r : NNReal) :
    HasPoissonLowerMGF (fun x : ℝ ↦ x) r Po(ℝ, r) :=
  hasPoissonLowerMGF_iff.2 fun t _ ↦ ⟨integrable_exp_mul_id_map_cast_poissonMeasure r t,
    (congrFun (mgf_id_map_cast_poissonMeasure r) t).le⟩

end TauCeti.Probability

open TauCeti.Probability

/-- **Moment generating function of an independent bounded sum.** Let `X i`, `i ∈ s`, be
independent with values in `[0, 1]` almost surely and means `p i`, and `S = ∑ i ∈ s, X i`. Then
for every real `t`, `exp (t S)` is integrable and `E exp (t S) ≤ ∏ i ∈ s, (1 + p i (e^t - 1))`.
Consequently `S` has the upper Poisson moment bound with every parameter `m ≥ ∑ p i` and the lower
one with every parameter `m ≤ ∑ p i`. -/
theorem ProbabilityTheory.iIndepFun.mgf_sum_le_prod_of_mem_Icc {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    (∀ t : ℝ, Integrable (fun ω ↦ exp (t * ∑ i ∈ s, X i ω)) μ ∧
        mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤
          ∏ i ∈ s, (1 + (∫ ω, X i ω ∂μ) * (exp t - 1))) ∧
      (∀ m : ℝ, ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ m →
        HasPoissonUpperMGF (fun ω ↦ ∑ i ∈ s, X i ω) m μ) ∧
      (∀ m : ℝ, m ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ →
        HasPoissonLowerMGF (fun ω ↦ ∑ i ∈ s, X i ω) m μ) := by
  have := h_indep.isProbabilityMeasure
  have hint (t : ℝ) : Integrable (fun ω ↦ exp (t * ∑ i ∈ s, X i ω)) μ :=
    h_indep.integrable_exp_mul_fun_sum fun i hi ↦ integrable_exp_mul_of_mem_Icc (hX i hi) (h01 i hi)
  -- The bound for one factor, `E exp (t X i) ≤ 1 + p i (e^t - 1)`.
  have hone (t : ℝ) (i : ι) (hi : i ∈ s) :=
    mgf_le_one_add_integral_mul_of_mem_Icc prob_le_one (h01 i hi) t
  have hexp (t : ℝ) : mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤
      exp ((∑ i ∈ s, ∫ ω, X i ω ∂μ) * (exp t - 1)) := by
    rw [Finset.sum_mul]
    exact h_indep.mgf_sum_le_exp_sum hX fun i hi ↦
      (hone t i hi).trans (by linarith [add_one_le_exp ((∫ ω, X i ω ∂μ) * (exp t - 1))])
  refine ⟨fun t ↦ ⟨hint t, ?_⟩, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [h_indep.mgf_sum_of_aemeasurable hX]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) (hone t)
  · exact (hasPoissonUpperMGF_iff.2 fun t _ ↦ ⟨hint t, hexp t⟩).mono hm
  · exact (hasPoissonLowerMGF_iff.2 fun t _ ↦ ⟨hint t, hexp t⟩).mono hm

namespace TauCeti.Probability

/-- **The Panconesi-Srinivasan condition.** Let `X i`, `i ∈ s`, be variables with values in
`[0, 1]` almost surely under a finite measure, not necessarily independent, such that
`E ∏ i ∈ T, X i ≤ ∏ i ∈ T, q i` for every `T ⊆ s`. Then for every `t ≥ 0` the sum
`S = ∑ i ∈ s, X i` has `exp (t S)` integrable and `E exp (t S) ≤ ∏ i ∈ s, (1 + q i (e^t - 1))`,
and `S` has the upper Poisson moment bound with parameter `∑ q i`. -/
theorem mgf_sum_le_prod_of_cylinder [IsFiniteMeasure μ] {ι : Type*} {X : ι → Ω → ℝ}
    {s : Finset ι} {q : ι → ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hcyl : ∀ T ⊆ s, ∫ ω, ∏ i ∈ T, X i ω ∂μ ≤ ∏ i ∈ T, q i) :
    (∀ t : ℝ, 0 ≤ t → Integrable (fun ω ↦ exp (t * ∑ i ∈ s, X i ω)) μ ∧
        mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ ∏ i ∈ s, (1 + q i * (exp t - 1))) ∧
      HasPoissonUpperMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, q i) μ := by
  have hall := (Filter.eventually_all_finset s).2 h01
  -- `S` takes values in `[0, #s]`, so every exponential moment is finite.
  have hint (t : ℝ) : Integrable (fun ω ↦ exp (t * ∑ i ∈ s, X i ω)) μ := by
    refine integrable_exp_mul_of_mem_Icc (a := 0) (b := s.card)
      (Finset.aemeasurable_fun_sum s hX) ?_
    filter_upwards [hall] with ω hω
    refine ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1, ?_⟩
    simpa using Finset.sum_le_card_nsmul s (fun i ↦ X i ω) 1 fun i hi ↦ (hω i hi).2
  -- Each product `∏ i ∈ T, X i` is integrable, since every factor is bounded.
  have hintT (T : Finset ι) (hT : T ∈ s.powerset) :
      Integrable (fun ω ↦ ∏ i ∈ T, X i ω) μ :=
    TauCeti.integrable_fun_prod_of_memLp_card fun i hi ↦
      .of_bound (hX i (Finset.mem_powerset.1 hT hi)).aestronglyMeasurable 1
        ((h01 i (Finset.mem_powerset.1 hT hi)).mono fun _ hω ↦ by
          rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hω.1], hω.2⟩)
  have hprod (t : ℝ) (ht : 0 ≤ t) :
      mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ ∏ i ∈ s, (1 + q i * (exp t - 1)) := by
    calc mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t
        ≤ ∫ ω, ∑ T ∈ s.powerset, (exp t - 1) ^ T.card * ∏ i ∈ T, X i ω ∂μ := by
          rw [mgf]
          refine integral_mono_ae (hint t)
            (integrable_finsetSum _ fun T hT ↦ (hintT T hT).const_mul _) ?_
          filter_upwards [hall] with ω hω
          -- `exp (t X i) ≤ 1 + (e^t - 1) X i`, then expand the product.
          have h : exp (t * ∑ i ∈ s, X i ω) ≤ ∏ i ∈ s, (1 + (exp t - 1) * X i ω) := by
            rw [Finset.mul_sum, exp_sum]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) fun i hi ↦ by
              linarith [exp_mul_le_one_sub_mul (hω i hi) t]
          simpa only [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.prod_const] using h
      _ = ∑ T ∈ s.powerset, (exp t - 1) ^ T.card * ∫ ω, ∏ i ∈ T, X i ω ∂μ := by
          rw [integral_finsetSum _ fun T hT ↦ (hintT T hT).const_mul _]
          simp_rw [integral_const_mul]
      _ ≤ ∑ T ∈ s.powerset, (exp t - 1) ^ T.card * ∏ i ∈ T, q i :=
          Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_left
            (hcyl T (Finset.mem_powerset.1 hT)) (pow_nonneg (sub_nonneg.2 (one_le_exp ht)) _)
      _ = ∏ i ∈ s, (1 + q i * (exp t - 1)) := by
          simp only [mul_comm (q _), Finset.prod_one_add, Finset.prod_mul_distrib,
            Finset.prod_const]
  -- The condition at `T = {i}` gives `0 ≤ E X i ≤ q i`.
  have hq (i : ι) (hi : i ∈ s) : 0 ≤ q i :=
    (integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)).trans
      (by simpa only [Finset.prod_singleton] using hcyl {i} (Finset.singleton_subset_iff.2 hi))
  refine ⟨fun t ht ↦ ⟨hint t, hprod t ht⟩, hasPoissonUpperMGF_iff.2 fun t ht ↦ ⟨hint t, ?_⟩⟩
  have hu : 0 ≤ exp t - 1 := sub_nonneg.2 (one_le_exp ht)
  refine (hprod t ht).trans ?_
  rw [Finset.sum_mul, exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi ↦ by nlinarith [hq i hi]) fun i _ ↦ by
    linarith [add_one_le_exp (q i * (exp t - 1))]

end TauCeti.Probability
