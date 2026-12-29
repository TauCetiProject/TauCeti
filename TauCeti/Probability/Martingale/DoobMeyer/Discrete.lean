/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Process.HittingTime

/-!
# Tail bounds for discrete Doob compensators

Mathlib's Doob decomposition writes an adapted integrable process `f` indexed by `ℕ` as the sum of
the martingale `martingalePart f ℱ μ` and the predictable process `A = predictablePart f ℱ μ`,
the compensator of `f`. This file controls the upper tail of the compensator of a submartingale at
a fixed index `N` by increments of `f` itself between stopping times and `N`.

* `MeasureTheory.predictablePart_eq_sub`: the compensator is the process minus its martingale
  part.
* `MeasureTheory.integrable_predictablePart`, `MeasureTheory.integral_predictablePart`: the
  compensator of an integrable process is integrable, with expectation `E[f_N] - E[f_0]`.
* `MeasureTheory.condExp_martingalePart_ae_eq`: the martingale part has the martingale property at
  an index as soon as the process at that index is known then.
* `MeasureTheory.predictablePart_ae_eq_sub_condExp`: at an index `j ≤ N` where `f_j` is known at
  time `j`, the compensator `A` of an integrable process is almost surely
  `f_j - E[f_N - A_N | ℱ_j]`.
* `MeasureTheory.setIntegral_predictablePart_sub_stoppedValue`: on an event known at a stopping
  time `σ ≤ N`, the compensator grows from `σ` to `N` by the same amount, on average, as `f`.
* `MeasureTheory.Submartingale.exists_setIntegral_predictablePart_le`: for a submartingale and
  `c > 0` there are stopping times `σ, ρ ≤ N` with
  `∫_{c ≤ A_N} A_N ≤ ∫_{σ < N} (f_N - f_σ) + 2 ∫_{ρ < N} (f_N - f_ρ)`, where the events
  `{σ < N}` and `{ρ < N}` have probability at most `E[f_N - f_0] / c` and
  `2 E[f_N - f_0] / c`.

The stopping times are the first indices at which the compensator is about to reach `c` and
`c / 2`; they are stopping times because the compensator is predictable. When `f` samples a
continuous-time submartingale on a finite grid, the right side involves only values of the process
at bounded stopping times, which is how the class DL property makes discrete compensators along a
sequence of grids uniformly integrable.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, proof of Theorem 1.4.10.
* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.
-/

public section

open Filter Set

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → Ω → E}

/-- The compensator is the process minus its martingale part. -/
theorem predictablePart_eq_sub (n : ℕ) :
    predictablePart f ℱ μ n = f n - martingalePart f ℱ μ n :=
  eq_sub_of_add_eq' (congrFun (martingalePart_add_predictablePart ℱ μ f) n)

/-- The compensator of an integrable process is integrable at every index. -/
theorem integrable_predictablePart [CompleteSpace E] (hint : ∀ n, Integrable (f n) μ) (n : ℕ) :
    Integrable (predictablePart f ℱ μ n) μ := by
  rw [predictablePart_eq_sub]
  exact (hint n).sub (integrable_martingalePart hint n)

/-- The compensator of an integrable process at `n` has expectation `E[f_n] - E[f_0]`. -/
theorem integral_predictablePart [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    (hint : ∀ n, Integrable (f n) μ) (n : ℕ) :
    ∫ ω, predictablePart f ℱ μ n ω ∂μ = ∫ ω, f n ω ∂μ - ∫ ω, f 0 ω ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [predictablePart_add_one, integral_add' (integrable_predictablePart hint n)
      integrable_condExp, integral_condExp (ℱ.le n), integral_sub' (hint (n + 1)) (hint n), ih]
    abel

/-- The conditional expectation of the martingale part of an integrable process given an earlier
index `i` is its value at `i`, as soon as the process at `i` is known at `i`. The process need not
be adapted at the other indices. -/
theorem condExp_martingalePart_ae_eq [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    (hint : ∀ n, Integrable (f n) μ) {i j : ℕ} (hf : StronglyMeasurable[ℱ i] (f i)) (hij : i ≤ j) :
    μ[martingalePart f ℱ μ j | ℱ i] =ᵐ[μ] martingalePart f ℱ μ i := by
  induction j, hij using Nat.le_induction with
  | base =>
    exact (condExp_of_stronglyMeasurable (ℱ.le i) (hf.sub (stronglyAdapted_predictablePart' i))
      (integrable_martingalePart hint i)).eventuallyEq
  | succ j hij ih =>
    have hd : Integrable (f (j + 1) - f j) μ := (hint (j + 1)).sub (hint j)
    have hstep : martingalePart f ℱ μ (j + 1) =
        martingalePart f ℱ μ j + (f (j + 1) - f j - μ[f (j + 1) - f j | ℱ j]) := by
      simp only [martingalePart, predictablePart_add_one]
      abel
    rw [hstep]
    filter_upwards [ih, condExp_add (integrable_martingalePart hint j)
        (hd.sub integrable_condExp) (ℱ i), condExp_sub hd integrable_condExp (ℱ i),
      condExp_condExp_of_le (μ := μ) (f := f (j + 1) - f j) (ℱ.mono hij) (ℱ.le j)]
      with ω h₁ h₂ h₃ h₄
    rw [h₂, Pi.add_apply, h₃, Pi.sub_apply, h₄, sub_self, add_zero, h₁]

/-- At an index `i ≤ j`, the compensator `A` of an integrable process `f` is almost surely
`f i - E[f j - A j | ℱ i]`, as soon as `f i` is known at `i`: it is determined by the process and
the later value `A j`. The process need not be adapted at the other indices. -/
theorem predictablePart_ae_eq_sub_condExp [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    (hint : ∀ n, Integrable (f n) μ) {i j : ℕ} (hf : StronglyMeasurable[ℱ i] (f i)) (hij : i ≤ j) :
    predictablePart f ℱ μ i =ᵐ[μ] f i - μ[f j - predictablePart f ℱ μ j | ℱ i] := by
  rw [predictablePart_eq_sub i, predictablePart_eq_sub j, sub_sub_cancel]
  exact .sub .rfl (condExp_martingalePart_ae_eq hint hf hij).symm

/-- **Optional sampling for the Doob compensator.** On an event known at a stopping time
`σ ≤ N`, the compensator of an integrable process grows from `σ` to `N` by the same amount, on
average, as the process itself. The process need not be adapted. -/
theorem setIntegral_predictablePart_sub_stoppedValue [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    (hint : ∀ n, Integrable (f n) μ) {σ : Ω → WithTop ℕ}
    (hσ : IsStoppingTime ℱ σ) {N : ℕ} (hσN : ∀ ω, σ ω ≤ N) {s : Set Ω}
    (hs : MeasurableSet[hσ.measurableSpace] s) :
    ∫ ω in s, (predictablePart f ℱ μ N ω - stoppedValue (predictablePart f ℱ μ) σ ω) ∂μ =
      ∫ ω in s, (f N ω - stoppedValue f σ ω) ∂μ := by
  -- Both increments are sums of the one-step increments at the indices `k` with `σ ≤ k < N`.
  have hsum (u : ℕ → Ω → E) (ω : Ω) : u N ω - stoppedValue u σ ω =
      ∑ k ∈ Finset.range (N + 1), {ω | σ ω ≤ k ∧ (k : WithTop ℕ) < N}.indicator
        (u (k + 1) - u k) ω := by
    have h := congrFun (stoppedValue_sub_eq_sum' (u := u) (π := fun _ ↦ N) hσN fun _ ↦ le_rfl) ω
    simpa only [Pi.sub_apply, Finset.sum_apply, Nat.cast_withTop, stoppedValue_const] using h
  have hmeas (k : ℕ) : MeasurableSet[ℱ k] {ω | σ ω ≤ k ∧ (k : WithTop ℕ) < N} :=
    (hσ k).inter (.const _)
  have hmeas' (k : ℕ) := ℱ.le k _ (hmeas k)
  simp_rw [hsum, predictablePart_add_one, add_sub_cancel_left]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_condExp.indicator (hmeas' k)).integrableOn,
    integral_finsetSum _ fun k _ ↦
      (((hint (k + 1)).sub (hint k)).indicator (hmeas' k)).integrableOn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_indicator (hmeas' k), setIntegral_indicator (hmeas' k)]
  refine setIntegral_condExp (ℱ.le k) ((hint (k + 1)).sub (hint k)) ?_
  rw [ofPred_and, ← inter_assoc]
  exact (hs.2 k).inter (.const _)

end NormedSpace

variable {f : ℕ → Ω → ℝ}

/-- The first index `k ≤ N` at which the compensator at `k + 1` reaches `c`, or `N` if there is
none. The compensator at `k + 1` is known at `k`, so this is a stopping time. -/
private noncomputable def compensatorHit (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (c : ℝ) (N : ℕ) (ω : Ω) : WithTop ℕ :=
  (Function.hittingBtwn (fun k ↦ predictablePart f ℱ μ (k + 1) ω) (Ici c) 0 N : ℕ)

private theorem isStoppingTime_compensatorHit (c : ℝ) (N : ℕ) :
    IsStoppingTime ℱ (compensatorHit f ℱ μ c N) :=
  Adapted.isStoppingTime_hittingBtwn (fun k ↦ (stronglyAdapted_predictablePart k).measurable)
    measurableSet_Ici

private theorem compensatorHit_le (c : ℝ) (N : ℕ) (ω : Ω) : compensatorHit f ℱ μ c N ω ≤ N :=
  WithTop.coe_le_coe.2 (Function.hittingBtwn_le _ _ _ _)

private theorem compensatorHit_lt_iff {c : ℝ} {N : ℕ} {ω : Ω} :
    compensatorHit f ℱ μ c N ω < N ↔ ∃ j < N, c ≤ predictablePart f ℱ μ (j + 1) ω := by
  simp [compensatorHit, Function.hittingBtwn_lt_iff (t := N) le_rfl]

/-- Before the hit, the compensator stays below the level. -/
private theorem stoppedValue_compensatorHit_lt {c : ℝ} (hc : 0 < c) (N : ℕ) (ω : Ω) :
    stoppedValue (predictablePart f ℱ μ) (compensatorHit f ℱ μ c N) ω < c := by
  simp only [stoppedValue, compensatorHit, WithTop.untopA, Nat.cast_withTop, WithTop.untopD_coe]
  rcases h : Function.hittingBtwn (fun k ↦ predictablePart f ℱ μ (k + 1) ω) (Ici c) 0 N with _ | i
  · simpa [predictablePart_zero] using hc
  · have hi : i < Function.hittingBtwn (fun k ↦ predictablePart f ℱ μ (k + 1) ω) (Ici c) 0 N := by
      rw [h]
      exact Nat.lt_succ_self i
    simpa using Function.notMem_of_lt_hittingBtwn (Nat.zero_le i) hi

private theorem subset_compensatorHit_lt {c : ℝ} (hc : 0 < c) (N : ℕ) :
    {ω | c ≤ predictablePart f ℱ μ N ω} ⊆ {ω | compensatorHit f ℱ μ c N ω < N} := by
  intro ω hω
  rcases N with _ | n
  · simp only [predictablePart_zero, mem_ofPred_eq, Pi.zero_apply] at hω
    linarith
  · exact compensatorHit_lt_iff.2 ⟨n, Nat.lt_succ_self n, hω⟩

private theorem ae_le_of_compensatorHit_lt (hf : Submartingale f ℱ μ) (c : ℝ) (N : ℕ) :
    ∀ᵐ ω ∂μ, compensatorHit f ℱ μ c N ω < N → c ≤ predictablePart f ℱ μ N ω := by
  filter_upwards [hf.monotone_predictablePart] with ω hmono h
  obtain ⟨j, hj, hcj⟩ := compensatorHit_lt_iff.1 h
  exact hcj.trans (hmono (by omega : j + 1 ≤ N))

private theorem compensatorHit_lt_ae_eq (hf : Submartingale f ℱ μ) {c : ℝ} (hc : 0 < c)
    (N : ℕ) :
    {ω | compensatorHit f ℱ μ c N ω < N} =ᵐ[μ] {ω | c ≤ predictablePart f ℱ μ N ω} := by
  filter_upwards [ae_le_of_compensatorHit_lt hf c N] with ω h
  exact ⟨h, fun h' ↦ subset_compensatorHit_lt hc N h'⟩

/-- Between the hit of level `c` and `N`, the compensator exceeds `c` by at most the average
increment of the submartingale. -/
private theorem setIntegral_predictablePart_sub_le [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∫ ω in {ω | compensatorHit f ℱ μ c N ω < N}, (predictablePart f ℱ μ N ω - c) ∂μ ≤
      ∫ ω in {ω | compensatorHit f ℱ μ c N ω < N},
        (f N ω - stoppedValue f (compensatorHit f ℱ μ c N) ω) ∂μ := by
  have hσ := isStoppingTime_compensatorHit (f := f) (ℱ := ℱ) (μ := μ) c N
  rw [← setIntegral_predictablePart_sub_stoppedValue hf.integrable hσ
    (compensatorHit_le c N) (s := {ω | compensatorHit f ℱ μ c N ω < N})
    (hσ.measurableSet_lt_of_countable' N)]
  refine integral_mono ((integrable_predictablePart hf.integrable N).sub
    (integrable_const c)).integrableOn
    ((integrable_predictablePart hf.integrable N).sub
      (integrable_stoppedValue ℕ hσ (integrable_predictablePart hf.integrable)
        (compensatorHit_le c N))).integrableOn fun ω ↦ ?_
  exact sub_le_sub_left (stoppedValue_compensatorHit_lt hc N ω).le _

/-- On the event that the compensator reaches `c` before `N`, its value at `N` is almost
everywhere at least `c`. -/
private theorem ae_restrict_sub_nonneg (hf : Submartingale f ℱ μ) (c : ℝ) (N : ℕ) :
    0 ≤ᵐ[μ.restrict {ω | compensatorHit f ℱ μ c N ω < N}]
      fun ω ↦ predictablePart f ℱ μ N ω - c := by
  have hσ := isStoppingTime_compensatorHit (f := f) (ℱ := ℱ) (μ := μ) c N
  have hs : MeasurableSet {ω | compensatorHit f ℱ μ c N ω < N} :=
    hσ.measurableSpace_le _ (hσ.measurableSet_lt_of_countable' N)
  rw [EventuallyLE, ae_restrict_iff' hs]
  filter_upwards [ae_le_of_compensatorHit_lt hf c N] with ω h hω
  simpa using h hω

/-- **Tail bound for the discrete Doob compensator.** For a submartingale `f` with compensator
`A = predictablePart f ℱ μ` and a level `c > 0`, there are stopping times `σ, ρ ≤ N` with
`∫_{c ≤ A_N} A_N ≤ ∫_{σ < N} (f_N - f_σ) + 2 ∫_{ρ < N} (f_N - f_ρ)`, where
`c P(σ < N) ≤ E[f_N - f_0]` and `c P(ρ < N) ≤ 2 E[f_N - f_0]`. -/
theorem Submartingale.exists_setIntegral_predictablePart_le [IsFiniteMeasure μ]
    (hf : Submartingale f ℱ μ) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ σ ρ : Ω → WithTop ℕ, IsStoppingTime ℱ σ ∧ IsStoppingTime ℱ ρ ∧
      (∀ ω, σ ω ≤ N) ∧ (∀ ω, ρ ω ≤ N) ∧
      c * μ.real {ω | σ ω < N} ≤ ∫ ω, (f N ω - f 0 ω) ∂μ ∧
      c * μ.real {ω | ρ ω < N} ≤ 2 * ∫ ω, (f N ω - f 0 ω) ∂μ ∧
      ∫ ω in {ω | c ≤ predictablePart f ℱ μ N ω}, predictablePart f ℱ μ N ω ∂μ ≤
        ∫ ω in {ω | σ ω < N}, (f N ω - stoppedValue f σ ω) ∂μ +
          2 * ∫ ω in {ω | ρ ω < N}, (f N ω - stoppedValue f ρ ω) ∂μ := by
  have hc2 : 0 < c / 2 := half_pos hc
  set A := predictablePart f ℱ μ N
  have hAint : Integrable A μ := integrable_predictablePart hf.integrable N
  have hAnn : 0 ≤ᵐ[μ] A := by
    filter_upwards [hf.predictablePart_nonneg] with ω h
    exact h N
  have hAmeas : Measurable A :=
    ((stronglyAdapted_predictablePart' N).mono (ℱ.le N)).measurable
  have hEA : ∫ ω, A ω ∂μ = ∫ ω, (f N ω - f 0 ω) ∂μ := by
    rw [integral_predictablePart hf.integrable,
      integral_sub (hf.integrable N) (hf.integrable 0)]
  set S := {ω | c ≤ A ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const hAmeas
  have hSρ : S ⊆ {ω | compensatorHit f ℱ μ (c / 2) N ω < N} := fun ω hω ↦ by
    have hcA : c ≤ A ω := hω
    exact subset_compensatorHit_lt hc2 N (show c / 2 ≤ A ω by linarith)
  refine ⟨compensatorHit f ℱ μ c N, compensatorHit f ℱ μ (c / 2) N,
    isStoppingTime_compensatorHit c N, isStoppingTime_compensatorHit (c / 2) N,
    compensatorHit_le c N, compensatorHit_le (c / 2) N, ?_, ?_, ?_⟩
  · rw [measureReal_congr (compensatorHit_lt_ae_eq hf hc N), ← hEA]
    exact mul_meas_ge_le_integral_of_nonneg hAnn hAint c
  · have h := mul_meas_ge_le_integral_of_nonneg hAnn hAint (c / 2)
    rw [← measureReal_congr (compensatorHit_lt_ae_eq hf hc2 N), hEA] at h
    linarith
  -- Split off the level, then compare each piece with an increment of `f` after a hit.
  have hsplit : ∫ ω in S, A ω ∂μ = ∫ ω in S, (A ω - c) ∂μ + c * μ.real S := by
    rw [integral_sub hAint.integrableOn (integrable_const c).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
    ring
  have hlevel : ∫ ω in S, (A ω - c) ∂μ ≤
      ∫ ω in {ω | compensatorHit f ℱ μ c N ω < N}, (A ω - c) ∂μ :=
    setIntegral_mono_set (hAint.sub (integrable_const c)).integrableOn
      (ae_restrict_sub_nonneg hf c N)
      (ae_of_all _ fun _ h ↦ subset_compensatorHit_lt hc N h)
  have hhalf : c / 2 * μ.real S ≤
      ∫ ω in {ω | compensatorHit f ℱ μ (c / 2) N ω < N}, (A ω - c / 2) ∂μ := by
    calc c / 2 * μ.real S = ∫ ω in S, c / 2 ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in S, (A ω - c / 2) ∂μ := setIntegral_mono_on (integrable_const _).integrableOn
          (hAint.sub (integrable_const _)).integrableOn hS fun ω hω ↦ by
            simp only [S, mem_ofPred_eq] at hω
            linarith
      _ ≤ _ := setIntegral_mono_set (hAint.sub (integrable_const _)).integrableOn
          (ae_restrict_sub_nonneg hf (c / 2) N) (ae_of_all _ fun _ h ↦ hSρ h)
  have h1 := setIntegral_predictablePart_sub_le hf hc N
  have h2 := setIntegral_predictablePart_sub_le hf hc2 N
  linarith [hsplit, hlevel, hhalf, h1, h2]

end MeasureTheory
