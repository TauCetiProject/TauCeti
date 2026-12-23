/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# Frequencies of independent events given a rare event

Let `E i`, `i ∈ s`, be finitely many independent null-measurable events. By Hoeffding's inequality,
the proportion of them that occur is at distance at least `ε` from its mean, the average of the
probabilities `P(E i)`, with probability at most `2 exp (-2 ε² #s)`. Conditioning on an event `A`
multiplies this bound by at most `1 / P(A)`. So as long as `P(A)` is not exponentially small in
`#s`, the proportion is still close to its unconditional mean given `A`.

If moreover all the events `E i` have the same probability `p`, and the same conditional probability
given `A`, this conditional probability is the conditional mean of the proportion, hence it is close
to `p`: conditioning on `A` barely changes the probability of `E i`. This is how laws conditioned on
the value of a sum are compared with product laws.

## Main results

* `ProbabilityTheory.iIndepSet.measureReal_le_abs_card_filter_sub_le`: Hoeffding's inequality for
  the number of independent events that occur.
* `ProbabilityTheory.iIndepSet.cond_real_le_abs_card_filter_sub_le`: its conditional form.
* `ProbabilityTheory.iIndepSet.abs_cond_real_sub_le`: the comparison of the conditional and the
  unconditional probabilities.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), proofs of Theorems 10.4 and 10.7, pp. 57 and 61.
-/

public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ι → Set Ω}

open Classical in
/-- **Hoeffding's inequality for a number of events.** Among independent null-measurable events
`E i`, `i ∈ s`, the number of those that occur differs from its mean `∑ i ∈ s, P(E i)` by at least
`ε #s` with probability at most `2 exp (-2 ε² #s)`. -/
theorem iIndepSet.measureReal_le_abs_card_filter_sub_le {s : Finset ι}
    (hE : iIndepSet (fun i : s ↦ E i) P) (hM : ∀ i ∈ s, NullMeasurableSet (E i) P) {ε : ℝ}
    (hε : 0 ≤ ε) :
    P.real {ω | ε * #s ≤ |(#{i ∈ s | ω ∈ E i} : ℝ) - ∑ i ∈ s, P.real (E i)|} ≤
      2 * Real.exp (-(2 * ε ^ 2 * #s)) := by
  have := hE.isProbabilityMeasure
  let Y (i : s) (ω : Ω) : ℝ := (E i).indicator (fun _ ↦ 1) ω - P.real (E i)
  have hY : iIndepFun Y P :=
    (hE.iIndepFun_indicator (β := ℝ)).comp (fun i x ↦ x - P.real (E i)) fun _ ↦
      measurable_id.sub_const _
  have hsub (i : s) : HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := by
    have hmean : ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (E i) := by
      rw [integral_indicator₀ (hM i i.property), setIntegral_const, smul_eq_mul, mul_one]
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := 0) (b := 1)
      (aemeasurable_const.indicator₀ (hM i i.property))
      (.of_forall fun ω ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω,
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω⟩)
    rwa [hmean] at h
  have hsum (ω : Ω) : ∑ i, Y i ω = (#{i ∈ s | ω ∈ E i} : ℝ) - ∑ i ∈ s, P.real (E i) := by
    rw [sum_coe_sort s fun i ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) ω - P.real (E i)]
    simp [Finset.sum_sub_distrib, Set.indicator_apply]
  have h := (HasSubgaussianMGF.sum_of_iIndepFun hY (s := univ)
    fun i _ ↦ hsub i).measureReal_abs_ge_le (mul_nonneg hε (Nat.cast_nonneg #s))
  simp only [hsum] at h
  refine h.trans_eq ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
  congr 2
  simp
  field_simp

open Classical in
/-- **The frequency of independent events given a rare event.** Given an event `A`, the number of
the independent null-measurable events `E i`, `i ∈ s`, that occur differs from its unconditional
mean `∑ i ∈ s, P(E i)` by at least `ε #s` with conditional probability at most
`2 exp (-2 ε² #s) / P(A)`. The set `A` is arbitrary and need not be measurable; when `P(A) = 0` both
sides are `0`. -/
theorem iIndepSet.cond_real_le_abs_card_filter_sub_le {s : Finset ι}
    (hE : iIndepSet (fun i : s ↦ E i) P) (hM : ∀ i ∈ s, NullMeasurableSet (E i) P) {ε : ℝ}
    (hε : 0 ≤ ε) (A : Set Ω) :
    P[|A].real {ω | ε * #s ≤ |(#{i ∈ s | ω ∈ E i} : ℝ) - ∑ i ∈ s, P.real (E i)|} ≤
      2 * Real.exp (-(2 * ε ^ 2 * #s)) / P.real A := by
  have := hE.isProbabilityMeasure
  rw [cond, measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ← measureReal_def, inv_mul_eq_div]
  gcongr
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)).trans
    (hE.measureReal_le_abs_card_filter_sub_le hM hε)

/-- **Conditioning on an event that is not too rare.** Let the independent null-measurable
events `E i`, `i ∈ s`, with `s` nonempty, have probability `p`, and let them have the same
conditional probability `q` given a set `A` of positive probability, measurable or not. Then
`|q - p| ≤ ε + 2 exp (-2 ε² #s) / P(A)` for every `ε ≥ 0`. -/
theorem iIndepSet.abs_cond_real_sub_le {s : Finset ι} (hE : iIndepSet (fun i : s ↦ E i) P)
    (hs : s.Nonempty) (hM : ∀ i ∈ s, NullMeasurableSet (E i) P) {p : ℝ}
    (hp : ∀ i ∈ s, P.real (E i) = p) {ε : ℝ} (hε : 0 ≤ ε) {A : Set Ω} (hA0 : P A ≠ 0) {q : ℝ}
    (hq : ∀ i ∈ s, P[|A].real (E i) = q) :
    |q - p| ≤ ε + 2 * Real.exp (-(2 * ε ^ 2 * #s)) / P.real A := by
  classical
  have := hE.isProbabilityMeasure
  have : IsProbabilityMeasure P[|A] := cond_isProbabilityMeasure hA0
  have hs0 : (0 : ℝ) < #s := Nat.cast_pos.2 hs.card_pos
  let N (ω : Ω) : ℝ := #{i ∈ s | ω ∈ E i}
  have hN : N = fun ω ↦ ∑ i ∈ s, (E i).indicator 1 ω := by
    ext ω
    simp [N, Set.indicator_apply]
  have hMA : ∀ i ∈ s, NullMeasurableSet (E i) P[|A] := fun i hi ↦
    (hM i hi).mono_ac cond_absolutelyContinuous
  have hint : ∀ i ∈ s, Integrable ((E i).indicator (1 : Ω → ℝ)) P[|A] := fun i hi ↦
    (integrable_const _).indicator₀ (hMA i hi)
  have hNint : Integrable N P[|A] := hN ▸ integrable_finsetSum s hint
  have hNmean : ∫ ω, N ω ∂P[|A] = #s * q := by
    have hmean : ∀ i ∈ s, ∫ ω, (E i).indicator (1 : Ω → ℝ) ω ∂P[|A] = q := fun i hi ↦ by
      rw [integral_indicator₀ (hMA i hi), ← hq i hi]
      simp
    rw [hN, integral_finsetSum s hint, sum_congr rfl hmean, sum_const, nsmul_eq_mul]
  let B : Set Ω := {ω | ε * #s ≤ |N ω - #s * p|}
  have hB : NullMeasurableSet B P[|A] :=
    nullMeasurableSet_le aemeasurable_const (hNint.sub (integrable_const _)).abs.aemeasurable
  have hBint : Integrable (B.indicator fun _ ↦ (#s : ℝ)) P[|A] :=
    (integrable_const _).indicator₀ hB
  -- The deviation is at most `ε #s` off `B`, and at most `#s` everywhere.
  have hbound (ω : Ω) : |N ω - #s * p| ≤ ε * #s + B.indicator (fun _ ↦ (#s : ℝ)) ω := by
    by_cases hω : ω ∈ B
    · obtain ⟨i, hi⟩ := hs
      have hp0 : 0 ≤ p := hp i hi ▸ measureReal_nonneg
      have hp1 : p ≤ 1 := hp i hi ▸ measureReal_le_one
      have hN1 : N ω ≤ #s := Nat.cast_le.2 (card_filter_le _ _)
      have hN0 : 0 ≤ N ω := Nat.cast_nonneg _
      rw [Set.indicator_of_mem hω, abs_le]
      constructor <;> nlinarith [mul_nonneg hε hs0.le]
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact (not_le.1 hω).le
  have hdev : #s * |q - p| ≤ #s * (ε + P[|A].real B) := calc
    #s * |q - p| = |∫ ω, (N ω - #s * p) ∂P[|A]| := by
      rw [integral_sub hNint (integrable_const _), hNmean, integral_const, probReal_univ, one_smul,
        ← mul_sub, abs_mul, abs_of_pos hs0]
    _ ≤ ∫ ω, |N ω - #s * p| ∂P[|A] := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ε * #s + B.indicator (fun _ ↦ (#s : ℝ)) ω) ∂P[|A] :=
      integral_mono (hNint.sub (integrable_const _)).abs ((integrable_const _).add hBint) hbound
    _ = #s * (ε + P[|A].real B) := by
      rw [integral_add (integrable_const _) hBint, integral_const, probReal_univ, one_smul,
        integral_indicator₀ hB, setIntegral_const, smul_eq_mul]
      ring
  have hBle := hE.cond_real_le_abs_card_filter_sub_le hM hε A
  rw [sum_congr rfl hp, sum_const, nsmul_eq_mul] at hBle
  exact (le_of_mul_le_mul_left hdev hs0).trans (add_le_add_right hBle ε)

end ProbabilityTheory
