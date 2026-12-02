/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# A maximal inequality for conditional probabilities of a set

Let `s` be a measurable set, `ℱ` a filtration and `μ` a finite measure, and write
`p_n = μ[s.indicator 1 | ℱ n]` for the conditional probability of `s` given `ℱ n`. Let `E` be the
event that `p_n < t` for some `n`. Then the part of `s` inside `E` has measure at most
`t * μ E`.

Stop at the first time `n` at which `p_n < t`. This event `F_n` lies in `ℱ n`, so the part of `s`
it contains has measure `∫_{F_n} p_n ≤ t μ(F_n)`. The events `F_n` are the disjointed sequence of
the events `{p_n < t}`, so they are disjoint with union `E`.

## Main results

* `TauCeti.measure_inter_setOf_exists_condExp_indicator_lt_le`: the maximal inequality.

## References

* K. L. Chung, *A note on the ergodic theorem of information theory*, Ann. Math. Statist. 32
  (1961), 612–614, the maximal lemma.
* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), proof of
  Theorem 4.3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **A maximal inequality for conditional probabilities.** For a measurable set `s`, the points
of `s` at which the conditional probability `μ[s.indicator 1 | ℱ n]` drops below `t` at some time
form a set of measure at most `t` times the measure of the set of all such points. -/
theorem measure_inter_setOf_exists_condExp_indicator_lt_le [IsFiniteMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) (ℱ : Filtration ℕ m₀) (t : ℝ) :
    μ (s ∩ {x | ∃ n, (μ[s.indicator 1 | ℱ n]) x < t}) ≤
      ENNReal.ofReal t * μ {x | ∃ n, (μ[s.indicator 1 | ℱ n]) x < t} := by
  set p : ℕ → Ω → ℝ := fun n ↦ μ[s.indicator 1 | ℱ n]
  have hp (n : ℕ) : Measurable[ℱ n] (p n) := stronglyMeasurable_condExp.measurable
  -- `F n`: the conditional probability first drops below `t` at time `n`.
  set F : ℕ → Set Ω := disjointed fun n ↦ p n ⁻¹' Iio t
  have hF (n : ℕ) : MeasurableSet[ℱ n] (F n) := by
    rw [show F n = _ from disjointed_eq_inter_compl _ n]
    exact (hp n measurableSet_Iio).inter <| .iInter fun m ↦ .iInter fun hm ↦
      ((stronglyMeasurable_condExp.mono (ℱ.mono hm.le)).measurable measurableSet_Iio).compl
  have hunion : {x | ∃ n, p n x < t} = ⋃ n, F n := by
    rw [iUnion_disjointed]
    ext x
    simp
  -- On `F n ∈ ℱ n` the set `s` has measure `∫_{F n} p n ≤ t μ(F n)`.
  have hlevel (n : ℕ) : μ (s ∩ F n) ≤ ENNReal.ofReal t * μ (F n) := by
    have hFn : MeasurableSet (F n) := ℱ.le n _ (hF n)
    have hreal : μ.real (s ∩ F n) ≤ t * μ.real (F n) := calc
      μ.real (s ∩ F n) = ∫ x in F n, s.indicator 1 x ∂μ := by
        rw [integral_indicator_one hs, measureReal_restrict_apply hs]
      _ = ∫ x in F n, p n x ∂μ :=
        (setIntegral_condExp (ℱ.le n) ((integrable_const 1).indicator hs) (hF n)).symm
      _ ≤ ∫ _ in F n, t ∂μ :=
        setIntegral_mono_on integrable_condExp.integrableOn (integrable_const t).integrableOn hFn
          fun x hx ↦ (disjointed_subset _ n hx).le
      _ = t * μ.real (F n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← ofReal_measureReal, ← ofReal_measureReal (s := F n)]
    rcases le_total 0 t with ht | ht
    · rw [← ENNReal.ofReal_mul ht]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [ENNReal.ofReal_of_nonpos (hreal.trans (mul_nonpos_of_nonpos_of_nonneg ht
        measureReal_nonneg))]
      exact zero_le
  rw [hunion, inter_iUnion]
  calc μ (⋃ n, s ∩ F n) ≤ ∑' n, μ (s ∩ F n) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal t * μ (F n) := tsum_le_tsum hlevel
    _ = ENNReal.ofReal t * μ (⋃ n, F n) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion (disjoint_disjointed _) fun n ↦ ℱ.le n _ (hF n)]

end TauCeti
