/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# A maximal inequality for conditional expectations

Let `f` be integrable, `ℱ` a filtration and `μ` a finite measure, and write
`p_n = μ[f | ℱ n]`. Let `E` be the event that `p_n < t` for some `n`. Then the integral of `f`
over `E` is at most `t * μ E`. For `f` the indicator of a measurable set `s`, `p_n` is the
conditional probability of `s` given `ℱ n`, and the part of `s` inside `E` has measure at most
`t * μ E`.

Stop at the first time `n` at which `p_n < t`. This event `F_n` lies in `ℱ n`, so
`∫_{F_n} f = ∫_{F_n} p_n ≤ t μ(F_n)`. The events `F_n` are the disjointed sequence of
the events `{p_n < t}`, so they are disjoint with union `E`.

## Main results

* `TauCeti.setIntegral_setOf_exists_condExp_lt_le`: the maximal inequality for an integrable
  function.
* `TauCeti.measure_inter_setOf_exists_condExp_indicator_lt_le`: the maximal inequality for the
  conditional probabilities of a measurable set.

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

/-- **A maximal inequality for conditional expectations.** For an integrable `f`, let `E` be the
set of points at which the conditional expectation `μ[f | ℱ n]` drops below `t` at some time.
Then the integral of `f` over `E` is at most `t` times the measure of `E`. -/
theorem setIntegral_setOf_exists_condExp_lt_le [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (ℱ : Filtration ℕ m₀) (t : ℝ) :
    ∫ x in {x | ∃ n, (μ[f | ℱ n]) x < t}, f x ∂μ ≤
      t * μ.real {x | ∃ n, (μ[f | ℱ n]) x < t} := by
  set p : ℕ → Ω → ℝ := fun n ↦ μ[f | ℱ n]
  have hp (n : ℕ) : Measurable[ℱ n] (p n) := stronglyMeasurable_condExp.measurable
  -- `F n`: the conditional expectation first drops below `t` at time `n`.
  set F : ℕ → Set Ω := disjointed fun n ↦ p n ⁻¹' Iio t
  have hF (n : ℕ) : MeasurableSet[ℱ n] (F n) := by
    rw [show F n = _ from disjointed_eq_inter_compl _ n]
    exact (hp n measurableSet_Iio).inter <| .iInter fun m ↦ .iInter fun hm ↦
      ((stronglyMeasurable_condExp.mono (ℱ.mono hm.le)).measurable measurableSet_Iio).compl
  have hFm (n : ℕ) : MeasurableSet (F n) := ℱ.le n _ (hF n)
  have hunion : {x | ∃ n, p n x < t} = ⋃ n, F n := by
    rw [iUnion_disjointed]
    ext x
    simp
  -- On `F n ∈ ℱ n` the integral of `f` equals that of `p n`, which is less than `t`.
  have hlevel (n : ℕ) : ∫ x in F n, f x ∂μ ≤ ∫ _ in F n, t ∂μ := calc
    ∫ x in F n, f x ∂μ = ∫ x in F n, p n x ∂μ := (setIntegral_condExp (ℱ.le n) hf (hF n)).symm
    _ ≤ ∫ _ in F n, t ∂μ :=
      setIntegral_mono_on integrable_condExp.integrableOn (integrable_const t).integrableOn (hFm n)
        fun x hx ↦ (disjointed_subset _ n hx).le
  rw [hunion]
  calc ∫ x in ⋃ n, F n, f x ∂μ ≤ ∫ _ in ⋃ n, F n, t ∂μ :=
        hasSum_le hlevel (hasSum_integral_iUnion hFm (disjoint_disjointed _) hf.integrableOn)
          (hasSum_integral_iUnion hFm (disjoint_disjointed _) (integrable_const t).integrableOn)
    _ = t * μ.real (⋃ n, F n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **A maximal inequality for conditional probabilities.** For a measurable set `s`, the points
of `s` at which the conditional probability `μ[s.indicator 1 | ℱ n]` drops below `t` at some time
form a set of measure at most `t` times the measure of the set of all points of `Ω` (in or out of
`s`) at which this conditional probability drops below `t` at some time. -/
theorem measure_inter_setOf_exists_condExp_indicator_lt_le [IsFiniteMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) (ℱ : Filtration ℕ m₀) (t : ℝ) :
    μ (s ∩ {x | ∃ n, (μ[s.indicator 1 | ℱ n]) x < t}) ≤
      ENNReal.ofReal t * μ {x | ∃ n, (μ[s.indicator 1 | ℱ n]) x < t} := by
  have hreal := setIntegral_setOf_exists_condExp_lt_le (μ := μ) (f := s.indicator 1)
    ((integrable_const 1).indicator hs) ℱ t
  rw [integral_indicator_one hs, measureReal_restrict_apply hs] at hreal
  rw [← ofReal_measureReal, ← ofReal_measureReal (s := {x | ∃ n, _})]
  rcases le_total 0 t with ht | ht
  · rw [← ENNReal.ofReal_mul ht]
    exact ENNReal.ofReal_le_ofReal hreal
  · rw [ENNReal.ofReal_of_nonpos (hreal.trans (mul_nonpos_of_nonpos_of_nonneg ht
      measureReal_nonneg))]
    exact zero_le

end TauCeti
