/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# A maximal inequality for conditional information

Let `a : Ω → α` be a label with finitely many values and let `ℱ` be a filtration. The conditional
probability of the atom `a ⁻¹' {i}` given `ℱ n` is the conditional expectation
`p_n^i = μ[(a ⁻¹' {i}).indicator 1 | ℱ n]`, and the conditional information of `a` at `x` is
`-log p_n^(a x) x`. The information exceeds `λ` at some time exactly when `p_n^(a x) x < exp (-λ)`
for some `n`. The measure of this event is at most `card α * exp (-λ) * μ univ`
(`TauCeti.measure_setOf_exists_condExp_indicator_lt_le`, stated with `t = exp (-λ)`), uniformly in
the filtration.

For a single value `i`, stop at the first time `n` at which `p_n^i < t`. This event `F_n` lies in
`ℱ n`, so the part of the atom `a ⁻¹' {i}` it contains has measure
`∫_{F_n} p_n^i ≤ t μ(F_n)`; the events `F_n` are disjoint, so these parts have total measure at
most `t μ univ`. Summing over the finitely many values gives the bound. This uniform bound on the
supremum of the conditional information is the input of the martingale information argument for
the Shannon–McMillan–Breiman theorem (ArithmeticDynamics §2.7).

## Main results

* `TauCeti.measure_setOf_exists_condExp_indicator_lt_le`: the conditional probability of the atom
  of `a` containing `x` drops below `t` at some time on a set of measure at most
  `card α * t * μ univ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω α : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- For a single value `i` of the label, the conditional probability of the atom `a ⁻¹' {i}`
drops below `t` at some time on a part of the atom of measure at most `t * μ univ`. -/
theorem measure_inter_setOf_exists_condExp_indicator_lt_le [IsFiniteMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) (ℱ : Filtration ℕ m₀) (t : ℝ) :
    μ (s ∩ {x | ∃ n, (μ[s.indicator 1 | ℱ n]) x < t}) ≤ ENNReal.ofReal t * μ univ := by
  set p : ℕ → Ω → ℝ := fun n ↦ μ[s.indicator 1 | ℱ n]
  have hp (n : ℕ) : Measurable[ℱ n] (p n) := stronglyMeasurable_condExp.measurable
  -- `F n`: the conditional probability first drops below `t` at time `n`.
  set F : ℕ → Set Ω := fun n ↦ p n ⁻¹' Iio t ∩ ⋂ m ∈ Finset.range n, p m ⁻¹' Ici t
  have hF (n : ℕ) : MeasurableSet[ℱ n] (F n) :=
    (hp n measurableSet_Iio).inter <| Finset.measurableSet_biInter _ fun m hm ↦
      (stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.1 hm).le)).measurable
        measurableSet_Ici
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro m n hmn
    rcases hmn.lt_or_gt with h | h
    · exact Set.disjoint_left.2 fun x hm hn ↦
        not_le.2 hm.1 (mem_iInter₂.1 hn.2 m (Finset.mem_range.2 h))
    · exact Set.disjoint_left.2 fun x hm hn ↦
        not_le.2 hn.1 (mem_iInter₂.1 hm.2 n (Finset.mem_range.2 h))
  have hcover : s ∩ {x | ∃ n, p n x < t} ⊆ ⋃ n, s ∩ F n := by
    classical
    rintro x ⟨hxs, hx⟩
    refine mem_iUnion.2 ⟨Nat.find hx, hxs, Nat.find_spec hx, mem_iInter₂.2 fun m hm ↦ ?_⟩
    exact not_lt.1 (Nat.find_min hx (Finset.mem_range.1 hm))
  -- On `F n ∈ ℱ n` the atom has measure `∫_{F n} p n ≤ t μ(F n)`.
  have hlevel (n : ℕ) : μ (s ∩ F n) ≤ ENNReal.ofReal t * μ (F n) := by
    have hFn : MeasurableSet (F n) := ℱ.le n _ (hF n)
    have hreal : μ.real (s ∩ F n) ≤ t * μ.real (F n) := calc
      μ.real (s ∩ F n) = ∫ x in F n, s.indicator 1 x ∂μ := by
        rw [integral_indicator_one hs, measureReal_restrict_apply hs]
      _ = ∫ x in F n, p n x ∂μ :=
        (setIntegral_condExp (ℱ.le n) ((integrable_const 1).indicator hs) (hF n)).symm
      _ ≤ ∫ _ in F n, t ∂μ :=
        setIntegral_mono_on integrable_condExp.integrableOn (integrable_const t).integrableOn hFn
          fun x hx ↦ hx.1.le
      _ = t * μ.real (F n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← ofReal_measureReal, ← ofReal_measureReal (s := F n)]
    rcases le_total 0 t with ht | ht
    · rw [← ENNReal.ofReal_mul ht]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [ENNReal.ofReal_of_nonpos (hreal.trans (mul_nonpos_of_nonpos_of_nonneg ht
        measureReal_nonneg))]
      exact zero_le
  calc μ (s ∩ {x | ∃ n, p n x < t}) ≤ μ (⋃ n, s ∩ F n) := measure_mono hcover
    _ ≤ ∑' n, μ (s ∩ F n) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal t * μ (F n) := tsum_le_tsum hlevel
    _ = ENNReal.ofReal t * μ (⋃ n, F n) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hdisj fun n ↦ ℱ.le n _ (hF n)]
    _ ≤ ENNReal.ofReal t * μ univ := by gcongr; exact subset_univ _

/-- **A maximal inequality for conditional information.** Let `a : Ω → α` be a label with finitely
many values and measurable atoms, and let `ℱ` be a filtration. The set of points `x` at which the
conditional probability of the atom of `a` containing `x` drops below `t` at some time has measure
at most `card α * t * μ univ`. With `t = exp (-λ)`, this bounds the measure of the set where the
conditional information `-log μ[(a ⁻¹' {a x}).indicator 1 | ℱ n] x` exceeds `λ` at some time. -/
theorem measure_setOf_exists_condExp_indicator_lt_le [IsFiniteMeasure μ] [Fintype α]
    {a : Ω → α} (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) (ℱ : Filtration ℕ m₀) (t : ℝ) :
    μ {x | ∃ n, (μ[(a ⁻¹' {a x}).indicator 1 | ℱ n]) x < t} ≤
      Fintype.card α * ENNReal.ofReal t * μ univ := by
  calc μ {x | ∃ n, (μ[(a ⁻¹' {a x}).indicator 1 | ℱ n]) x < t}
      ≤ μ (⋃ i, a ⁻¹' {i} ∩ {x | ∃ n, (μ[(a ⁻¹' {i}).indicator 1 | ℱ n]) x < t}) :=
        measure_mono fun x hx ↦ mem_iUnion.2 ⟨a x, rfl, hx⟩
    _ ≤ ∑ i, μ (a ⁻¹' {i} ∩ {x | ∃ n, (μ[(a ⁻¹' {i}).indicator 1 | ℱ n]) x < t}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : α, ENNReal.ofReal t * μ univ :=
        Finset.sum_le_sum fun i _ ↦ measure_inter_setOf_exists_condExp_indicator_lt_le (ha i) ℱ t
    _ = Fintype.card α * ENNReal.ofReal t * μ univ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end TauCeti
