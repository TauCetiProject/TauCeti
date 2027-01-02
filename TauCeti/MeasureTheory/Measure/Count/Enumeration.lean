/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Basic
import TauCeti.Data.Set.Card
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Matching countable enumerations of a counting measure

Two countable families of occurrences represent the same measure exactly when there is a
bijection between their indices preserving locations. Measurable singletons distinguish
locations, and countability ensures that equal extended multiplicities give equivalent
fibers, even when those fibers are infinite. Repeated locations and empty index types are
allowed. This permits constructions on enumerated occurrences to descend to measures.

The total mass of the sum of the Dirac measures at the first `k` points of a sequence is `k`
(`TauCeti.sum_ite_dirac_apply_univ`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The mass of a sum of Dirac measures on a measurable set is the extended cardinality of its
preimage. The index type need not be countable. -/
theorem sum_dirac_apply {ι X : Type*} [MeasurableSpace X] (x : ι → X) {s : Set X}
    (hs : MeasurableSet s) : (Measure.sum fun i => Measure.dirac (x i)) s = (x ⁻¹' s).encard := by
  rw [Measure.sum_apply _ hs, ← ENNReal.tsum_indicator_one]
  exact tsum_congr fun i => by
    rw [Measure.dirac_apply' _ hs, ← Set.indicator_comp_right, Pi.one_comp, Pi.one_def]

/-- The mass of a measurable set counts the indices whose optional point lies in it. -/
theorem sum_elim_dirac_apply {ι X : Type*} [MeasurableSpace X] (e : ι → Option X)
    {s : Set X} (hs : MeasurableSet s) :
    (Measure.sum fun i ↦ (e i).elim 0 Measure.dirac) s =
      ({i | ∃ x ∈ s, e i = some x} : Set ι).encard := by
  rw [Measure.sum_apply _ hs, ← ENNReal.tsum_indicator_one]
  refine tsum_congr fun i ↦ ?_
  cases h : e i with
  | none => simp [Set.indicator, h]
  | some x => by_cases hx : x ∈ s <;> simp [Measure.dirac_apply' _ hs, Set.indicator, h, hx]

/-- An optional family of Dirac masses charges a singleton exactly when the point occurs. -/
theorem sum_elim_dirac_apply_singleton_ne_zero_iff {ι X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (e : ι → Option X) (a : X) :
    (Measure.sum fun i ↦ (e i).elim 0 Measure.dirac) {a} ≠ 0 ↔ ∃ i, e i = some a := by
  rw [sum_elim_dirac_apply e (measurableSet_singleton a)]
  simp [Set.ne_empty_iff_nonempty, Set.Nonempty]

/-- The mass of a sum of Dirac measures at a singleton is the extended cardinality of
its fiber. The index type need not be countable. -/
theorem sum_dirac_apply_singleton {ι X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] (x : ι → X) (a : X) :
    (Measure.sum fun i => Measure.dirac (x i)) {a} = ENat.card {i // x i = a} := by
  rw [sum_dirac_apply x (measurableSet_singleton a), Set.preimage_singleton, Set.encard_ofPred]

/-- The sum of the Dirac measures at the first `k` points of a sequence, `k ∈ ℕ∞`, has total
mass `k`. -/
theorem sum_ite_dirac_apply_univ {X : Type*} [MeasurableSpace X] (k : ℕ∞) (x : ℕ → X) :
    (Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < k then Measure.dirac (x n) else 0) univ = k := by
  rw [Measure.sum_apply _ .univ]
  conv_rhs => rw [← Set.encard_setOf_natCast_lt k, ← ENNReal.tsum_indicator_one]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : (n : ℕ∞) < k <;> simp [hn]

/-- Two countable occurrence enumerations give the same counting measure exactly when their
indices can be matched bijectively without changing locations. Infinite multiplicities are
allowed; no sigma-finiteness assumption is needed. -/
theorem sum_dirac_eq_sum_dirac_iff_exists_equiv
    {ι ι' X : Type*} [Countable ι] [Countable ι']
    [MeasurableSpace X] [MeasurableSingletonClass X] {x : ι → X} {y : ι' → X} :
    (Measure.sum fun i => Measure.dirac (x i)) =
      (Measure.sum fun j => Measure.dirac (y j)) ↔
      ∃ e : ι ≃ ι', ∀ i, y (e i) = x i := by
  classical
  constructor
  · intro h
    have hfiber (a : X) : Nonempty ({i // x i = a} ≃ {j // y j = a}) := by
      have hmass := congrArg (fun μ : Measure X => μ {a}) h
      rw [sum_dirac_apply_singleton, sum_dirac_apply_singleton] at hmass
      exact nonempty_equiv_of_enatCard_eq (ENat.toENNReal_inj.mp hmass)
    exact ⟨Equiv.ofFiberEquiv (fun a => (hfiber a).some), Equiv.ofFiberEquiv_map _⟩
  · rintro ⟨e, he⟩
    simpa only [Function.comp_def, he] using
      (Measure.sum_comp_equiv e (fun j => Measure.dirac (y j)))

end TauCeti
