/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

/-!
# The measure of a finite configuration of points

A configuration `(n, x)` of `n` points of a measurable space `X`, given as a tuple
`x : Fin n → X`, has the measure `∑_{i < n} δ_{x i}`, `TauCeti.configurationMeasure ⟨n, x⟩`.
A point repeated in the tuple keeps its multiplicity: `configurationMeasure ⟨2, ![a, a]⟩` is
`2 δ_a`. On a measurable set `A` the mass is the number of indices `i` with `x i ∈ A`; in
particular every value is a natural number and the total mass is `n`. The measure does not
change when the tuple is reindexed by a bijection.

## Main definitions

* `TauCeti.configurationMeasure`: the measure `∑_{i < n} δ_{x i}` of a configuration `(n, x)`.

## Main statements

* `TauCeti.configurationMeasure_apply`: on a measurable set the mass is the number of entries of
  the tuple in the set.
* `TauCeti.configurationMeasure_univ`: the total mass is the number of points.
* `TauCeti.measurable_configurationMeasure_mk`: for a fixed number of points, the measure is a
  measurable function of the tuple.
* `TauCeti.isIntegerValued_configurationMeasure`: the measure is integer-valued.
* `TauCeti.configurationMeasure_comp_equiv`: reindexing the tuple by a bijection does not change
  the measure.
* `TauCeti.configurationMeasure_apply_singleton`: for measurable singletons, the mass of `{a}` is
  the number of indices `i` with `x i = a`.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, (4.4), p. 28.
* Olav Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Lemma 1.12, p. 27.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The measure `∑_{i < n} δ_{x i}` of a configuration `(n, x)` of `n` points of a measurable
space, keeping a repeated point with its multiplicity. -/
def configurationMeasure (p : Σ n : ℕ, Fin n → X) : Measure X :=
  ∑ i, Measure.dirac (p.2 i)

/-- The measure of a configuration is the sum of the Dirac measures at its points. -/
theorem configurationMeasure_def (p : Σ n : ℕ, Fin n → X) :
    configurationMeasure p = ∑ i, Measure.dirac (p.2 i) := (rfl)

/-- The configuration without points has the zero measure. -/
@[simp]
theorem configurationMeasure_zero (x : Fin 0 → X) : configurationMeasure ⟨0, x⟩ = 0 := by
  simp [configurationMeasure_def]

/-- Adding a point `a` in front of a configuration adds `δ_a` to its measure. -/
theorem configurationMeasure_cons {n : ℕ} (a : X) (x : Fin n → X) :
    configurationMeasure ⟨n + 1, Fin.cons a x⟩ =
      Measure.dirac a + configurationMeasure ⟨n, x⟩ := by
  simp [configurationMeasure_def, Fin.sum_univ_succ]

/-- On a measurable set `A`, the measure of a configuration `(n, x)` is the number of indices
`i` with `x i ∈ A`. -/
theorem configurationMeasure_apply {n : ℕ} (x : Fin n → X) {A : Set X} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    configurationMeasure ⟨n, x⟩ A = (Finset.univ.filter fun i ↦ x i ∈ A).card := by
  simp [configurationMeasure_def, Measure.dirac_apply' _ hA, indicator_apply, Finset.sum_boole]

/-- The total mass of the measure of a configuration is its number of points. -/
@[simp]
theorem configurationMeasure_univ (p : Σ n : ℕ, Fin n → X) :
    configurationMeasure p univ = p.1 := by
  classical
  obtain ⟨n, x⟩ := p
  simp [configurationMeasure_apply x MeasurableSet.univ]

/-- For a fixed number of points, the measure of a configuration is a measurable function of the
tuple. -/
theorem measurable_configurationMeasure_mk (n : ℕ) :
    Measurable fun x : Fin n → X ↦ configurationMeasure ⟨n, x⟩ := by
  simp only [configurationMeasure_def]
  refine Finset.measurable_sum Finset.univ (f := fun i (x : Fin n → X) ↦ Measure.dirac (x i))
    fun i _ ↦ ?_
  fun_prop

/-- The measure of a configuration is finite. -/
instance (p : Σ n : ℕ, Fin n → X) : IsFiniteMeasure (configurationMeasure p) :=
  ⟨by simp⟩

/-- The measure of a configuration is integer-valued. -/
theorem isIntegerValued_configurationMeasure (p : Σ n : ℕ, Fin n → X) :
    (configurationMeasure p).IsIntegerValued :=
  Finset.isIntegerValued_sum _ fun i _ ↦ Measure.isIntegerValued_dirac (p.2 i)

/-- Reindexing a configuration by a bijection does not change its measure. -/
theorem configurationMeasure_comp_equiv {m n : ℕ} (x : Fin n → X) (e : Fin m ≃ Fin n) :
    configurationMeasure ⟨m, x ∘ e⟩ = configurationMeasure ⟨n, x⟩ := by
  simpa [configurationMeasure_def] using e.sum_comp fun i ↦ Measure.dirac (x i)

/-- For measurable singletons, the measure of a configuration `(n, x)` at a point `a` is the
number of indices `i` with `x i = a`. -/
theorem configurationMeasure_apply_singleton [MeasurableSingletonClass X] [DecidableEq X]
    {n : ℕ} (x : Fin n → X) (a : X) :
    configurationMeasure ⟨n, x⟩ {a} = (Finset.univ.filter fun i ↦ x i = a).card := by
  simp only [configurationMeasure_apply x (measurableSet_singleton a), mem_singleton_iff]

end TauCeti
