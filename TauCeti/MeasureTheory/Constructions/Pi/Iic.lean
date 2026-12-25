/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite measures on a finite product are determined by lower orthants

For a finite family of linear orders `α i`, the lower orthant below `a : ∀ i, α i` is the set
`Set.Iic a` of the points `y` with `y i ≤ a i` for every `i`. This file shows that a finite Borel
measure on `∀ i, α i` is determined by the masses of the lower orthants. For a probability measure
on `ι → ℝ` this says that the joint distribution function determines the law. It extends
`MeasureTheory.Measure.ext_of_Iic` from one coordinate to finitely many.

## Main statements

* `MeasureTheory.Measure.ext_pi_of_Iic`: two measures on a finite product of linear orders that
  agree on every lower orthant are equal, provided the first is finite.
-/

public section

open Filter Set

namespace MeasureTheory.Measure

/-- **Finite measures on a finite product are determined by lower orthants.** Two measures on
`∀ i, α i`, each `α i` a second-countable linear order with its Borel sets, that agree on every
`Set.Iic a` are equal, provided the first is finite. -/
theorem ext_pi_of_Iic {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, SecondCountableTopology (α i)] [∀ i, LinearOrder (α i)]
    [∀ i, OrderTopology (α i)] [∀ i, BorelSpace (α i)] {μ ν : Measure (∀ i, α i)}
    [IsFiniteMeasure μ] (h : ∀ a, μ (Iic a) = ν (Iic a)) : μ = ν := by
  rcases isEmpty_or_nonempty (∀ i, α i) with hα | hα
  · exact Subsingleton.elim _ _
  have (i : ι) : Nonempty (α i) := hα.map (· i)
  choose u hu hlim using fun i ↦ exists_seq_monotone_tendsto_atTop_atTop (α i)
  have hspan (i : ι) : ⋃ n, Iic (u i n) = univ :=
    iUnion_eq_univ_iff.2 fun x ↦ ((hlim i).eventually_ge_atTop x).exists
  -- The orthants `Iic (fun i ↦ u i n)` increase to the whole space.
  have hmono : Monotone fun n ↦ Iic fun i ↦ u i n := fun m n hmn ↦
    Iic_subset_Iic.2 fun i ↦ hu i hmn
  have huniv : ⋃ n, Iic (fun i ↦ u i n) = univ := iUnion_eq_univ_iff.2 fun x ↦
    (eventually_all.2 fun i ↦ (hlim i).eventually_ge_atTop (x i)).exists
  refine ext_of_generate_finite _ (generateFrom_eq_pi (C := fun i ↦ range (Iic : α i → _))
    (fun i ↦ ((borel_eq_generateFrom_Iic _).symm.trans BorelSpace.measurable_eq.symm))
    fun i ↦ ⟨fun n ↦ Iic (u i n), fun n ↦ mem_range_self _, hspan i⟩).symm
    (IsPiSystem.pi fun i ↦ isPiSystem_Iic) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    choose a ha using fun i ↦ hs i (mem_univ i)
    rw [← funext ha, pi_univ_Iic]
    exact h a
  · rw [← huniv, hmono.measure_iUnion, hmono.measure_iUnion]
    simp only [h]

end MeasureTheory.Measure
