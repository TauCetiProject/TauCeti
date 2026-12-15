/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.LeafMeasure
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# A measurable label for the intersection of an atom and an orbit

Record the original label and the values of the normalized leaf measure
on a countable family of tests. These tests identify each probability.
Equal positive leaf measures can occur only on the same orbit. This
construction does not need a measurable choice of orbit representatives.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Set MulAction
open scoped ENNReal

namespace TauCeti

section Tests

variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X]

/-- A countable generating π-system with the whole space, indexed by natural numbers. -/
theorem exists_measureTest (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    ∃ T : ℕ → Set X, IsPiSystem (range T) ∧ univ ∈ range T ∧
      ‹MeasurableSpace X› = generateFrom (range T) := by
  obtain ⟨C, hc, hpi, hu, he⟩ := exists_countable_isPiSystem_generateFrom (α := X)
  obtain ⟨T, rfl⟩ := hc.exists_eq_range ⟨_, hu⟩
  exact ⟨T, hpi, hu, he⟩

/-- A sequence of sets that determines finite measures. -/
noncomputable def measureTest (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    ℕ → Set X :=
  (exists_measureTest X).choose

theorem measurableSet_measureTest (i : ℕ) : MeasurableSet (measureTest X i) := by
  have he : ‹MeasurableSpace X› = generateFrom (range (measureTest X)) :=
    (exists_measureTest X).choose_spec.2.2
  exact (generateFrom_le_iff _).mp he.ge (mem_range_self i)

/-- Evaluations on the countable test family identify any finite measure. -/
theorem measure_eq_of_test_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : ∀ i, μ (measureTest X i) = ν (measureTest X i)) : μ = ν := by
  obtain ⟨hpi, hu, he⟩ := (exists_measureTest X).choose_spec
  apply Measure.ext_of_generateFrom_of_iUnion (range (measureTest X)) (fun _ ↦ univ) he hpi
    (iUnion_const _) (fun _ ↦ hu) (fun _ ↦ measure_ne_top _ _)
  rintro _ ⟨I, rfl⟩
  exact h I

end Tests

variable {X V Y : Type*} [MeasurableSpace X] [CountablyGenerated X] [Group V]
  [MeasurableSpace V] [MulAction V X] (m : Measure V) {a : X → Y}

/-- The original label and a countable code for the conditional Haar law. -/
noncomputable def leafOrbitLabel (a : X → Y) (x : X) : Y × (ℕ → ℝ≥0∞) :=
  (a x, fun I ↦ normalizedLeaf m a x (measureTest X I))

section

variable [MeasurableSMul₂ V X] [MeasurableSpace Y] [MeasurableEq Y]

theorem measurable_leafOrbitLabel [SFinite m] (ha : Measurable a) :
    Measurable (leafOrbitLabel m a) :=
  ha.prodMk (Measurable.of_eval fun I ↦ Measure.measurable_measure.mp
    (measurable_normalizedLeaf m ha) _ (measurableSet_measureTest I))

omit [MeasurableSpace Y] [MeasurableEq Y] in
theorem leafOrbitLabel_eq_of_mem [MeasurableMul V] [m.IsMulRightInvariant] {x y : X}
    (hy : a y = a x) (ho : y ∈ orbit V x) : leafOrbitLabel m a y = leafOrbitLabel m a x := by
  simp only [leafOrbitLabel, hy, normalizedLeaf_eq_of_mem m hy ho]

end

variable [MeasurableSMul₂ V X]

/-- A positive finite orbit label cuts its original atom down to one orbit. -/
theorem atom_leafOrbitLabel [MeasurableMul V] [m.IsMulRightInvariant] {x : X}
    (ho : MeasurableSet (orbit V x))
    (hp : leafVolume m a x ≠ 0) (hf : leafVolume m a x ≠ ∞) :
    leafOrbitLabel m a ⁻¹' {leafOrbitLabel m a x} = a ⁻¹' {a x} ∩ orbit V x := by
  have := isProbabilityMeasure_normalizedLeaf m hp hf
  ext y
  constructor
  · intro hy
    have h : leafOrbitLabel m a x = leafOrbitLabel m a y :=
      (show leafOrbitLabel m a y = leafOrbitLabel m a x from hy).symm
    have he : normalizedLeaf m a x = normalizedLeaf m a y :=
      measure_eq_of_test_eq fun I ↦ congrArg (fun z ↦ z.2 I) h
    refine ⟨congrArg Prod.fst h.symm, ?_⟩
    have hm : normalizedLeaf m a x (orbit V x) = 1 := by
      rw [normalizedLeaf_apply m a x ho]
      have hset : {v : V | v • x ∈ orbit V x ∧ a (v • x) = a x} = leafSet V a x :=
        Set.ext fun v ↦ and_iff_right (show v • x ∈ orbit V x from ⟨v, rfl⟩)
      rw [hset]
      exact ENNReal.div_self hp hf
    rw [he, normalizedLeaf_apply m a y ho] at hm
    by_contra hn
    have hset : {v : V | v • y ∈ orbit V x ∧ a (v • y) = a y} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro v ⟨⟨g, hg⟩, -⟩
      change g • x = v • y at hg
      exact hn ⟨v⁻¹ * g, by simp only [mul_smul, hg, inv_smul_smul]⟩
    rw [hset] at hm
    simp at hm
  · exact fun hy ↦ leafOrbitLabel_eq_of_mem m hy.1 hy.2

end TauCeti
