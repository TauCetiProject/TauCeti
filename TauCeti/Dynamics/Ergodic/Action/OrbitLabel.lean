/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Measure
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# A measurable label for the intersection of an atom and an orbit

Record the original label and the values of the normalized leaf measure
on a countable family of tests. These tests identify each probability.
Assume `m` is right invariant and the orbit is measurable.
If the leaf volume is positive and finite,
a fiber of the new label is the original atom intersected with the orbit.
This supplies the partition used to compare leaf measures in the entropy bound.

## References

* G. A. Margulis and G. M. Tomanov, Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces, Invent. Math. 116 (1994), 347–392, §9.3, pp. 381–383,
  doi:10.1007/BF01231565.
-/

public section

open MeasureTheory MeasurableSpace Set MulAction
open scoped ENNReal

namespace TauCeti

variable {X V Y : Type*} [MeasurableSpace X] [CountablyGenerated X] [Group V]
  [MeasurableSpace V] [MulAction V X] (m : Measure V) {a : X → Y}

/-- The original label and a countable code for the normalized leaf measure. -/
noncomputable def leafOrbitLabel (a : X → Y) (x : X) :
    Y × (MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ≥0∞) :=
  (a x, fun I ↦ normalizedLeaf m a x I.val)

@[simp] theorem leafOrbitLabel_fst (a : X → Y) (x : X) : (leafOrbitLabel m a x).1 = a x :=
  (rfl)

@[simp] theorem leafOrbitLabel_snd (a : X → Y) (x : X)
    (i : MeasureTheory.ProbabilityMeasureCodeIndex X) :
    (leafOrbitLabel m a x).2 i = normalizedLeaf m a x i.val :=
  (rfl)

/-- The orbit label is measurable for a measurable label and an s-finite measure. -/
theorem measurable_leafOrbitLabel [MeasurableSMul₂ V X] [MeasurableSpace Y] [MeasurableEq Y]
    [SFinite m] (ha : Measurable a) :
    Measurable (leafOrbitLabel m a) :=
  ha.prodMk (Measurable.of_eval fun I ↦ Measure.measurable_measure.mp
    (measurable_normalizedLeaf m ha) _ (MeasureTheory.measurableSet_probabilityMeasureCodeIndex I))

variable [MeasurableSMul V X]

/-- Right invariance makes the label constant on each atom inside an orbit. -/
theorem leafOrbitLabel_eq_of_mem [MeasurableMul V] [m.IsMulRightInvariant] {x y : X}
    (hy : a y = a x) (ho : y ∈ orbit V x) : leafOrbitLabel m a y = leafOrbitLabel m a x := by
  simp only [leafOrbitLabel, hy, normalizedLeaf_eq_of_mem m hy ho]

/-- Assume `m` is right invariant and the orbit is measurable.
If the leaf volume is positive and finite, the fiber through `x` equals the atom intersected
with the orbit of `x`. -/
theorem preimage_leafOrbitLabel_singleton [MeasurableMul V] [m.IsMulRightInvariant] {x : X}
    (ho : MeasurableSet (orbit V x))
    (hp : leafVolume m a x ≠ 0) (hf : leafVolume m a x ≠ ∞) :
    leafOrbitLabel m a ⁻¹' {leafOrbitLabel m a x} = a ⁻¹' {a x} ∩ orbit V x := by
  have := isProbabilityMeasure_normalizedLeaf m hp hf
  ext y
  constructor
  · intro hy
    have h : leafOrbitLabel m a x = leafOrbitLabel m a y :=
      (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hy)).symm
    have he : normalizedLeaf m a x = normalizedLeaf m a y :=
      Measure.ext_of_probabilityMeasureCodeIndex fun I ↦ by
        simpa only [leafOrbitLabel_snd] using congrArg (fun z ↦ z.2 I) h
    refine ⟨?_, ?_⟩
    · simpa only [leafOrbitLabel_fst, mem_preimage, mem_singleton_iff] using
        congrArg Prod.fst h.symm
    by_contra hn
    have hm := normalizedLeaf_orbit_self m ho hp hf
    rw [he, normalizedLeaf_orbit_of_notMem m a ho hn] at hm
    exact zero_ne_one hm
  · exact fun hy ↦ leafOrbitLabel_eq_of_mem m hy.1 hy.2

end TauCeti
