/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ThickPart
public import TauCeti.MeasureTheory.Group.OrbitImage.ModularCharacter
import TauCeti.Dynamics.Ergodic.Action.Recurrence
import TauCeti.Topology.Algebra.GroupAction.Stabilizer
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Unimodularity from finite invariant volume

For a locally finite nonzero invariant measure on a transitive space,
`modularCharacter_eq_one_of_mem_stabilizer` shows that the modular character
is trivial on a discrete stabilizer.

For a transitive action with a finite nonzero invariant measure and a discrete
stabilizer, `Measure.isMulRightInvariant_of_discreteTopology_stabilizer` gives unimodularity.
Thus `isCompact_compl_thinPart_of_discreteTopology_stabilizer` gives compact thick parts
without the separate invariance assumption of `isCompact_compl_thinPart`.
These compact sets control escape of mass in homogeneous dynamics.

## References

* R. Boutonnet, [*Lattices in semi-simple Lie groups*](
  https://www.math.u-bordeaux.fr/~rboutonnet/Lecture_notes_2019.pdf),
  Corollary 1.18, for unimodularity.
* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ch. I, for the
  compactness criterion.
-/

public section

open MeasureTheory Set Filter MulAction
open scoped Topology ENNReal NNReal Pointwise

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X] (m : Measure G) [m.IsHaarMeasure]
  {U : Set G}

variable (μ : Measure X) [NeZero μ] [SMulInvariantMeasure G X μ]

variable [IsLocallyFiniteMeasure μ] in
include μ in
omit [MeasurableSpace G] [BorelSpace G] in
/-- The modular character is trivial on a discrete stabilizer when the
transitive space carries a locally finite nonzero invariant measure. -/
theorem modularCharacter_eq_one_of_mem_stabilizer {x : X}
    [DiscreteTopology (MulAction.stabilizer G x)] {g : G} (hg : g ∈ MulAction.stabilizer G x) :
    Measure.modularCharacter g = 1 := by
  rw [MulAction.mem_stabilizer_iff] at hg
  have hd : IsDiscrete (MulAction.stabilizer G x : Set G) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨O, ho, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd 1 (Subgroup.one_mem _)
  have h1 : (1 : G) ∈ O := (show 1 ∈ O ∩ (MulAction.stabilizer G x : Set G) by rw [he]; simp).1
  obtain ⟨K, hK, hK1, hinj⟩ :=
    exists_isCompact_forall_mem_compl_thinPart_injOn_smul (X := X) (ho.mem_nhds h1)
  let U := interior K
  have hx : x ∉ thinPart X O := by
    refine mem_compl_thinPart_iff.mpr ?_
    intro a ha hax
    have h : a ∈ O ∩ (MulAction.stabilizer G x : Set G) := ⟨ha, hax⟩
    rwa [he, mem_singleton_iff] at h
  have hi : InjOn (fun a : G ↦ a • x) U := hinj x hx
  have hj : InjOn (fun a : G ↦ a • x) ((· * g) ⁻¹' U) := by
    intro a ha b hb hab
    exact mul_right_cancel (hi ha hb (by simpa only [mul_smul, hg] using hab))
  have him : (fun a : G ↦ a • x) '' ((· * g) ⁻¹' U) = (fun a : G ↦ a • x) '' U := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a * g, ha, by simp [mul_smul, hg]⟩
    rintro ⟨a, ha, rfl⟩
    have hinv : g⁻¹ • x = x := by rw [inv_smul_eq_iff, hg]
    exact ⟨a * g⁻¹, by simpa, by simp [mul_smul, hinv]⟩
  have hpos : 0 < μ ((fun a : G ↦ a • x) '' U) :=
    measure_isOpen_pos_of_smulInvariant_of_ne_zero G (NeZero.ne μ)
      (isOpenMap_smul_of_sigmaCompact x _ isOpen_interior) ⟨_, mem_image_of_mem _ hK1⟩
  have hcomp : IsCompact ((fun a : G ↦ a • x) '' K) :=
    hK.image (continuous_id.smul continuous_const)
  have hfin : μ ((fun a : G ↦ a • x) '' U) ≠ ∞ :=
    (measure_mono (image_mono interior_subset) |>.trans_lt hcomp.measure_lt_top).ne
  have h := measure_image_smul_preimage_mul_right_eq_modularCharacter_mul μ g
    (isOpenMap_smul_of_sigmaCompact x) isOpen_interior hi hj
  rw [him] at h
  apply ENNReal.coe_eq_one.mp
  apply (ENNReal.mul_left_inj hpos.ne' hfin).mp
  rw [one_mul]
  exact h.symm

variable [IsFiniteMeasure μ]

include μ in
omit [MeasurableSpace G] [BorelSpace G] in
/-- A transitive action with finite nonzero invariant measure and one discrete
stabilizer forces the modular character of the acting group to be trivial. -/
theorem modularCharacter_eq_one_of_discreteTopology_stabilizer (x : X)
    [DiscreteTopology (MulAction.stabilizer G x)] :
    (Measure.modularCharacter : G →* ℝ≥0) = 1 := by
  have := TauCeti.discreteTopology_stabilizer_of_isPretransitive (G := G) x
  apply MonoidHom.ext
  exact monoidHom_apply_eq_one_of_forall_smul_eq_self (G := G) μ Measure.modularCharacter
    TauCeti.continuous_modularCharacter
    (fun y _ hy ↦ modularCharacter_eq_one_of_mem_stabilizer μ
      (MulAction.mem_stabilizer_iff.mpr hy))

include μ in
/-- A group acting transitively with discrete stabilizers on a space of
finite invariant volume is unimodular. -/
theorem Measure.isMulRightInvariant_of_discreteTopology_stabilizer (x : X)
    [DiscreteTopology (MulAction.stabilizer G x)] : m.IsMulRightInvariant := by
  have hm := modularCharacter_eq_one_of_discreteTopology_stabilizer (G := G) μ x
  constructor
  intro g
  rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular m, hm,
    one_apply, one_smul]

include μ in
omit [MeasurableSpace G] [BorelSpace G] in
/-- Suppose a transitive action has a finite nonzero invariant measure and a discrete
stabilizer. For each open neighborhood `U` of the identity, the set of points whose
stabilizer meets `U` only at the identity is compact. -/
theorem isCompact_compl_thinPart_of_discreteTopology_stabilizer
    (x : X) [DiscreteTopology (MulAction.stabilizer G x)]
    (ho : IsOpen U) (h1 : 1 ∈ U) : IsCompact (thinPart X U)ᶜ := by
  borelize G
  let ν : Measure G := Measure.haar
  have : ν.IsMulRightInvariant := Measure.isMulRightInvariant_of_discreteTopology_stabilizer ν μ x
  have := Measure.isInvInvariant_of_isMulRightInvariant ν
  exact isCompact_compl_thinPart μ ν ho h1

end MeasureTheory
