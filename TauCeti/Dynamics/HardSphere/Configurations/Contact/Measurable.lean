/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Basic

/-!
# Measurability of hard-sphere contacts

The loci of specified contact pairs and of contact matchings are measurable in product phase space.
-/

public section

open MeasureTheory Metric Set

namespace TauCeti.HardSphere

variable {X V : Type*} [PseudoMetricSpace X] {N : ℕ}

variable [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace V]

/-- The phases having a specified unordered contact pair form a measurable set. -/
theorem measurableSet_isContactPair (ε : ℝ) (i j : Fin N) :
    MeasurableSet {Z : Fin N → X × V | s(i, j) ∈ contactPairs ε Z} := by
  by_cases hne : i ≠ j
  · have hd : Measurable fun Z : Fin N → X × V ↦ dist (Z i).fst (Z j).fst :=
      ((measurable_pi_apply i).fst).dist (measurable_pi_apply j).fst
    simpa [mk_mem_contactPairs, hne] using measurableSet_eq_fun hd measurable_const
  · simp [mk_mem_contactPairs, hne]

/-- The phases whose contacts form a matching are measurable. -/
theorem measurableSet_isContactMatching (ε : ℝ) :
    MeasurableSet {Z : Fin N → X × V | IsContactMatching ε Z} := by
  have h (i j k : Fin N) : MeasurableSet {Z : Fin N → X × V |
      s(i, j) ∈ contactPairs ε Z → s(i, k) ∈ contactPairs ε Z → j = k} := by
    by_cases he : j = k
    · simp [he]
    · have hi := (measurableSet_isContactPair (X := X) (V := V) ε i j).inter
        (measurableSet_isContactPair (X := X) (V := V) ε i k)
      convert hi.compl using 1
      ext Z
      simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, he]
      tauto
  have hset : {Z : Fin N → X × V | IsContactMatching ε Z} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ k : Fin N, {Z | s(i, j) ∈ contactPairs ε Z →
        s(i, k) ∈ contactPairs ε Z → j = k} := by
    ext Z
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using
      (isContactMatching_iff_partner_unique (Z := Z) (ε := ε))
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun k ↦ h i j k

end TauCeti.HardSphere
