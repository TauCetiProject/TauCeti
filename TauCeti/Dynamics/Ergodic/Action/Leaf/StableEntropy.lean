/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Bump
import TauCeti.Dynamics.Ergodic.Action.Leaf.Equality
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Coordinates
import TauCeti.Topology.Algebra.Group.SplitCoordinates.LocalBox
import TauCeti.Topology.Algebra.GroupAction.Stabilizer
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Entropy on a split contracting group

Suppose the action is transitive with discrete stabilizers, the contracting
transformation is ergodic and no split scale is `-1`.
The full contracting group has an increasing subordinate partition
whose conditional entropy is the total entropy. The measure entropy
`measureEntropy μ A.T.symm` is at most the logarithm of `A.haarChar`, with
equality if and only if `V` preserves `μ`. See Margulis and Tomanov (1994),
§9, Lemma 9.2 and Proposition 9.3.
-/

public section

open MeasureTheory MulAction
open scoped ENNReal

namespace TauCeti

variable {X H G E ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [Group H] [TopologicalSpace H] [MulAction H X] {V : Subgroup H}
  [IsTopologicalGroup V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [ContinuousSMul V X]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G] [MulAction G X] [ContinuousSMul G X]
  [IsPretransitive G X] [∀ x : X, DiscreteTopology (stabilizer G x)]
  [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {A : ExpandingAction μ V}
  (F : FullStableAction A G) (C : SplitCoordinates F.D E ι) (hscale : ∀ i, C.scale i ≠ -1)

include C hscale in
/-- **Full stable entropy.** Suppose the contracting transformation is ergodic
and no split scale is `-1`. A split linear action on a transitive space with
discrete stabilizers admits an increasing partition on the full contracting
leaves that computes the total entropy. -/
theorem FullStableAction.contracting_subordinate_entropy (hT : Ergodic A.T.symm μ) :
    ∃ η : SubordinatePartition H μ V StableLabel, η.Increasing A.T ∧
      conditionalLabelEntropy μ (η.label ∘ A.T) η.label = TauCeti.measureEntropy μ A.T.symm := by
  have := polishSpace_of_weaklyLocallyCompactSpace X
  have hs : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  obtain ⟨z, hz⟩ := hs.exists
  obtain ⟨L, hL, hK, hU, hsmall⟩ := C.exists_localBox z
  obtain ⟨a, ha, ha1, hrate⟩ := C.exists_hasRate
  obtain ⟨r, hr, hreg⟩ := C.exists_stable_bump L ha ha1 hrate hK
  have hpos := C.measure_bump_one_ne_zero L (μ := μ) (hL.symm ▸ hz) hK
    (isOpenMap_smul_of_sigmaCompact L.center) hr
  obtain ⟨q, hq, hmesh⟩ := C.exists_iterate_div_lift_mem_of_abs_scalar_sub_lt L
  exact F.exists_subordinate_of_coordinates hT hq ha1 (C.exists_tendsto_of_isCompact
    hscale hU)
    (C.measurable_bump L r) (fun x ↦ (C.bump_mem_Icc L r x).2) hreg hpos (C.bump_pos_subset L r)
    (C.measurable_scalar L) (C.scalar_mem_Icc L hsmall) (C.stableCoordinateOn_scalar L ha ha1 hrate)
    (fun x _ y _ ↦ hmesh x y)

include C hscale in
/-- Suppose the action is transitive with discrete stabilizers, the contracting
transformation is ergodic and no split scale is `-1`.
The log Haar factor of the full stable group bounds the total entropy.
Equality is equivalent to invariance under this group. -/
theorem FullStableAction.measureEntropy_le_log_haarChar_and_eq_iff
    (hT : Ergodic A.T.symm μ) :
    TauCeti.measureEntropy μ A.T.symm ≤ ENNReal.ofReal (Real.log A.haarChar.toReal) ∧
    (TauCeti.measureEntropy μ A.T.symm = ENNReal.ofReal (Real.log A.haarChar.toReal) ↔
      SMulInvariantMeasure V X μ) := by
  have := polishSpace_of_weaklyLocallyCompactSpace X
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨η, hinc, he⟩ := F.contracting_subordinate_entropy C hscale hT
  have : T2Space G := C.isEmbedding.t2Space
  have : T2Space V := F.isClosedEmbedding_ι.isEmbedding.t2Space
  have (x : X) := discreteTopology_stabilizer_of_continuous_injective
    F.isClosedEmbedding_ι.continuous F.isClosedEmbedding_ι.injective F.ι_smul x
  have hf := A.ae_smul_left_injective (Filter.Eventually.of_forall fun x ↦ inferInstance)
  obtain ⟨hle, -, hiff⟩ := leaf_entropy_bound_and_equality A Measure.haar η hf hinc
  rw [← he]
  exact ⟨hle, hiff⟩

end TauCeti
