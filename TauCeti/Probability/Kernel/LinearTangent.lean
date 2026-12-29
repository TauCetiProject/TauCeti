/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Basic
public import TauCeti.Probability.Kernel.Stabilizer
import TauCeti.MeasureTheory.MeasurableSpace.Projection

/-!
# Tangent spaces of stabilizers of a pointwise finite kernel

Suppose a group acts continuously and its linear representation is a closed embedding.
The tangent spaces of the stabilizers of the kernel values have a measurable graph.
It suffices to test the exponential curve at rational times. Projection of the graph
over a measurable set gives a null-measurable set of parameters for every s-finite measure.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over
  local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Subgroup Set MeasureTheory
open scoped Topology

namespace ProbabilityTheory.Kernel

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Subgroup.finiteDimensionalCompleteSpaceLinearLieAlgebra

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {G X Ω : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace.CountablyGenerated X]
  [MulAction G X] [ContinuousSMul G X] [HasOuterApproxClosed X]
  [MeasurableSpace Ω] (K : Kernel Ω X) [∀ ω, IsFiniteMeasure (K ω)]
  {ρ : G →* Eˣ} (hρ : Topology.IsClosedEmbedding ρ)

include hρ

/-- For a closed linear embedding, the tangent spaces of the stabilizers of the values of a
pointwise finite kernel have a measurable graph. -/
theorem measurableSet_mem_linearTangent_smulStabilizer :
    MeasurableSet {p : E × Ω | p.1 ∈ linearTangent ρ ((K p.2).smulStabilizer G)} := by
  have := hρ.isEmbedding.secondCountableTopology
  let := borel Eˣ
  let : BorelSpace Eˣ := ⟨rfl⟩
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  let f (q : ℚ) (p : E × Ω) := (TauCeti.expUnit ((q : ℝ) • p.1), p.2)
  have hm (q : ℚ) : Measurable (f q) :=
    (TauCeti.continuous_expUnit.measurable.comp
      (measurable_const.smul measurable_fst)).prodMk measurable_snd
  have hc (ω : Ω) : IsClosed (((K ω).smulStabilizer G).map ρ : Set Eˣ) :=
    hρ.isClosedMap _ (Measure.isClosed_smulStabilizer G _)
  convert MeasurableSet.iInter (fun q : ℚ ↦
    (K.measurableSet_mem_map_smulStabilizer hρ.measurableEmbedding).preimage (hm q)) using 1
  ext ⟨v, ω⟩
  simp only [mem_iInter, mem_preimage, mem_ofPred_eq, f]
  rw [Subgroup.mem_linearTangent_iff_mem_linearLieSubalgebra,
    Subgroup.mem_linearLieSubalgebra_iff]
  exact (hc ω).mem_linearLieAlgebra_iff_forall_rat

/-- For an s-finite measure, the parameters where the tangent space of the stabilizer
intersects a given measurable set form a null-measurable set. -/
theorem nullMeasurableSet_inter_linearTangent_smulStabilizer_nonempty
    (μ : Measure Ω) [SFinite μ] {U : Set E} (hu : MeasurableSet U) :
    NullMeasurableSet {ω |
      (U ∩ (linearTangent ρ ((K ω).smulStabilizer G) : Set E)).Nonempty} μ := by
  let D := fun ω ↦ linearTangent ρ ((K ω).smulStabilizer G)
  have he : {ω | (U ∩ (D ω : Set E)).Nonempty} =
      Prod.snd '' ((Prod.fst ⁻¹' U) ∩ {p : E × Ω | p.1 ∈ D p.2}) := by
    ext ω
    simp [Set.Nonempty]
  rw [he]
  have hg := K.measurableSet_mem_linearTangent_smulStabilizer hρ
  exact ((hu.preimage measurable_fst).inter hg).nullMeasurableSet_image_snd

end ProbabilityTheory.Kernel
