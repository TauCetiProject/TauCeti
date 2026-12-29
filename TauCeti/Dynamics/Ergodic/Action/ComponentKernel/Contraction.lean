/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Equivariance
public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Basic
public import TauCeti.MeasureTheory.Group.TranslationStabilizer
public import TauCeti.Topology.Algebra.Group.ContinuousAut.ContractingSubgroup
import Mathlib.Dynamics.Ergodic.Conservative
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.Probability.Kernel.Stabilizer
import TauCeti.Topology.MetricSpace.Polish.OpenEmbedding

/-!
# Contracting symmetries of component measures

Let a subgroup `P` and an element `s` of its normalizer preserve a finite measure `μ`.
Use a closed linear embedding of the acting group. Suppose that almost every
`P`-component stabilizer has tangent space contained in that of the stabilizer of `μ`.
Then almost every component has the following property. Each symmetry of the component
that conjugation by `s` contracts to the identity also preserves `μ`.

For the inverse of a split element, this controls the expanding part of the
component stabilizer in the proof of measure classification.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §§8.3 and 10.
-/

public section

open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)
open Subgroup Set Filter MeasureTheory TauCeti
open TauCeti.ContinuousAut (conj)
open scoped Topology

variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

private theorem nullMeasurableSet_componentStabilizer_test [PolishSpace G]
    (P : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ] {U : Set G} (hu : IsOpen U) :
    NullMeasurableSet {x | ∀ g ∈ U, g ∈ (actionComponentKernel P μ x).smulStabilizer G →
      g ∈ μ.smulStabilizer G} μ := by
  borelize G
  have ho : IsOpen (U \ (μ.smulStabilizer G : Set G)) :=
    hu.sdiff (μ.isClosed_smulStabilizer G)
  let K :=
    (actionComponentKernel P μ).comap (_root_.id : X → X) (measurable_id'' aeSMulInvariants_le)
  have hgraph :
      MeasurableSet {p : G × X | p.1 ∈ (actionComponentKernel P μ p.2).smulStabilizer G} :=
    K.measurableSet_mem_smulStabilizer
  have hh := ((ho.measurableSet.preimage measurable_fst).inter hgraph).nullMeasurableSet_image_snd
    (μ := μ)
  convert hh.compl using 1
  ext x
  simp
  grind

variable [IsTopologicalGroup G]
  {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ρ : G →* Eˣ} {s : G} {P : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]

/-- Suppose `P` and a normalizing element `s` preserve `μ`. If almost every component
stabilizer has tangent space contained in that of the stabilizer of `μ`, then almost
every component stabilizer intersects the contraction group of conjugation by `s`
in a subgroup of the stabilizer of `μ`. -/
theorem Topology.IsClosedEmbedding.ae_smulStabilizer_inf_contractingSubgroup_le
    [SMulInvariantMeasure P X μ] (hρ : Topology.IsClosedEmbedding ρ)
    (hn : s ∈ Subgroup.normalizer (P : Set G)) (hs : s ∈ μ.smulStabilizer G)
    (hl : ∀ᵐ x ∂μ, linearTangent ρ ((actionComponentKernel P μ x).smulStabilizer G) ≤
      linearTangent ρ (μ.smulStabilizer G)) :
    ∀ᵐ x ∂μ, (actionComponentKernel P μ x).smulStabilizer G ⊓ contractingSubgroup (conj s) ≤
      μ.smulStabilizer G := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : PolishSpace Eˣ := Units.isOpenEmbedding_val.polishSpace
  have : PolishSpace G := hρ.polishSpace
  let A (x : X) := (actionComponentKernel P μ x).smulStabilizer G
  let S (U : Set G) := {x | ∀ g ∈ U, g ∈ A x → g ∈ μ.smulStabilizer G}
  have ht : MeasurePreserving (s • ·) μ μ := Measure.mem_smulStabilizer.mp hs
  obtain ⟨B, hb, _, hB⟩ := TopologicalSpace.exists_countable_basis G
  have hr : ∀ᵐ x ∂μ, ∀ U ∈ B, x ∈ S U → ∃ᶠ n : ℕ in atTop, s ^ n • x ∈ S U := by
    refine (ae_ball_iff hb).mpr fun U hu ↦ ?_
    simpa only [smul_iterate] using ht.conservative.ae_mem_imp_frequently_image_mem
      (nullMeasurableSet_componentStabilizer_test P μ (hB.isOpen hu))
  -- Only the powers of `s` act on the returns. Counting measure suffices for equivariance.
  let D := Subgroup.zpowers s
  let _ := borel D
  have : BorelSpace D := ⟨rfl⟩
  have : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hD : NormalizesAction P D X := .of_le_normalizer (Subgroup.zpowers_le.mpr hn)
  obtain ⟨Q, hQ, h⟩ :=
    hD.exists_conull_forall_map_actionComponentKernel_eq μ (Measure.count : Measure D)
  have hq : ∀ᵐ x ∂μ, ∀ n : ℕ, s ^ n • x ∈ Q := by
    refine ae_all_iff.mpr fun n ↦ ?_
    have hp : MeasurePreserving ((s ^ n) • ·) μ μ :=
      Measure.mem_smulStabilizer.mp (pow_mem hs n)
    exact hp.quasiMeasurePreserving.ae hQ
  filter_upwards [hr, hl, hQ, hq] with x hrx hlx hx hqx g hg
  have hloc := hρ.eventually_mem_of_linearTangent_le (Measure.isClosed_smulStabilizer G _) hlx
  obtain ⟨U, hu, h1, hU⟩ := hB.mem_nhds_iff.mp hloc
  have hm : x ∈ S U := fun _ hg ↦ hU hg
  have htend := mem_contractingSubgroup.mp hg.2
  simp only [TauCeti.ContinuousAut.iterate_conj] at htend
  obtain ⟨n, hrn, hgn⟩ := ((hrx U hu hm).and_eventually
    (htend.eventually (eventually_mem_set.mpr ((hB.isOpen hu).mem_nhds h1)))).exists
  have he : (actionComponentKernel P μ x).map (s ^ n • ·) =
      actionComponentKernel P μ (s ^ n • x) :=
    h x hx ⟨s ^ n, Subgroup.npow_mem_zpowers s n⟩ (hqx n)
  have hmap := Measure.le_smulStabilizer_iff.mpr (Subgroup.smulInvariantMeasure_map_conj
    (H := (actionComponentKernel P μ x).smulStabilizer G)
    (μ := actionComponentKernel P μ x) (s ^ n))
  rw [he] at hmap
  exact (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer (pow_mem hs n)) g).mpr
    (hrn _ hgn (hmap (Subgroup.mem_map_of_mem _ hg.1)))
