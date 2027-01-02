/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Equivariance
public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Basic
public import TauCeti.MeasureTheory.Group.Translation.Stabilizer
public import TauCeti.Topology.Algebra.Group.ContinuousAut.ContractingSubgroup
import TauCeti.Dynamics.Ergodic.Conservative
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.Probability.Kernel.Stabilizer
import TauCeti.Topology.MetricSpace.Polish.OpenEmbedding

/-!
# Contracting symmetries of component measures

Let a subgroup `P` and an element `s` of its normalizer preserve a finite measure `μ`.
For an action of a Polish group, consider the stabilizer of each `P`-component measure.
For almost every component, if its stabilizer lies in that of `μ` near the identity,
then each symmetry of the component that conjugation by `s` contracts to the identity
preserves `μ`.

For a closed linear embedding of the acting group, inclusion of the tangent spaces
of the two stabilizers implies the required local inclusion.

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

private theorem nullMeasurableSet_inter_componentStabilizer_sdiff_nonempty [PolishSpace G]
    (P : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ] (U : Set G) (hu : IsOpen U) :
    NullMeasurableSet {x | (U ∩ (((actionComponentKernel P μ x).smulStabilizer G : Set G) \
      (μ.smulStabilizer G : Set G))).Nonempty} μ := by
  borelize G
  have ho : IsOpen (U \ (μ.smulStabilizer G : Set G)) :=
    hu.sdiff (μ.isClosed_smulStabilizer G)
  let K :=
    (actionComponentKernel P μ).comap (_root_.id : X → X) (measurable_id'' aeSMulInvariants_le)
  have hgraph :
      MeasurableSet {p : G × X | p.1 ∈ (actionComponentKernel P μ p.2).smulStabilizer G} := by
    simpa only [K, ProbabilityTheory.Kernel.comap_apply, id_eq] using
      K.measurableSet_mem_smulStabilizer (G := G)
  have hh := ((ho.measurableSet.preimage measurable_fst).inter hgraph).nullMeasurableSet_image_snd
    (μ := μ)
  convert hh using 1
  ext x
  simp [Set.Nonempty]
  grind

variable [IsTopologicalGroup G] {s : G} {P : Subgroup G}

/-- Suppose `P` and a normalizing element `s` preserve `μ`. For almost every `x`, if every
symmetry of the `P`-component at `x` sufficiently near the identity preserves `μ`, then every
symmetry of this component that conjugation by `s` contracts to the identity preserves `μ`. -/
theorem MeasureTheory.Measure.ae_smulStabilizer_inf_contractingSubgroup_le_of_eventually
    [PolishSpace G] (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure P X μ]
    (hn : s ∈ Subgroup.normalizer (P : Set G)) (hs : s ∈ μ.smulStabilizer G) :
    ∀ᵐ x ∂μ, (∀ᶠ g in 𝓝 (1 : G), g ∈ (actionComponentKernel P μ x).smulStabilizer G →
        g ∈ μ.smulStabilizer G) →
      (actionComponentKernel P μ x).smulStabilizer G ⊓ contractingSubgroup (conj s) ≤
        μ.smulStabilizer G := by
  let D (x : X) := ((actionComponentKernel P μ x).smulStabilizer G : Set G) \
    (μ.smulStabilizer G : Set G)
  have ht : MeasurePreserving (s • ·) μ μ := Measure.mem_smulStabilizer.mp hs
  have hr := ht.conservative.ae_innerLimit_subset_closure (D := D)
    (nullMeasurableSet_inter_componentStabilizer_sdiff_nonempty P μ)
  simp only [smul_iterate] at hr
  -- Counting measure on the cyclic subgroup gives equivariance for every return time.
  let Z := Subgroup.zpowers s
  let _ := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hZ : NormalizesAction P Z X := .of_le_normalizer (Subgroup.zpowers_le.mpr hn)
  obtain ⟨Q, hQ, h⟩ :=
    hZ.exists_conull_forall_map_actionComponentKernel_eq μ (Measure.count : Measure Z)
  have hq : ∀ᵐ x ∂μ, ∀ n : ℕ, s ^ n • x ∈ Q := by
    refine ae_all_iff.mpr fun n ↦ ?_
    have hp : MeasurePreserving ((s ^ n) • ·) μ μ :=
      Measure.mem_smulStabilizer.mp (pow_mem hs n)
    exact hp.quasiMeasurePreserving.ae hQ
  filter_upwards [hr, hQ, hq] with x hrx hx hqx hloc g hg
  by_contra hnot
  have hd (n : ℕ) : s ^ n * g * (s ^ n)⁻¹ ∈ D (s ^ n • x) := by
    refine ⟨?_, fun hg' ↦ hnot ((Subgroup.mem_normalizer_iff.mp
      (Subgroup.le_normalizer (pow_mem hs n)) g).mpr hg')⟩
    have he := h x hx (⟨s ^ n, Subgroup.npow_mem_zpowers s n⟩ : Z)
    simp only [Subgroup.smul_def] at he
    have hmap := Measure.le_smulStabilizer_iff.mpr (Subgroup.smulInvariantMeasure_map_conj
      (H := (actionComponentKernel P μ x).smulStabilizer G)
      (μ := actionComponentKernel P μ x) (s ^ n))
    rw [he (hqx n)] at hmap
    simpa only [SetLike.mem_coe, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
      hmap (Subgroup.mem_map_of_mem _ hg.1)
  have htend := mem_contractingSubgroup.mp hg.2
  simp only [TauCeti.ContinuousAut.iterate_conj] at htend
  have hcl := hrx (TauCeti.mem_innerLimit_of_tendsto (Eventually.of_forall hd) htend)
  obtain ⟨g', ⟨hmem, hfail⟩, hle⟩ :=
    ((mem_closure_iff_frequently.mp hcl).and_eventually hloc).exists
  exact hfail (hle hmem)

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {ρ : G →* Eˣ} {μ : Measure X} [IsFiniteMeasure μ]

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
  filter_upwards [μ.ae_smulStabilizer_inf_contractingSubgroup_le_of_eventually hn hs, hl]
    with x hx hle
  exact hx (hρ.eventually_mem_of_linearTangent_le (Measure.isClosed_smulStabilizer G _) hle)
