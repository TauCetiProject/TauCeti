/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.Minimal
import TauCeti.Dynamics.Ergodic.Action.QuotientProbability
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.MeasureTheory.Group.Orbit.Section
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.GroupAction.Stabilizer
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Full minimal algebraic support on a connected subgroup quotient

Let `ρ` embed the ambient group as a closed subgroup of the real invertible
matrices. Use its matrix entries as algebraic coordinates. Suppose that flows
that are unipotent under `ρ` generate a subgroup that acts ergodically for a
finite measure. At a point with discrete stabilizer, assume that the image of an
algebraic set under the orbit map has positive measure. The set then contains
a coset of a closed connected subgroup that contains the acting group.
The stabilizer quotient of this subgroup at the new base point carries an
ergodic measure that projects to the given measure. No proper algebraic
subset of the subgroup has positive projected measure.

The subgroup itself need not preserve the measure. To transfer ergodicity
and minimality, it suffices that the induced map from the stabilizer quotient
to the ambient space is a measurable embedding.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

public section

open MeasureTheory MulAction Set Topology

open TauCeti

variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  {μ : Measure X} {U : Subgroup G} [ErgodicSMul U X μ] {x : X}

/-- Suppose `U` acts ergodically on `(X, μ)`. Let `K` contain `U` and lie in a minimal
algebraic support at `x`. Suppose the orbit of `x` under `K` has positive measure
and the orbit map from the stabilizer quotient is a measurable embedding.
The quotient carries a measure that projects to `μ` and is ergodic for
`U.subgroupOf K`. Its minimal algebraic support in the restricted coordinates
is all of `K`. -/
theorem TauCeti.IsMinimalAlgebraicSupport.exists_ergodicSMul_ofQuotientStabilizer
    {R : Type*} [CommSemiring R] {c : G → ι → R} {M : Set G}
    (h : IsMinimalAlgebraicSupport c x μ M) {K : Subgroup G} (hUK : U ≤ K)
    (hK : (K : Set G) ⊆ M) [MeasurableSpace (K ⧸ stabilizer K x)]
    (hf : MeasurableEmbedding (ofQuotientStabilizer K x)) (ho : μ (orbit K x) ≠ 0) :
    ∃ ν : Measure (K ⧸ stabilizer K x), MeasurePreserving (ofQuotientStabilizer K x) ν μ ∧
      ErgodicSMul (U.subgroupOf K) (K ⧸ stabilizer K x) ν ∧
      IsMinimalAlgebraicSupport (c ∘ K.subtype) (QuotientGroup.mk (1 : K)) ν univ := by
  obtain ⟨hp, he⟩ := hf.measurePreserving_and_ergodicSMul_comap_ofQuotientStabilizer hUK ho
  refine ⟨_, hp, he, ?_⟩
  let y : K ⧸ stabilizer K x := QuotientGroup.mk (1 : K)
  have hy : ofQuotientStabilizer K x y = x := by
    simp only [y, ofQuotientStabilizer_mk, one_smul]
  have hall : K.subtype ⁻¹' M = univ := eq_univ_of_forall fun k ↦ hK k.property
  rw [← hall]
  refine h.preimage_of_tendsto_ae hp.quasiMeasurePreserving.tendsto_ae (fun k _ ↦ ?_) ?_
  · rw [ofQuotientStabilizer_smul, hy, Subgroup.subtype_apply, Subgroup.smul_def]
  · rw [hall, image_univ_of_surjective (MulAction.surjective_smul K y), hf.comap_apply,
      image_univ, range_ofQuotientStabilizer]
    exact ho

variable [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [BorelSpace X]
  [ContinuousSMul G X] [IsFiniteMeasure μ]

/-- Let `ρ` embed `G` as a closed subgroup of the real invertible matrices. Suppose
that flows unipotent under `ρ` generate `U` and that `U` acts ergodically for a finite
measure. Let a set be algebraic in the matrix coordinates of `ρ`. Suppose its image
under the orbit map at a point with discrete stabilizer has positive measure.
The set contains a coset of a closed connected
subgroup containing the acting group. On the quotient by the discrete stabilizer
at the new base point, the lifted measure is ergodic for the original acting
group and has full minimal algebraic support. -/
theorem Topology.IsClosedEmbedding.exists_quotient_isMinimalAlgebraicSupport_of_generatedByFlows
    [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
    (hρ : IsClosedEmbedding ρ) (hU : U.GeneratedByFlows (fun g ↦ IsNilpotent ((ρ g).val - 1)))
    [DiscreteTopology (stabilizer G x)] {S : Set G} (hS : IsAlgebraicSet (matrixCoordinates ρ) S)
    (hs : μ ((fun g : G ↦ g • x) '' S) ≠ 0) :
    ∃ (K : Subgroup G) (a : G), U ≤ K ∧ IsClosed (K : Set G) ∧ ConnectedSpace K ∧
      (∀ k ∈ K, k * a ∈ S) ∧ DiscreteTopology (stabilizer K (a • x)) ∧
      ∀ [MeasurableSpace (K ⧸ stabilizer K (a • x))] [BorelSpace (K ⧸ stabilizer K (a • x))],
        MeasurableEmbedding (ofQuotientStabilizer K (a • x)) ∧
        ∃ ν : Measure (K ⧸ stabilizer K (a • x)),
          MeasurePreserving (ofQuotientStabilizer K (a • x)) ν μ ∧
          ErgodicSMul (U.subgroupOf K) (K ⧸ stabilizer K (a • x)) ν ∧
          IsMinimalAlgebraicSupport (matrixCoordinates (ρ.comp K.subtype))
            (QuotientGroup.mk (1 : K)) ν univ := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have := hρ.polishSpace
  have := hρ.locallyCompactSpace
  have : μ.InnerRegular := by
    have hc : Continuous (fun g : G ↦ g • x) := continuous_id.smul continuous_const
    have ho : μ (orbit G x) ≠ 0 :=
      mt (measure_mono_null (image_subset_iff.mpr fun g _ ↦ mem_orbit x g)) hs
    have hm := measurableSet_orbit G x hc
    apply hc.innerRegular_of_measure_compl_orbit_eq_zero
    rw [← orbit_eq_of_eq_top (H := ⊤) rfl] at hm ho ⊢
    exact measure_compl_orbit_eq_zero_of_le (le_top : U ≤ ⊤) hm.nullMeasurableSet ho
  obtain ⟨H, a, _, hUK, hH, hS', hmin, ho⟩ :=
    exists_subgroup_isMinimalAlgebraicSupport_of_generatedByFlows hρ hU hS hs
  let K := H.ambientConnectedComponentOfOne
  have hK : IsClosed (K : Set G) := Subgroup.isClosed_ambientConnectedComponentOfOne hH
  have hle : K ≤ H := H.ambientConnectedComponentOfOne_le
  refine ⟨K, a, hUK, hK, inferInstance, fun k hk ↦ hS' k (hle hk), ?_, ?_⟩
  · have := discreteTopology_stabilizer_of_mem_orbit (mem_orbit x a)
    rw [← stabilizer_subgroupOf]
    infer_instance
  intro _ _
  have : PolishSpace K := hK.polishSpace
  have hf := measurableEmbedding_ofQuotientStabilizer
    (show Continuous (fun k : K ↦ k • a • x) from continuous_id.smul continuous_const)
  have : NeZero μ := ⟨fun hz ↦ hs (by rw [hz]; simp)⟩
  have hp : μ (orbit K (a • x)) ≠ 0 :=
    frequently_ae_mem_iff.mp (Filter.Eventually.frequently (mem_ae_iff.mpr ho))
  have e : matrixCoordinates (ρ.comp K.subtype) = matrixCoordinates ρ ∘ K.subtype := by
    ext k i
    simp only [Function.comp_apply, matrixCoordinates_def, MonoidHom.comp_apply]
  rw [e]
  exact ⟨hf, hmin.exists_ergodicSMul_ofQuotientStabilizer hUK hle hf hp⟩
