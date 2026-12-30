/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.LinearTangent
public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Equivariance
public import TauCeti.MeasureTheory.Group.LinearTangent
public import TauCeti.Dynamics.Ergodic.Action.SubspaceGenerators
import TauCeti.Dynamics.Ergodic.Action.ConditionalInvariance

/-!
# Infinitesimal symmetries of component measures

Let a subgroup `P` preserve a finite measure `μ` on a Polish space. Fix a linear
representation that is a closed embedding. Suppose a family
of elements normalizes `P` and generates an ergodic action. For each generator, assume
that linear conjugation is unipotent or has a spanning family of eigenvectors with
nonnegative eigenvalues. The tangent spaces of the stabilizers
of the `P`-components are then almost surely constant. If `μ ≠ 0`, each common tangent
vector gives an exponential line that preserves the original measure.

The recurrence step uses
`MeasureTheory.ae_ae_submodule_eq_of_forall_ae_smul_eq_map`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over
  local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Subgroup LinearMap Set Filter MeasureTheory ProbabilityTheory TauCeti
open scoped Topology

namespace MeasureTheory.QuasiMeasurePreserving

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
  {ρ : G →* Eˣ} {g : G} {μ : Measure X}
  [TopologicalSpace G] [TopologicalSpace X] [BorelSpace X] [ContinuousSMul G X]
  [PolishSpace X]
  [IsFiniteMeasure μ] {P : Subgroup G} [SMulInvariantMeasure P X μ]

/-- A nonsingular translation that normalizes `P` transports almost every component Lie algebra. -/
theorem ae_linearTangent_actionComponentKernel_eq_map
    [FirstCountableTopology P] [TopologicalSpace.SeparableSpace P]
    (hg : QuasiMeasurePreserving (g • ·) μ μ)
    (hn : g ∈ Subgroup.normalizer (P : Set G)) :
    ∀ᵐ x ∂μ, linearTangent ρ ((actionComponentKernel P μ (g • x)).smulStabilizer G) =
      (linearTangent ρ ((actionComponentKernel P μ x).smulStabilizer G)).map
        (Units.conjLinear ℝ (ρ g)) := by
  filter_upwards [hg.ae_actionComponentKernel_smul_eq_map hn] with x hx
  exact MeasurePreserving.linearTangent_smulStabilizer_eq_map (ρ := ρ)
    ⟨measurable_const_smul g, hx.symm⟩

end MeasureTheory.QuasiMeasurePreserving

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance] Subgroup.finiteDimensionalCompleteSpaceLinearLieAlgebra

variable {G X : Type*} [Group G] {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [MulAction G X] {P : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]
  {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] {ρ : G →* Eˣ}

/-- Suppose `μ ≠ 0` and the representation is injective. A vector tangent to the stabilizer
of almost every conditional measure is tangent to the stabilizer of `μ`. -/
theorem Function.Injective.mem_linearTangent_smulStabilizer_of_ae [MeasurableConstSMul G X]
    [StandardBorelSpace X] (hρ : Function.Injective ρ) [NeZero μ]
    (hm : m ≤ mX) {v : E}
    (h : ∀ᵐ x ∂μ, v ∈ linearTangent ρ ((condExpKernel μ m x).smulStabilizer G)) :
    v ∈ linearTangent ρ (μ.smulStabilizer G) := by
  rw [Subgroup.mem_linearTangent_iff]
  intro t
  have ht : ∀ᵐ x ∂μ, t • v ∈ linearTangent ρ ((condExpKernel μ m x).smulStabilizer G) :=
    h.mono fun x hx ↦ (linearTangent ρ ((condExpKernel μ m x).smulStabilizer G)).smul_mem t hx
  obtain ⟨_, he⟩ := ht.exists
  refine Subgroup.mem_map.mpr ⟨linearExp ρ (t • v), Measure.mem_smulStabilizer.mpr ?_,
    map_linearExp hρ he⟩
  exact measurePreserving_of_ae_condExpKernel hm (measurable_const_smul _)
    (ht.mono fun _ hx ↦ Measure.mem_smulStabilizer.mp (linearExp_mem hρ hx))

variable [TopologicalSpace G] [TopologicalSpace X] [BorelSpace X] [ContinuousSMul G X]

/-- In a closed linear embedding, the tangent space of the component stabilizer has
nonempty intersection with a given measurable set on a null measurable set of points. -/
theorem Subgroup.nullMeasurableSet_inter_linearTangent_smulStabilizer_actionComponentKernel_nonempty
    [StandardBorelSpace X] [HasOuterApproxClosed X] [MeasurableSpace E] [BorelSpace E]
    (P : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ]
    (hρ : Topology.IsClosedEmbedding ρ) {U : Set E} (hu : MeasurableSet U) :
    NullMeasurableSet {x | (U ∩ (linearTangent ρ
      ((actionComponentKernel P μ x).smulStabilizer G) : Set E)).Nonempty} μ := by
  let K := (actionComponentKernel P μ).comap (_root_.id : X → X)
    (measurable_id'' aeSMulInvariants_le)
  simpa only [K, Kernel.comap_apply, id_eq] using
    K.nullMeasurableSet_inter_linearTangent_smulStabilizer_nonempty hρ μ hu

variable [PolishSpace X]
  {S : Set G} [SMulInvariantMeasure P X μ] [ErgodicSMul (Subgroup.closure S) X μ]

/-- Suppose `ρ` is a closed embedding and `S` normalizes `P` and generates an ergodic action.
Suppose linear conjugation by each generator is unipotent or has a spanning family of
eigenvectors with nonnegative eigenvalues. The tangent space of almost every `P`-component
stabilizer then lies in the tangent space of the stabilizer of the original measure. -/
theorem Topology.IsClosedEmbedding.ae_linearTangent_smulStabilizer_le
    (hρ : Topology.IsClosedEmbedding ρ)
    (hn : S ⊆ Subgroup.normalizer (P : Set G))
    (hs : ∀ g ∈ S, (⨆ r : ℝ, ⨆ (_ : 0 ≤ r), (Units.conjLinear ℝ (ρ g)).eigenspace r) = ⊤ ∨
      IsNilpotent (Units.conjLinear ℝ (ρ g) - 1)) :
    ∀ᵐ x ∂μ, linearTangent ρ ((actionComponentKernel P μ x).smulStabilizer G) ≤
      linearTangent ρ (μ.smulStabilizer G) := by
  by_cases hzero : μ = 0
  · subst μ
    simp
  have : NeZero μ := ⟨hzero⟩
  have := hρ.isEmbedding.secondCountableTopology
  have : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let F : G →* Module.End ℝ E := (Units.conjLinear ℝ).comp ρ
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hm (U : Set E) (hu : IsOpen U) :=
    nullMeasurableSet_inter_linearTangent_smulStabilizer_actionComponentKernel_nonempty
      P μ hρ hu.measurableSet
  have he (g : G) (hg : g ∈ S) :
      ∀ᵐ x ∂μ, linearTangent ρ ((actionComponentKernel P μ (g • x)).smulStabilizer G) =
        (linearTangent ρ ((actionComponentKernel P μ x).smulStabilizer G)).map (F g) := by
    have hgμ : MeasurePreserving (g • ·) μ μ :=
      measurePreserving_smul (⟨g, Subgroup.subset_closure hg⟩ : Subgroup.closure S) μ
    exact hgμ.quasiMeasurePreserving.ae_linearTangent_actionComponentKernel_eq_map
      (ρ := ρ) (hn hg)
  filter_upwards [ae_ae_submodule_eq_of_forall_ae_smul_eq_map F hs hm he] with x hx v hv
  exact hρ.injective.mem_linearTangent_smulStabilizer_of_ae
    (aeSMulInvariants_le (M := P) (μ := μ))
    (hx.mono fun _ hy ↦ le_of_eq hy hv)
