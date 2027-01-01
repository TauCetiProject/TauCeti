/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Topology.Constructions.Pi

/-!
# Normability of topological vector spaces and Tychonoff products

A topological vector space `E` over a normed field `𝕜` is normable (`IsNormableSpace 𝕜 E`) when
its topology is induced by a single `𝕜`-seminorm. For a `T₀` space this is equivalent to carrying
a `NormedSpace 𝕜` structure inducing the given topology
(`IsNormableSpace.toNormedAddCommGroup`,
`TauCeti.isNormableSpace_iff_exists_continuousLinearEquiv`).

For a dependent Tychonoff product `∀ i, E i` of `T₀` topological vector spaces over a
nontrivially normed field `𝕜`, the product topology is normable if and only if only finitely many
factors are nontrivial and every factor is normable (`TauCeti.isNormableSpace_pi_iff`):

* necessity of normability of each factor comes from the coordinate inclusion
  `LinearMap.single 𝕜 E i`, which is a topological embedding;
* necessity of finiteness of the nontrivial indices comes from the fact that the unit ball of any
  defining seminorm contains a basic product neighbourhood of `0`, which constrains only finitely
  many coordinates and therefore contains an entire coordinate line for every remaining index;
* sufficiency discards the subsingleton factors via
  `ContinuousLinearEquiv.piRestrictOfSubsingleton` and applies Mathlib's finite-product instance.

## Main declarations

* `IsNormableSpace.of_subsingleton`: every subsingleton topological vector space is normable.
* `IsNormableSpace.toNormedAddCommGroup`: a `T₀` normable space carries a `NormedAddCommGroup`
  structure inducing its topology.
* `ContinuousLinearEquiv.isNormableSpace_iff`: normability is invariant under continuous
  semilinear equivalences over an isometric isomorphism of normed fields.
* `TauCeti.isNormableSpace_iff_exists_continuousLinearEquiv`: a `T₀` space is normable iff it is
  continuously linearly equivalent to a normed space in the same universe.
* `TauCeti.isNormableSpace_pi_iff`, `TauCeti.isNormableSpace_pi_iff_finite_nontrivial`:
  characterizations of when a Tychonoff product is normable.
* `TauCeti.isNormableSpace_fun_iff`, `TauCeti.not_isNormableSpace_fun_of_infinite`: the
  constant-fibre specialization.
-/

public section

open Filter Topology

universe u

namespace IsNormableSpace

/-- Every subsingleton topological vector space is normable, via the zero seminorm. -/
theorem of_subsingleton (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [Subsingleton E] : IsNormableSpace 𝕜 E :=
  ⟨0, ⟨Subsingleton.elim _ _⟩⟩

/-- A `T₀` normable space can be endowed with a `NormedAddCommGroup` structure defining the same
topology. -/
noncomputable abbrev toNormedAddCommGroup (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [T0Space E] [IsNormableSpace 𝕜 E] :
    NormedAddCommGroup E :=
  letI : SeminormedAddCommGroup E := IsNormableSpace.toSeminormedAddCommGroup 𝕜 E
  NormedAddCommGroup.ofSeparation fun _ hx ↦ (inseparable_zero_iff_norm.2 hx).eq

end IsNormableSpace

namespace ContinuousLinearEquiv

/-- Normability is invariant under continuous semilinear equivalences over an isometric isomorphism
of normed fields. -/
theorem isNormableSpace_iff {𝕜 𝕜₂ E F : Type*} [NormedField 𝕜] [NormedField 𝕜₂]
    {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [RingHomIsometric σ₁₂]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F]
    (e : E ≃SL[σ₁₂] F) : IsNormableSpace 𝕜 E ↔ IsNormableSpace 𝕜₂ F := by
  have : RingHomIsometric σ₂₁ := .inv σ₁₂
  exact ⟨fun _ ↦ e.symm.isNormableSpace, fun _ ↦ e.isNormableSpace⟩

end ContinuousLinearEquiv

namespace TauCeti

/-- A `T₀` topological vector space over a normed field is normable if and only if it is
continuously linearly equivalent to a normed space in the same universe. -/
theorem isNormableSpace_iff_exists_continuousLinearEquiv (𝕜 : Type*) (E : Type u)
    [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T0Space E] :
    IsNormableSpace 𝕜 E ↔
      ∃ (N : Type u) (_ : NormedAddCommGroup N) (_ : NormedSpace 𝕜 N), Nonempty (E ≃L[𝕜] N) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _, _, ⟨e⟩⟩ ↦ e.isNormableSpace⟩
  let : NormedAddCommGroup E := IsNormableSpace.toNormedAddCommGroup 𝕜 E
  let : NormedSpace 𝕜 E := IsNormableSpace.toNormedSpace 𝕜 E
  exact ⟨E, inferInstance, inferInstance, ⟨ContinuousLinearEquiv.refl 𝕜 E⟩⟩

/-- Each coordinate factor of a normable product space is normable. -/
theorem isNormableSpace_of_pi (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [IsNormableSpace 𝕜 (∀ i, E i)] (i : ι) :
    IsNormableSpace 𝕜 (E i) := by
  classical
  have hl : Function.LeftInverse (fun x : ∀ j, E j ↦ x i)
      (ContinuousLinearMap.single 𝕜 E i) := fun x ↦ by simp
  exact (hl.isEmbedding (continuous_apply i)
    (ContinuousLinearMap.single 𝕜 E i).continuous).isInducing.isNormableSpace
    (f := (ContinuousLinearMap.single 𝕜 E i).toLinearMap)

/-- A product of normable spaces with only finitely many nontrivial factors is normable. -/
theorem isNormableSpace_pi_of_finite_nontrivial (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNormableSpace 𝕜 (E i)]
    (hfin : {i | Nontrivial (E i)}.Finite) : IsNormableSpace 𝕜 (∀ i, E i) := by
  have : Finite {i // Nontrivial (E i)} := hfin.to_subtype
  exact (ContinuousLinearEquiv.piRestrictOfSubsingleton 𝕜 (fun i ↦ Nontrivial (E i))
    fun i hi ↦ not_nontrivial_iff_subsingleton.mp hi).isNormableSpace

/-- If a Tychonoff product of `T₀` topological vector spaces over a nontrivially normed field is
normable, then only finitely many factors are nontrivial. -/
theorem finite_nontrivial_of_isNormableSpace_pi (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, T0Space (E i)]
    [h : IsNormableSpace 𝕜 (∀ i, E i)] : {i | Nontrivial (E i)}.Finite := by
  classical
  let : NormedAddCommGroup (∀ i, E i) := IsNormableSpace.toNormedAddCommGroup 𝕜 (∀ i, E i)
  let : NormedSpace 𝕜 (∀ i, E i) := IsNormableSpace.toNormedSpace 𝕜 (∀ i, E i)
  obtain ⟨F, hF⟩ := TauCeti.exists_finset_forall_mem_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ∀ i, E i) zero_lt_one)
  refine F.finite_toSet.subset fun j hj ↦ ?_
  by_contra hjF
  let : Nontrivial (E j) := hj
  let : NormedAddCommGroup (E j) := NormedAddCommGroup.induced (E j) (∀ i, E i)
    (LinearMap.single 𝕜 E j) (Pi.single_injective j)
  let : NormedSpace 𝕜 (E j) := NormedSpace.induced 𝕜 (E j) (∀ i, E i) (LinearMap.single 𝕜 E j)
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm 𝕜 (E j) 1
  have hmem : LinearMap.single 𝕜 E j v ∈ Metric.ball (0 : ∀ i, E i) 1 := hF _ fun i hi ↦ by
    have hij : i ≠ j := fun h ↦ hjF (h ▸ hi)
    simp [Pi.single_eq_of_ne hij]
  have hnorm : ‖LinearMap.single 𝕜 E j v‖ = ‖v‖ :=
    (MetricSpace.isometry_induced (LinearMap.single 𝕜 E j) (Pi.single_injective j))
      |>.norm_map_of_map_zero (map_zero _) v
  have hlt : ‖LinearMap.single 𝕜 E j v‖ < 1 := mem_ball_zero_iff.mp hmem
  rw [hnorm] at hlt
  exact hv.not_gt hlt

/-- **Normability of a Tychonoff product.** A product of `T₀` topological vector spaces over a
nontrivially normed field is normable if and only if only finitely many factors are nontrivial and
every factor is normable. -/
theorem isNormableSpace_pi_iff (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, T0Space (E i)] :
    IsNormableSpace 𝕜 (∀ i, E i) ↔
      {i | Nontrivial (E i)}.Finite ∧ ∀ i, IsNormableSpace 𝕜 (E i) :=
  ⟨fun _ ↦ ⟨finite_nontrivial_of_isNormableSpace_pi 𝕜, isNormableSpace_of_pi 𝕜⟩,
    fun ⟨hfin, _⟩ ↦ isNormableSpace_pi_of_finite_nontrivial 𝕜 hfin⟩

/-- A Tychonoff product of `T₀` normable spaces over a nontrivially normed field is normable if
and only if only finitely many factors are nontrivial. -/
theorem isNormableSpace_pi_iff_finite_nontrivial (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, T0Space (E i)] [∀ i, IsNormableSpace 𝕜 (E i)] :
    IsNormableSpace 𝕜 (∀ i, E i) ↔ {i | Nontrivial (E i)}.Finite :=
  ⟨fun _ ↦ finite_nontrivial_of_isNormableSpace_pi 𝕜, isNormableSpace_pi_of_finite_nontrivial 𝕜⟩

/-- A product of copies of a nontrivial `T₀` normable space over a nontrivially normed field is
normable if and only if the index type is finite. -/
theorem isNormableSpace_fun_iff (𝕜 ι E : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T0Space E]
    [IsNormableSpace 𝕜 E] [Nontrivial E] :
    IsNormableSpace 𝕜 (ι → E) ↔ Finite ι := by
  rw [isNormableSpace_pi_iff_finite_nontrivial 𝕜]
  have huniv : {(_ : ι) | Nontrivial E} = Set.univ := Set.eq_univ_of_forall fun _ ↦ inferInstance
  rw [huniv, Set.finite_univ_iff]

/-- A product of infinitely many copies of a nontrivial `T₀` topological vector space over a
nontrivially normed field is not normable. -/
theorem not_isNormableSpace_fun_of_infinite (𝕜 ι E : Type*) [NontriviallyNormedField 𝕜]
    [Infinite ι] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T0Space E]
    [Nontrivial E] : ¬ IsNormableSpace 𝕜 (ι → E) := by
  intro _
  have : IsNormableSpace 𝕜 E :=
    isNormableSpace_of_pi (E := fun _ : ι ↦ E) 𝕜 (Classical.arbitrary ι)
  have : Finite ι := (isNormableSpace_fun_iff 𝕜 ι E).mp ‹_›
  exact not_finite ι

end TauCeti
