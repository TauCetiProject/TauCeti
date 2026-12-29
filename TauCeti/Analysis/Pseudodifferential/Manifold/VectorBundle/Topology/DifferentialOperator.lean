/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact
import TauCeti.Geometry.Manifold.DifferentialOperator.FiniteExpansion
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.ScalarTopology
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.SmoothFamily

/-!
# Continuous families of differential operators in the pseudodifferential calculus

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a compact
manifold `M` modelled on `ℝⁿ`, `n ≠ 0`. The classical pseudodifferential operators `Γ(E) → Γ(F)` of
order `m` carry the topology of the coefficient and remainder seminorms of their local symbols
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`), and the smooth
sections carry the `C^∞` topology `ContMDiffSection.frameTopology`. This file shows that `P u`
depends jointly continuously on the operator `P` and the section `u`, and that on the differential
operators of order at most `m` the topology of the local symbols is the topology of pointwise
convergence on smooth sections: a family `y ↦ P y` of such operators is continuous if and only if
`y ↦ P y u` is continuous into `Γ(F)` for every smooth section `u`.

So a family of differential operators whose coefficients are continuous in a parameter, for the
`C^∞` topology, is a continuous family in the pseudodifferential calculus. The statements proved for
such families, for instance the continuity of the extensions to all function spaces and of the
inverses of invertible elliptic operators, then apply to it.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `continuous_apply_apply`: joint continuity of `(P, u) ↦ P u`.
* `continuous_iff_forall_continuous_apply`: for families of differential operators, continuity in
  the topology of the local symbols is continuity of `y ↦ P y u` for every smooth section `u`.

## The argument

The first statement holds because the class of `P u` in one Sobolev space depends continuously on
`P` and on `u` separately, and separately continuous bilinear maps of Fréchet spaces are
continuous. For the second, `P y u = ∑ⱼ Dⱼ(u) P y wⱼ` for differential operators `Dⱼ` and sections
`wⱼ` that do not depend on `y`
(`TauCeti.exists_forall_mem_differentialOperators_section_apply_eq_sum`), and the linear map
sending a section `σ` to the operator `u ↦ Dⱼ(u) σ` is continuous by the closed graph theorem.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* W. Rudin, *Functional Analysis*, 2nd ed., Theorems 2.15 and 2.17 (the closed graph theorem and
  separately continuous bilinear maps).
-/

public section

noncomputable section

open Bundle ContMDiffSection Module TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.sectionClassicalPseudodifferentialOperators

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {κ : Type*} (f : κ → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (f j)]
  (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (f j).baseSet) (hcover : ∀ x, ∃ j, x ∈ U j)

include hcover in
/-- **Joint continuity of the action on smooth sections.** Over a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, the section `P u` depends jointly continuously on the classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, in the topology of the local symbols, and on the smooth section `u`,
in the `C^∞` topology. The topologies on sections are the `ContMDiffSection.frameTopology` of any
covering families of smooth frames. -/
theorem continuous_apply_apply {m : ℝ} {ι : Type*} (e : ι → Trivialization V (π V E))
    [∀ i, MemTrivializationAtlas (e i)] (O : ι → Opens M)
    (hO : ∀ i, (O i : Set M) ⊆ (e i).baseSet) (hcoverO : ∀ x, ∃ i, x ∈ O i) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
    Continuous fun z : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ↦ z.1.val z.2 := by
  let := frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO
  have := isUniformAddGroup_frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO
  have := completeSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO hcoverO
  have := metrizableSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO hcoverO
  have := continuousSMul_frameTopology_ofNormedAlgebra (𝕜' := ℂ) (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) e O hO
  let := frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  have := isUniformAddGroup_frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  have := completeSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU hcover
  have := metrizableSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU hcover
  have := polynormableSpace_frameTopology_ofNormedAlgebra (𝕜' := ℂ)
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  obtain ⟨_, _, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  obtain ⟨_, _, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  -- Test `P u` in `H^0(M; F)`.
  refine (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
    m).subtype.continuous_uncurry_of_injective
      (continuous_toSectionChartSobolevSpace _ φ _ χ hχ (finBasis ℂ W) f U hU hcover 0)
      (toSectionChartSobolevSpace_injective _ φ _ χ hχ _ hφ hχφ 0)
      (continuous_toSectionChartSobolevSpace_apply _ φ _ χ hχ _ 0) fun P ↦ ?_
  exact ((sectionChartSobolevExtension _ ψ _ ρ hρ (finBasis ℂ V) _ φ _ χ hχ (finBasis ℂ W) P.val m
    0).continuous.comp (continuous_toSectionChartSobolevSpace _ ψ _ ρ hρ _ e O hO hcoverO m)).congr
      fun u ↦ sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem P.property hψ hρψ
        (sub_self m).ge u

include hcover in
/-- For a fixed scalar-valued differential operator `D` of order at most `m` on the sections of `E`,
the operator `u ↦ D(u) σ` depends continuously, in the topology of the local symbols, on the section
`σ` of `F` in the `C^∞` topology. -/
private theorem continuous_mk_toSpanSingleton_comp {m : ℕ}
    {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ∀ σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        σ).restrictScalars ℂ ∘ₗ D ∈ sectionClassicalPseudodifferentialOperators (m : ℝ)) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
    Continuous fun σ ↦ (⟨_, hD σ⟩ : sectionClassicalPseudodifferentialOperators (n := n) (V := V)
      (E := E) (W := W) (F := F) (m : ℝ)) := by
  let := frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  have := isUniformAddGroup_frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  have := completeSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU hcover
  have := metrizableSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU hcover
  have := continuousSMul_frameTopology_ofNormedAlgebra (𝕜' := ℂ) (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) f U hU
  let L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        (m : ℝ) :=
    { toFun := fun σ ↦ ⟨_, hD σ⟩
      map_add' := fun σ τ ↦ Subtype.ext <| LinearMap.ext fun u ↦ smul_add (D u) σ τ
      map_smul' := fun c σ ↦ Subtype.ext <| LinearMap.ext fun u ↦ smul_comm (D u) c σ }
  obtain ⟨_, _, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  exact continuous_of_forall_continuous_toSectionChartSobolevSpace L hφ hχφ fun u ↦
    (continuous_toSectionChartSobolevSpace _ φ _ χ hχ (finBasis ℂ W) f U hU hcover 0).comp
      (continuous_smul_function_frameTopology_ofNormedAlgebra f U hU (D u))

include hcover in
/-- **Continuous families of differential operators.** Over a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, let `P y : Γ(E) → Γ(F)` be differential operators of order at most `m`, indexed by a
topological space. The family is continuous for the coefficient and remainder seminorms of the local
symbols, as a family of classical pseudodifferential operators of order `m`, if and only if for
every smooth section `u` the sections `P y u` depend continuously on `y` in the `C^∞` topology
`ContMDiffSection.frameTopology` of a covering family of smooth frames. -/
theorem continuous_iff_forall_continuous_apply {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    {P : Y → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) (m : ℝ)}
    (hP : ∀ y, (P y).val ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ m) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
    Continuous P ↔ ∀ u, Continuous fun y ↦ (P y).val u := by
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  refine ⟨fun h u ↦ ?_, fun h ↦ ?_⟩
  · let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
      (fun x ↦ trivializationAt V E x) (fun x ↦ ⟨_, (trivializationAt V E x).open_baseSet⟩)
      fun _ ↦ subset_rfl
    exact (continuous_apply_apply f U hU hcover (fun x ↦ trivializationAt V E x)
      (fun x ↦ ⟨_, (trivializationAt V E x).open_baseSet⟩) (fun _ ↦ subset_rfl)
      fun x ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩).comp (h.prodMk continuous_const)
  obtain ⟨k, D, w, hD⟩ := exists_forall_mem_differentialOperators_section_apply_eq_sum
    (I := 𝓘(ℝ, CoordinateSpace n)) (V := V) (E := E) (W := W) (F := F) m
  have hmem (j : Fin k) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        σ).restrictScalars ℂ ∘ₗ (D j).val ∈
          sectionClassicalPseudodifferentialOperators (m : ℝ) :=
    mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
      (LinearMap.restrictScalars_comp_mem_differentialOperators _ (D j).property)
  refine (continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_mk_toSpanSingleton_comp f U hU hcover (hmem j)).comp (h (w j))).congr fun y ↦
      Subtype.ext <| LinearMap.ext fun u ↦ ?_
  rw [hD _ (hP y) u, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  rfl

end TauCeti.sectionClassicalPseudodifferentialOperators
