/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FiniteExpansion
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification
import TauCeti.Geometry.Manifold.DifferentialOperator.Peetre.Continuity
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.ScalarTopology

/-!
# Continuous families of differential operators act continuously on families of sections

Let `M` be a compact manifold without boundary and `E`, `F` smooth complex vector bundles over `M`
of finite rank, whose spaces of smooth sections carry the `C^∞` topology
(`ContMDiffSection.frameTopology`). Let `A y : Γ(E) → Γ(F)` be differential operators of order at
most `m`, indexed by a topological space `Y`, such that `y ↦ A y u` is continuous into `Γ(F)` for
every fixed section `u`; in local coordinates and frames this says that the coefficients of `A y`
depend continuously on `y` in the `C^∞` topology. This file shows that `y ↦ A y (u y)` is then
continuous for every continuous family `u y` of sections
(`TauCeti.continuous_apply_apply_of_mem_differentialOperators_section`). So continuous families of
differential operators can be composed: `y ↦ A y (B y u)` is continuous when `y ↦ B y u` is.

There is no condition on the parameter space `Y`. For a locally compact or first countable `Y` the
statement would follow from the Banach–Steinhaus theorem, for all families of continuous linear
maps. Here it follows from the finite expansion `A y u = ∑ⱼ Dⱼ(u) A y wⱼ`, in which the scalar
differential operators `Dⱼ` and the sections `wⱼ` do not depend on `y`
(`TauCeti.exists_forall_mem_differentialOperators_section_apply_eq_sum`), and the joint continuity
of the bilinear maps `(u, σ) ↦ Dⱼ(u) σ` of Fréchet spaces.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 2.17 (separately continuous bilinear maps).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §19 (continuity of differential operators on smooth sections).
-/

public section

open Bundle ContMDiffSection TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E I]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F I]
  {ι : Type*} (e : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
  {κ : Type*} (e' : κ → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet) (hcover' : ∀ x, ∃ j, x ∈ U' j)
  {m : ℕ}

include hcover hcover' in
/-- For a scalar-valued differential operator `D` on the sections of `E`, the section `D(u) σ` of
`F` depends jointly continuously on the sections `u` of `E` and `σ` of `F`. -/
private theorem continuous_apply_smul_of_mem_differentialOperators
    {D : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : D ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; V, E⟯
      C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ m) :
    letI := frameTopology (I := I) (n := ∞) e U hU
    letI := frameTopology (I := I) (n := ∞) e' U' hU'
    Continuous fun z : Cₛ^∞⟮I; V, E⟯ × Cₛ^∞⟮I; W, F⟯ ↦ D z.1 • z.2 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  let := frameUniformSpace (I := I) (n := ∞) e U hU
  have := isUniformAddGroup_frameUniformSpace (I := I) (n := ∞) e U hU
  have := completeSpace_frameTopology (I := I) (n := ∞) e U hU hcover
  have := metrizableSpace_frameTopology (I := I) (n := ∞) e U hU hcover
  have := continuousSMul_frameTopology (I := I) (n := ∞) e U hU
  let := frameUniformSpace (I := I) (n := ∞) e' U' hU'
  have := isUniformAddGroup_frameUniformSpace (I := I) (n := ∞) e' U' hU'
  have := completeSpace_frameTopology (I := I) (n := ∞) e' U' hU' hcover'
  have := metrizableSpace_frameTopology (I := I) (n := ∞) e' U' hU' hcover'
  have := continuousSMul_frameTopology (I := I) (n := ∞) e' U' hU'
  have := polynormableSpace_frameTopology_ofNormedAlgebra (𝕜' := ℝ) (I := I) (n := ∞) e' U' hU'
  let B : Cₛ^∞⟮I; V, E⟯ →ₗ[ℝ] Cₛ^∞⟮I; W, F⟯ →ₗ[ℝ] Cₛ^∞⟮I; W, F⟯ :=
    LinearMap.mk₂ ℝ (fun u σ ↦ D u • σ) (fun u v σ ↦ by simp [add_smul])
      (fun c u σ ↦ by
        ext x
        simp)
      (fun u σ τ ↦ smul_add _ _ _) (fun c u σ ↦ smul_comm _ _ _)
  refine B.continuous_uncurry_of_injective continuous_id Function.injective_id (fun σ ↦ ?_)
    fun u ↦ ?_
  · exact continuous_of_mem_differentialOperators_section
      (restrictScalars_mem_differentialOperators_iff.2
        (LinearMap.restrictScalars_comp_mem_differentialOperators
          (LinearMap.toSpanSingleton C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ _ σ) hD)) e U hU hcover e' U' hU'
  · exact continuous_smul_function_frameTopology_ofNormedAlgebra e' U' hU' (D u)

include hcover hcover' in
/-- **Continuous families of differential operators act continuously on families of sections.** On a
compact manifold without boundary, let `A y : Γ(E) → Γ(F)` be differential operators of order at
most `m` between the smooth sections of complex vector bundles, indexed by a topological space, such
that for every section `u` the sections `A y u` depend continuously on `y` in the `C^∞` topology
`ContMDiffSection.frameTopology`. If the sections `u y` depend continuously on `y`, then so do the
sections `A y (u y)`. The topologies are those of any covering families of smooth frames. -/
theorem continuous_apply_apply_of_mem_differentialOperators_section {Y : Type*} [TopologicalSpace Y]
    {A : Y → Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯}
    (hA : ∀ y, A y ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; V, E⟯
      Cₛ^∞⟮I; W, F⟯ m) {u : Y → Cₛ^∞⟮I; V, E⟯} :
    letI := frameTopology (I := I) (n := ∞) e U hU
    letI := frameTopology (I := I) (n := ∞) e' U' hU'
    (∀ v, Continuous fun y ↦ A y v) → Continuous u → Continuous fun y ↦ A y (u y) := by
  let := frameTopology (I := I) (n := ∞) e U hU
  let := frameTopology (I := I) (n := ∞) e' U' hU'
  intro hAc hu
  have := isTopologicalAddGroup_frameTopology (I := I) (n := ∞) e' U' hU'
  obtain ⟨k, D, w, hD⟩ := exists_forall_mem_differentialOperators_section_apply_eq_sum
    (I := I) (V := V) (E := E) (W := W) (F := F) m
  simp_rw [fun y ↦ hD (A y) (hA y) (u y)]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_apply_smul_of_mem_differentialOperators e U hU
    hcover e' U' hU' hcover' (D j).property).comp (hu.prodMk (hAc (w j)))

end TauCeti
