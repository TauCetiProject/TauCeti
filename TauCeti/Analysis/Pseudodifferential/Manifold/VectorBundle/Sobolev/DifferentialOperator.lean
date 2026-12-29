/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Analysis.Normed.Operator.Dense.ClosedGraph
import TauCeti.Geometry.Manifold.DifferentialOperator.FiniteExpansion
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.ScalarTopology
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.SmoothFamily

/-!
# Continuous families of differential operators on the Sobolev scale of a vector bundle

Let `M` be a compact manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres, with the Sobolev spaces `H^s(M; E)` of chart and frame data
(`TauCeti.sectionChartSobolevSpace`). A differential operator `A : Γ(E) → Γ(F)` of order at most `m`
extends to a bounded operator `H^s(M; E) → H^q(M; F)` for `q ≤ s - m`
(`TauCeti.sectionChartSobolevExtension`). This file shows that the extension depends continuously
on `A` in the operator norm, along families `A y` indexed by a topological space such that for every
smooth section `u` the sections `A y u` depend continuously on `y` in the `C^∞` topology
`ContMDiffSection.frameTopology`
(`TauCeti.continuous_sectionChartSobolevExtension_of_forall_continuous_apply`). No local coordinates
enter the hypothesis; in local coordinates and frames it says that the coefficients of `A y` depend
continuously on `y` in the `C^∞` topology.

This applies to families `A p` that are smooth in a parameter `p` of a real normed space, in the
sense that for every smooth section `u` the sections `A p u` are jointly smooth in `p` and the point
of `M` (`TauCeti.continuous_sectionChartSobolevExtension_of_mem_differentialOperators`). For `m = 0`
the smooth case is `TauCeti.continuous_sectionChartSobolevExtension_of_map_smul`.

## The argument

There are finitely many sections `wⱼ` of `E` and scalar-valued differential operators `Dⱼ` on `Γ(E)`
of order at most `m`, independent of `y`, with `A y u = ∑ⱼ Dⱼ(u) A y wⱼ`
(`TauCeti.exists_forall_mem_differentialOperators_section_apply_eq_sum`). So it suffices that the
extension `H^s(M; E) → H^q(M; F)` of the operator `u ↦ Dⱼ(u) σ` depends continuously on the smooth
section `σ` of `F`. It is a linear map from the Fréchet space `Γ(F)` to a Banach space, and its
values on the class of a fixed smooth section `u` are the classes of the sections `Dⱼ(u) σ`, which
depend continuously on `σ`. Since the smooth sections are dense in `H^s(M; E)`, the closed graph
theorem applies.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §7 (boundedness on Sobolev spaces).
* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 2.15 (the closed graph theorem).
-/

public section

noncomputable section

open Bundle ContMDiffSection OpenPartialHomeomorph Set TopologicalSpace
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ν → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis μ ℂ W}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- For a fixed scalar-valued differential operator `D` of order at most `m` on the sections of `E`,
the extension `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of the operator `u ↦ D(u) σ` depends
continuously, in the operator norm, on the section `σ` of `F` in the `C^∞` topology. This follows
from the closed graph theorem, since the class of `D(u) σ` in `H^q(M; F)` depends continuously on
`σ` for every smooth section `u`. -/
private theorem continuous_sectionChartSobolevExtension_toSpanSingleton_comp {m : ℕ}
    {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : D ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ m)
    {o : Type*} (f : o → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (f j)]
    (U : o → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (f j).baseSet) (hcover : ∀ x, ∃ j, x ∈ U j)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s - m) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
    Continuous fun σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
        ((LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
          σ).restrictScalars ℂ ∘ₗ D) s q := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  let := frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  have := isUniformAddGroup_frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  have := completeSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU hcover
  have := metrizableSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU hcover
  have := continuousSMul_frameTopology_ofNormedAlgebra (𝕜' := ℂ) (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) f U hU
  have hmem (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        σ).restrictScalars ℂ ∘ₗ D ∈ sectionClassicalPseudodifferentialOperators (m : ℝ) :=
    mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
      (LinearMap.restrictScalars_comp_mem_differentialOperators _ hD)
  let L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        (m : ℝ) :=
    { toFun := fun σ ↦ ⟨_, hmem σ⟩
      map_add' := fun σ τ ↦ Subtype.ext <| LinearMap.ext fun u ↦ smul_add (D u) σ τ
      map_smul' := fun c σ ↦ Subtype.ext <| LinearMap.ext fun u ↦ smul_comm (D u) c σ }
  refine ((sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq ∘ₗ
    L).continuous_clm_of_denseRange (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s)
      fun u ↦ ?_).congr fun σ ↦ sectionChartSobolevExtensionLinearMap_apply ..
  refine ((continuous_toSectionChartSobolevSpace he' φ t' χ hχ b' f U hU hcover q).comp
    (continuous_smul_function_frameTopology_ofNormedAlgebra f U hU (D u))).congr fun σ ↦ ?_
  rw [LinearMap.comp_apply, sectionChartSobolevExtensionLinearMap_apply]
  exact (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (hmem σ) hψ hρψ hq u).symm

/-- **Continuous families of differential operators are continuous on the Sobolev scale.** Let
`A y : Γ(E) → Γ(F)` be differential operators of order at most `m` between the smooth sections of
complex vector bundles, in Grothendieck's sense for commutators with multiplication by
complex-valued smooth functions. Suppose that they depend continuously on a point `y` of a
topological space: for every smooth section `u` of `E` the sections `A y u` depend continuously on
`y` in the `C^∞` topology `ContMDiffSection.frameTopology` of a covering family of smooth frames of
`F`. For source chart and frame data for `E` whose chart cutoffs `ψᵢ ∘ eᵢ` add up to `1` and whose
frame cutoffs `ρᵢ` equal `1` on `eᵢ⁻¹(supp ψᵢ)`, and for any target chart and frame data for `F`,
the extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of the `A y` depend continuously on `y` in the
operator norm. -/
theorem continuous_sectionChartSobolevExtension_of_forall_continuous_apply {Y : Type*}
    [TopologicalSpace Y] {m : ℕ}
    {A : Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ y, A y ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ m)
    {o : Type*} (f : o → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (f j)]
    (U : o → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (f j).baseSet) (hcover : ∀ x, ∃ j, x ∈ U j)
    (hAc : letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
      ∀ u, Continuous fun y ↦ A y u)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s - m) :
    Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A y) s q := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  obtain ⟨k, D, w, hD⟩ := exists_forall_mem_differentialOperators_section_apply_eq_sum
    (I := 𝓘(ℝ, CoordinateSpace n)) (V := V) (E := E) (W := W) (F := F) m
  have hsum (y : Y) : A y = ∑ j, (LinearMap.toSpanSingleton
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _ (A y (w j))).restrictScalars ℂ ∘ₗ
        (D j).val := by
    ext1 u
    rw [hD (A y) (hA y) u, LinearMap.sum_apply]
    rfl
  exact (sum_mem_and_continuous_sectionChartSobolevExtension _ hψ hρψ hq fun j _ ↦
    ⟨fun y ↦ mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
      (LinearMap.restrictScalars_comp_mem_differentialOperators _ (D j).property),
    (continuous_sectionChartSobolevExtension_toSpanSingleton_comp (D j).property f U hU hcover hψ
      hρψ hq).comp (hAc (w j))⟩).2.congr fun y ↦ congrArg (fun B ↦
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' B s q) (hsum y).symm

/-- **Smooth families of differential operators are continuous on the Sobolev scale.** Let
`A p : Γ(E) → Γ(F)` be differential operators of order at most `m` between the smooth sections of
complex vector bundles, in Grothendieck's sense for commutators with multiplication by
complex-valued smooth functions. Suppose that they depend smoothly on a parameter `p` of a real
normed space: for every smooth section `u` of `E` the sections `A p u` are jointly smooth in `p` and
the point of `M`. For source chart and frame data for `E` whose chart cutoffs `ψᵢ ∘ eᵢ` add up to
`1` and whose frame cutoffs `ρᵢ` equal `1` on `eᵢ⁻¹(supp ψᵢ)`, and for any target chart and frame
data for `F`, the extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of the `A p` depend continuously
on `p` in the operator norm. -/
theorem continuous_sectionChartSobolevExtension_of_mem_differentialOperators {m : ℕ}
    {A : P → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ p, A p ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ m)
    (hAs : ∀ u, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞ fun q : P × M ↦ TotalSpace.mk' W q.2 (A q.1 u q.2))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s - m) :
    Continuous fun p ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A p) s q :=
  continuous_sectionChartSobolevExtension_of_forall_continuous_apply hA
    (fun x ↦ trivializationAt W F x) (fun x ↦ ⟨_, (trivializationAt W F x).open_baseSet⟩)
    (fun _ ↦ subset_rfl) (fun x ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩)
    (fun u ↦ continuous_frameTopology_of_contMDiff _ _ _ (hAs u)) hψ hρψ hq

end TauCeti
