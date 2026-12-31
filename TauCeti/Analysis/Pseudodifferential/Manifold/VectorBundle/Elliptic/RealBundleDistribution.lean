/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Conjugation.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.BundleDistribution
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.BundleDistribution

/-!
# Real elliptic equations in distributional sections

Let `V` and `W` be smooth real vector bundles of finite rank over a `σ`-compact manifold `M` of
positive dimension modelled on `ℝⁿ`, and let `D : Γ(V) → Γ(W)` be a real operator whose
complexification `D_ℂ` is an elliptic classical pseudodifferential operator of order `m`. It acts on
the distributional sections of the real bundle `V`
(`TauCeti.BundleTest.realSectionPseudodifferentialCLM`). This file transfers the elliptic theory of
`D_ℂ` on distributional sections of the complexified bundles
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.BundleDistribution`) to `D`.
The operator `D` need not be a differential operator: it may for instance be a parametrix or a power
of a real elliptic operator.

## Main results

All results are in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `waveFrontSet_extendBundleDistributionCLM_real`,
  `sobolevWaveFrontSet_extendBundleDistributionCLM_real`,
  `singularSupport_extendBundleDistributionCLM_real`: `D v` has the wave front set and the singular
  support of `v`, and `WF_{s - m}(D v) = WF_s(v)`.
* `exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_real_eq`: **elliptic regularity**. If
  `D v` is smooth, then `v` is smooth.
* `map_ker_extendBundleDistributionCLM_real`: every distributional solution of `D v = 0` is smooth.
* `comap_range_extendBundleDistributionCLM_real`: for a smooth section `f` of `W`, the equation
  `D v = f` has a distributional solution exactly when it has a smooth one.
* `index_extendBundleDistributionCLM_real`: the index of `D` on distributional sections is its index
  on smooth sections. Both count real dimensions, so there is no factor `2`, unlike for complex
  operators (`TauCeti.IsSectionClassicalElliptic.index_extendBundleDistributionCLM`).
* `finiteDimensional_ker_extendBundleDistributionCLM_real`,
  `finiteDimensional_quotient_range_extendBundleDistributionCLM_real`: if `M` is compact, the kernel
  and the cokernel of `D` on distributional sections are finite-dimensional.
* `mem_range_extendBundleDistributionCLM_real_iff`: if `M` is compact, the equation `D v = S` has a
  solution `v ∈ 𝓓'(V)` exactly when `S` vanishes at every dual-density test `φ` of `W` with
  `Dᵗ φ = 0`.

## The argument

The inclusion `v ↦ 1 ⊗ v` of the distributional sections of `V` into those of `ℂ ⊗ V` intertwines
`D` and `D_ℂ`
(`TauCeti.BundleTest.extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM`) and preserves wave
front sets, and the real part intertwines them in the other direction. Equality of wave front sets
gives regularity, and taking real parts turns solvability of `D_ℂ u = 1 ⊗ S` modulo smooth sections,
or exactly, into solvability of `D v = S`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (microlocal elliptic regularity) and §19.2 (elliptic operators on a compact manifold without
  boundary).
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct CompactConvergenceCLM

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest BundleDistribution

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {m : ℝ}
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

section SigmaCompact

variable [SigmaCompactSpace M]

/-! ### Regularity -/

/-- **Real elliptic operators preserve wave front sets of distributional sections.** -/
theorem waveFrontSet_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n)
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) =
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) v := by
  rw [← waveFrontSet_oneTmulCLM, ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM,
    hDe.waveFrontSet_extendBundleDistributionCLM hD, waveFrontSet_oneTmulCLM]

/-- **Real elliptic operators shift Sobolev wave front sets of distributional sections exactly**:
`WF_{s - m}(D v) = WF_s(v)`. -/
theorem sobolevWaveFrontSet_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) (s : ℝ)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) =
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s v := by
  rw [← sobolevWaveFrontSet_oneTmulCLM,
    ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM,
    hDe.sobolevWaveFrontSet_extendBundleDistributionCLM hD, sobolevWaveFrontSet_oneTmulCLM]

/-- **Real elliptic operators preserve singular supports of distributional sections.** -/
theorem singularSupport_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    singularSupport 𝓘(ℝ, CoordinateSpace n)
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) =
      singularSupport 𝓘(ℝ, CoordinateSpace n) v := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet,
    hDe.waveFrontSet_extendBundleDistributionCLM_real hD]

/-- **Distributional solutions of real elliptic equations with smooth right side are smooth.** If
`D v` is a smooth section of `W` for a distributional section `v` of `V`, then `v` is a smooth
section. -/
theorem exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_real_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
    (h : (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v =
      ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) G W f) :
    ∃ u, ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) F V u = v := by
  rw [← LinearMap.mem_range, mem_range_ofContMDiffSection_iff,
    ← hDe.singularSupport_extendBundleDistributionCLM_real hD v,
    ← mem_range_ofContMDiffSection_iff, h]
  exact LinearMap.mem_range_self _ f

/-! ### Kernel, range and index -/

/-- The action on distributional sections extends the operator on smooth sections. -/
private theorem extendBundleDistributionCLM_real_ofContMDiffSection
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
    (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap
        (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) F V u) =
      ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) G W (D u) := by
  simpa using extendBundleDistributionCLM_realSectionPseudodifferentialCLM_ofSection hD u

/-- **The kernel of a real elliptic operator on distributional sections is smooth**: the
distributional sections `v` of `V` with `D v = 0` are the smooth solutions of `D v = 0`. -/
theorem map_ker_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    (LinearMap.ker D).map (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) F V) =
      LinearMap.ker
        (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap :=
  LinearMap.map_ker_eq_ker_of_regularity (extendBundleDistributionCLM_real_ofContMDiffSection hD)
    ofContMDiffSection_injective
    fun _ _ ↦ hDe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_real_eq hD

/-- **Solvability with smooth data does not depend on the regularity of the solution.** A smooth
section of `W` is `D v` for a distributional section `v` of `V` exactly when it is `D v` for a
smooth section `v` of `V`. -/
theorem comap_range_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    (LinearMap.range
        (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap).comap
        (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) G W) = LinearMap.range D :=
  LinearMap.comap_range_eq_range_of_regularity
    (extendBundleDistributionCLM_real_ofContMDiffSection hD) ofContMDiffSection_injective
    fun _ _ ↦ hDe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_real_eq hD

/-- **Real elliptic equations are solvable modulo smooth sections**: every distributional section of
`W` is the sum of `D v`, for a distributional section `v` of `V`, and a smooth section. -/
theorem range_extendBundleDistributionCLM_real_sup_range_ofContMDiffSection_eq_top
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    LinearMap.range
        (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap ⊔
      LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) G W) = ⊤ := by
  refine eq_top_iff.2 fun S _ ↦ ?_
  -- Solve `D_ℂ u + f = 1 ⊗ S` with `f` smooth, and take real parts.
  have hS : BundleDistribution.oneTmulCLM S ∈ LinearMap.range (sectionPseudodifferentialCLM
      (complexifyLinearMap D) hD).extendBundleDistributionCLM.toLinearMap ⊔
        LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) (Complexification G)
          fun x ↦ ℂ ⊗[ℝ] W x) := by
    rw [hDe.range_extendBundleDistributionCLM_sup_range_ofContMDiffSection_eq_top hD]
    exact Submodule.mem_top
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨f, rfl⟩, h⟩ := Submodule.mem_sup.1 hS
  refine Submodule.mem_sup.2 ⟨_, ⟨BundleDistribution.realPartCLM u, rfl⟩, _,
    ⟨realPartLinearMap 𝓘(ℝ, CoordinateSpace n) G ∞ W f, rfl⟩, ?_⟩
  have h' := congrArg BundleDistribution.realPartCLM h
  rw [map_add, realPartCLM_oneTmulCLM, ofContMDiffSection_apply, realPartCLM_ofSection,
    ContinuousLinearMap.coe_coe,
    realPartCLM_extendBundleDistributionCLM_complexifyLinearMap] at h'
  simpa using h'

/-- **The index of a real elliptic operator on distributional sections** is its index
`dim ker D - dim (Γ(W) ⧸ D Γ(V))` on smooth sections. If `M` is compact, these dimensions are
finite. -/
theorem index_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap.index =
      D.index :=
  (LinearMap.index_eq_of_regularity (extendBundleDistributionCLM_real_ofContMDiffSection hD)
    ofContMDiffSection_injective ofContMDiffSection_injective
    (fun _ _ ↦ hDe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_real_eq hD)
    (hDe.range_extendBundleDistributionCLM_real_sup_range_ofContMDiffSection_eq_top hD)).symm

end SigmaCompact

/-! ### Compact manifolds -/

variable [CompactSpace M]

/-- **The distributional solutions of `D v = 0` form a finite-dimensional space**, for a real
elliptic operator `D` over a compact manifold of positive dimension. -/
theorem finiteDimensional_ker_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    FiniteDimensional ℝ (LinearMap.ker
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap) := by
  have : FiniteDimensional ℝ (LinearMap.ker D) := finiteDimensional_ker_of_complexifyLinearMap
    (hDe.finiteDimensional_ker_restrictScalars hD)
  rw [← hDe.map_ker_extendBundleDistributionCLM_real hD]
  infer_instance

/-- **The cokernel of a real elliptic operator on distributional sections is finite-dimensional**,
over a compact manifold of positive dimension. -/
theorem finiteDimensional_quotient_range_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    FiniteDimensional ℝ (BundleDistribution 𝓘(ℝ, CoordinateSpace n) M G W ⧸ LinearMap.range
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap) := by
  have := hDe.finiteDimensional_coker hD
  have : FiniteDimensional ℝ (_ ⧸ LinearMap.range (complexifyLinearMap D)) :=
    Module.Finite.trans ℂ _
  have : FiniteDimensional ℝ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ ⧸ LinearMap.range D) :=
    finiteDimensional_quotient_range_of_complexifyLinearMap
      (Submodule.Quotient.restrictScalarsEquiv ℝ _).symm.finiteDimensional
  exact (LinearMap.cokerEquivOfRegularity (extendBundleDistributionCLM_real_ofContMDiffSection hD)
    ofContMDiffSection_injective
    (fun _ _ ↦ hDe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_real_eq hD)
    (hDe.range_extendBundleDistributionCLM_real_sup_range_ofContMDiffSection_eq_top
      hD)).finiteDimensional

/-- **Solvability of real elliptic equations in distributional sections.** On a compact manifold of
positive dimension, a distributional section `S` of `W` is `D v` for a distributional section `v` of
`V` exactly when it vanishes at every dual-density test `φ` of `W` with `Dᵗ φ = 0`, for the density
transpose `Dᵗ` of `D`. -/
theorem mem_range_extendBundleDistributionCLM_real_iff
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    {S : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M G W} :
    S ∈ LinearMap.range
        (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap ↔
      ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W,
        (realSectionPseudodifferentialCLM D hD).densityTranspose φ = 0 → S φ = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ φ hφ
    simp [ContinuousLinearMap.extendBundleDistributionCLM_apply, hφ]
  · intro hS
    -- `1 ⊗ S` satisfies the criterion for `D_ℂ`, since `Dᵗ (ψ ∘ (1 ⊗ ·)) = (D_ℂᵗ ψ) ∘ (1 ⊗ ·)`.
    obtain ⟨u, hu⟩ := (hDe.mem_range_extendBundleDistributionCLM_iff hD
      (S := BundleDistribution.oneTmulCLM S)).2 fun ψ hψ ↦ by
        rw [BundleDistribution.oneTmulCLM_apply]
        refine hS _ ?_
        rw [← precompCLM_oneTmulCLM_densityTranspose_complexifyLinearMap, hψ, map_zero]
    refine ⟨BundleDistribution.realPartCLM u, ?_⟩
    rw [ContinuousLinearMap.coe_coe] at hu ⊢
    rw [← realPartCLM_extendBundleDistributionCLM_complexifyLinearMap, hu, realPartCLM_oneTmulCLM]

end TauCeti.IsSectionClassicalElliptic
