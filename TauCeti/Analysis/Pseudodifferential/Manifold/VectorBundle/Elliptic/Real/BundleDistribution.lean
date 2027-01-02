/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Conjugation.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.BundleDistribution
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Solvability
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Cokernel
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual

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
* `finiteDimensional_ker_densityTranspose_realSectionPseudodifferentialCLM`,
  `finrank_quotient_range_extendBundleDistributionCLM_real`: if `M` is compact, these `φ` form a
  finite-dimensional space, of the dimension of the cokernel of `D` on distributional sections.
* `isFredholm_of_extendBundleDistributionCLM_real_apply_eq`,
  `map_ker_of_extendBundleDistributionCLM_real_apply_eq`,
  `index_of_extendBundleDistributionCLM_real_apply_eq`,
  `mem_range_iff_of_extendBundleDistributionCLM_real_apply_eq`,
  `finrank_quotient_range_of_extendBundleDistributionCLM_real_apply_eq`: the same results for
  operators `T : X → Y` between spaces of distributional sections given by the action of `D`, if `Y`
  contains the smooth sections and every `v` with `D v ∈ Y` lies in `X`. These hypotheses hold for
  the Besov spaces, where smooth sections need not be dense.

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
  refine (waveFrontSet_extendBundleDistributionCLM_realSectionPseudodifferentialCLM_subset hD
    v).antisymm ?_
  simpa [sectionClassicalCharacteristicSet_eq_empty_iff.2 hDe] using
    waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_real_union hD v

/-- **Real elliptic operators shift Sobolev wave front sets of distributional sections exactly**:
`WF_{s - m}(D v) = WF_s(v)`. -/
theorem sobolevWaveFrontSet_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) (s : ℝ)
    (v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) =
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s v := by
  refine (sobolevWaveFrontSet_extendBundleDistributionCLM_realSectionPseudodifferentialCLM_subset hD
    s v).antisymm ?_
  simpa [sectionClassicalCharacteristicSet_eq_empty_iff.2 hDe] using
    sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_real_union hD (s - m)
      v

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
  simp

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
  rw [map_add, BundleDistribution.realPartCLM_oneTmulCLM, ofContMDiffSection_apply,
    BundleDistribution.realPartCLM_ofSection, ContinuousLinearMap.coe_coe,
    realPartCLM_extendBundleDistributionCLM_complexifyLinearMap] at h'
  simpa using h'

/-- **The index of a real elliptic operator on distributional sections** is its index
`dim ker D - dim (Γ(W) ⧸ D Γ(V))` on smooth sections. If `M` is compact, these dimensions are
finite (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_of_complexifyLinearMap`,
`TauCeti.IsSectionClassicalElliptic.finiteDimensional_coker_of_complexifyLinearMap`). -/
theorem index_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap.index =
      D.index :=
  (LinearMap.index_eq_of_regularity (extendBundleDistributionCLM_real_ofContMDiffSection hD)
    ofContMDiffSection_injective ofContMDiffSection_injective
    (fun _ _ ↦ hDe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_real_eq hD)
    (hDe.range_extendBundleDistributionCLM_real_sup_range_ofContMDiffSection_eq_top hD)).symm

/-! ### Comparison with other spaces of distributional sections -/

section Comparison

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {T : X →ₗ[ℝ] Y} {i : X →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V}
  {j : Y →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M G W}

/-- **The kernel of a real elliptic operator on a space of distributional sections is smooth.** Let
`T : X → Y` be given by the action of `D`, for injective linear maps `i : X → 𝓓'(V)` and
`j : Y → 𝓓'(W)`. If `X` contains the smooth sections of `V`, through `k : Γ(V) → X`, then the kernel
of `T` consists of the smooth solutions of `D v = 0`. -/
theorem map_ker_of_extendBundleDistributionCLM_real_apply_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hT : ∀ x, (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM (i x) = j (T x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    {k : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] X}
    (hk : ∀ u, i (k u) = ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) F V u) :
    (LinearMap.ker D).map k = LinearMap.ker T := by
  ext x
  have hx : x ∈ LinearMap.ker T ↔ i x ∈ LinearMap.ker
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap := by
    simp [hT, map_eq_zero_iff j hj]
  rw [hx, ← hDe.map_ker_extendBundleDistributionCLM_real hD, Submodule.mem_map, Submodule.mem_map]
  simp only [← hk, hi.eq_iff]

/-- Every distributional section of `W` is the sum of `D v`, for a distributional section `v` of
`V`, and an element of a space `Y` of distributional sections containing the smooth ones. -/
private theorem range_extendBundleDistributionCLM_real_sup_range_eq_top
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hsmooth : LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) G W) ≤
      LinearMap.range j) :
    LinearMap.range
        (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap ⊔
      LinearMap.range j = ⊤ :=
  top_le_iff.1 <| (hDe.range_extendBundleDistributionCLM_real_sup_range_ofContMDiffSection_eq_top
    hD).ge.trans (sup_le_sup_left hsmooth _)

/-- **The index of a real elliptic operator on a space of distributional sections.** Let
`T : X → Y` be given by the action of `D`, for injective linear maps `i : X → 𝓓'(V)` and
`j : Y → 𝓓'(W)`. If `Y` contains the smooth sections of `W`, and every distributional section `v`
with `D v ∈ Y` lies in `X`, then the index of `T` is the index of `D` on smooth sections. -/
theorem index_of_extendBundleDistributionCLM_real_apply_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hT : ∀ x, (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM (i x) = j (T x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ u y, (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u)
    (hsmooth : LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) G W) ≤
      LinearMap.range j) :
    T.index = D.index :=
  (LinearMap.index_eq_of_regularity hT hi hj hreg
    (hDe.range_extendBundleDistributionCLM_real_sup_range_eq_top hD hsmooth)).trans
    (hDe.index_extendBundleDistributionCLM_real hD)

end Comparison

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
  have := hDe.finiteDimensional_ker_of_complexifyLinearMap hD
  rw [← hDe.map_ker_extendBundleDistributionCLM_real hD]
  infer_instance

/-- **The cokernel of a real elliptic operator on distributional sections is finite-dimensional**,
over a compact manifold of positive dimension. -/
theorem finiteDimensional_quotient_range_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    FiniteDimensional ℝ (BundleDistribution 𝓘(ℝ, CoordinateSpace n) M G W ⧸ LinearMap.range
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap) := by
  have := hDe.finiteDimensional_coker_of_complexifyLinearMap hD
  exact (LinearMap.cokerEquivOfRegularity (extendBundleDistributionCLM_real_ofContMDiffSection hD)
    ofContMDiffSection_injective
    (fun _ _ ↦ hDe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_real_eq hD)
    (hDe.range_extendBundleDistributionCLM_real_sup_range_ofContMDiffSection_eq_top
      hD)).finiteDimensional

/-- **The compatibility conditions for real elliptic equations are finitely many.** On a compact
manifold of positive dimension, the dual-density tests `φ` of `W` with `Dᵗ φ = 0` form a
finite-dimensional real vector space. -/
theorem finiteDimensional_ker_densityTranspose_realSectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    FiniteDimensional ℝ (realSectionPseudodifferentialCLM D hD).densityTranspose.ker := by
  have := hDe.finiteDimensional_ker_densityTranspose_sectionPseudodifferentialCLM hD
  -- `φ ↦ φ ∘ Re` maps the kernel of `Dᵗ` to that of `D_ℂᵗ`, with left inverse `ψ ↦ ψ ∘ (1 ⊗ ·)`.
  have hmaps : ∀ φ ∈ (realSectionPseudodifferentialCLM D hD).densityTranspose.ker,
      precompCLM contMDiff_realPartCLM_bundle φ ∈
        (sectionPseudodifferentialCLM (complexifyLinearMap D) hD).densityTranspose.ker :=
    fun φ hφ ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hφ ⊢
      rw [← precompCLM_realPartCLM_densityTranspose_realSectionPseudodifferentialCLM, hφ, map_zero]
  have hleft (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W) :
      precompCLM contMDiff_oneTmulCLM_bundle (precompCLM contMDiff_realPartCLM_bundle φ) = φ :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun w ↦ by simp [precompCLM_apply]
  refine Module.Finite.of_injective
    ((precompCLM contMDiff_realPartCLM_bundle).toLinearMap.restrict hmaps) fun φ ψ h ↦ ?_
  have h' := congrArg (precompCLM contMDiff_oneTmulCLM_bundle) (congrArg Subtype.val h)
  exact Subtype.ext (by simpa [hleft] using h')

/-- **Solvability of real elliptic equations in distributional sections.** On a compact manifold of
positive dimension, a distributional section `S` of `W` is `D v` for a distributional section `v` of
`V` exactly when it vanishes at every dual-density test `φ` of `W` with `Dᵗ φ = 0`, for the density
transpose `Dᵗ` of `D`. These `φ` form a finite-dimensional space
(`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_densityTranspose_realSectionPseudodifferentialCLM`),
whose dimension is that of the cokernel
(`TauCeti.IsSectionClassicalElliptic.finrank_quotient_range_extendBundleDistributionCLM_real`). -/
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
    rw [← realPartCLM_extendBundleDistributionCLM_complexifyLinearMap, hu,
      BundleDistribution.realPartCLM_oneTmulCLM]

/-- **The dimension of the cokernel of a real elliptic operator on distributional sections.** On a
compact manifold of positive dimension, the cokernel of the action of `D` on distributional
sections has the real dimension of the space of dual-density tests `φ` of `W` with `Dᵗ φ = 0`: the
compatibility conditions of
`TauCeti.IsSectionClassicalElliptic.mem_range_extendBundleDistributionCLM_real_iff` are
independent. -/
theorem finrank_quotient_range_extendBundleDistributionCLM_real
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    Module.finrank ℝ (BundleDistribution 𝓘(ℝ, CoordinateSpace n) M G W ⧸ LinearMap.range
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap) =
        Module.finrank ℝ (realSectionPseudodifferentialCLM D hD).densityTranspose.ker := by
  have := hDe.finiteDimensional_ker_densityTranspose_realSectionPseudodifferentialCLM hD
  -- The pairing `(φ, S) ↦ S φ` of the kernel of `Dᵗ` with the distributional sections of `W`.
  let B : (realSectionPseudodifferentialCLM D hD).densityTranspose.ker →ₗ[ℝ]
      BundleDistribution 𝓘(ℝ, CoordinateSpace n) M G W →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun φ S ↦ S φ) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  -- It is nondegenerate on the kernel, since the bundle tests separate the dual-density tests.
  have hB : Function.Injective B := fun φ ψ h ↦ Subtype.ext <|
    BundleTest.ofSectionApplyCLM_injective <| ContinuousLinearMap.ext fun u ↦ by
      simpa [B] using LinearMap.congr_fun h (ofSection 𝓘(ℝ, CoordinateSpace n) G ⇑u)
  -- By the solvability criterion, the kernel of `S ↦ B · S` is the range of `D`.
  have hker : LinearMap.ker B.flip = LinearMap.range
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap := by
    ext S
    rw [hDe.mem_range_extendBundleDistributionCLM_real_iff hD, LinearMap.mem_ker]
    exact ⟨fun h φ hφ ↦ LinearMap.congr_fun h ⟨φ, hφ⟩, fun h ↦ LinearMap.ext fun φ ↦ h φ φ.property⟩
  rw [← hker, (B.flip.quotKerEquivOfSurjective (LinearMap.flip_surjective_iff₁.2 hB)).finrank_eq,
    Subspace.dual_finrank_eq]

section Comparison

variable {X Y : Type*}

section Algebraic

variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {T : X →ₗ[ℝ] Y} {i : X →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V}
  {j : Y →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M G W}

/-- **Solvability of real elliptic equations in a space of distributional sections.** On a compact
manifold of positive dimension, let `T : X → Y` be given by the action of `D`, for linear maps
`i : X → 𝓓'(V)` and `j : Y → 𝓓'(W)` with `j` injective. If every distributional section `v` with
`D v ∈ Y` lies in `X`, then `S ∈ Y` is in the range of `T` exactly when it vanishes at every
dual-density test `φ` of `W` with `Dᵗ φ = 0`, for the density transpose `Dᵗ` of `D`. -/
theorem mem_range_iff_of_extendBundleDistributionCLM_real_apply_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hT : ∀ x, (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM (i x) = j (T x))
    (hj : Function.Injective j)
    (hreg : ∀ u y, (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u) {S : Y} :
    S ∈ LinearMap.range T ↔ ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M G W,
      (realSectionPseudodifferentialCLM D hD).densityTranspose φ = 0 → j S φ = 0 := by
  rw [← hDe.mem_range_extendBundleDistributionCLM_real_iff hD, ← Submodule.mem_comap,
    LinearMap.comap_range_eq_range_of_regularity hT hj hreg]

/-- **The cokernel of a real elliptic operator on a space of distributional sections.** On a compact
manifold of positive dimension, let `T : X → Y` be given by the action of `D`, for linear maps
`i : X → 𝓓'(V)` and `j : Y → 𝓓'(W)` with `j` injective. If `Y` contains the smooth sections of `W`,
and every distributional section `v` with `D v ∈ Y` lies in `X`, then the cokernel of `T` has the
dimension of the space of dual-density tests `φ` of `W` with `Dᵗ φ = 0`. -/
theorem finrank_quotient_range_of_extendBundleDistributionCLM_real_apply_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hT : ∀ x, (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM (i x) = j (T x))
    (hj : Function.Injective j)
    (hreg : ∀ u y, (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u)
    (hsmooth : LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) G W) ≤
      LinearMap.range j) :
    Module.finrank ℝ (Y ⧸ LinearMap.range T) =
      Module.finrank ℝ (realSectionPseudodifferentialCLM D hD).densityTranspose.ker :=
  (LinearMap.cokerEquivOfRegularity hT hj hreg
    (hDe.range_extendBundleDistributionCLM_real_sup_range_eq_top hD hsmooth)).finrank_eq.trans
    (hDe.finrank_quotient_range_extendBundleDistributionCLM_real hD)

end Algebraic

/-- **Real elliptic operators are Fredholm between spaces adapted to their regularity.** On a
compact manifold of positive dimension, let `i : X → 𝓓'(V)` and `j : Y → 𝓓'(W)` be injective linear
maps from Banach spaces to the distributional sections, and let `T : X → Y` be a bounded operator
given by the action of `D`. If `Y` contains the smooth sections of `W`, and every distributional
section `v` with `D v ∈ Y` lies in `X`, then `T` is Fredholm. Smooth sections need not be dense in
`Y`. -/
theorem isFredholm_of_extendBundleDistributionCLM_real_apply_eq
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    {T : X →L[ℝ] Y} {i : X →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V}
    {j : Y →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M G W}
    (hT : ∀ x, (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM (i x) = j (T x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ u y, (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM u = j y →
      ∃ x, i x = u)
    (hsmooth : LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) G W) ≤
      LinearMap.range j) :
    T.IsFredholm := by
  have := hDe.finiteDimensional_ker_extendBundleDistributionCLM_real hD
  have := hDe.finiteDimensional_quotient_range_extendBundleDistributionCLM_real hD
  have hsup := hDe.range_extendBundleDistributionCLM_real_sup_range_eq_top hD hsmooth
  exact .of_finite_ker_coker T (LinearMap.kerEquivOfRegularity hT hi hj hreg).symm.finiteDimensional
    (LinearMap.cokerEquivOfRegularity hT hj hreg hsup).symm.finiteDimensional

end Comparison

end TauCeti.IsSectionClassicalElliptic
