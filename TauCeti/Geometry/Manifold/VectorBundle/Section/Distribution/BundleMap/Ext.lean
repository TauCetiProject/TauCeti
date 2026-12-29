/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing

/-!
# Distributional sections are determined by their contractions

Let `V → M` be a smooth real vector bundle of finite rank over a finite-dimensional Hausdorff
boundaryless Lindelöf manifold. A smooth section `ε` of the dual bundle `V* = Hom(V, ℝ)` contracts a
distributional section `T` of `V` to the scalar distribution `⟨T, ε⟩`
(`TauCeti.BundleDistribution.mapCLM`). This file proves that a distributional section is determined
by all these contractions (`TauCeti.BundleDistribution.eq_of_forall_mapCLM_eq`). Likewise a
functional on the plain tests of `V`, without density factor, is determined by its values on the
tests `φ s` for scalar tests `φ` and smooth sections `s` of `V`
(`TauCeti.BundleTest.eq_of_forall_smulSectionCLM_eq`), that is by its contractions
`φ ↦ T (φ s)` (`TauCeti.BundleTest.smulSectionDualCLM`).

Near each point, in a cut-off frame `eⱼ = ψ t⁻¹ bⱼ` with dual frame `εʲ = ψ bⱼ* ∘ t`, a dual-density
test `τ` supported where `ψ = 1` is `∑ⱼ τ(eⱼ) εʲ`, so `T τ` is a sum of values of the contractions
`⟨T, εʲ⟩`. Dually a test `τ` of `V` supported there is `∑ⱼ εʲ(τ) eⱼ`. Functionals agreeing on the
tests supported in each member of an open cover are equal
(`TauCeti.BundleTest.eq_of_forall_tsupport_subset`).

## Main declarations

* `TauCeti.BundleDistribution.eq_of_forall_mapCLM_eq`: a distributional section of `V` is
  determined by its contractions with the smooth sections of `V*`.
* `TauCeti.BundleTest.eq_of_forall_smulSectionCLM_eq`: a functional on the tests of `V` is
  determined by its values on the tests `φ s`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds, with values in vector bundles).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [I.Boundaryless] [LindelofSpace M] in
/-- **Expansion of a dual-density test in a cut-off frame.** Where the cutoff `ψ` of a cut-off frame
`eⱼ = ψ t⁻¹ bⱼ` with dual frame `εʲ = ψ bⱼ* ∘ t` is `1`, a dual-density test `τ` of `V` is
`∑ⱼ τ(eⱼ) εʲ`. -/
private theorem sum_precompCLM_cutoffDualFrame_toSpanSingletonSection {y : M}
    {ψ : C^∞⟮I, M; ℝ⟯} (hψ : tsupport ψ ⊆ (trivializationAt F V y).baseSet)
    (τ : DualDensityTest I M F V) (hτ : ∀ x, τ x ≠ 0 → ψ x = 1) :
    ∑ j, BundleTest.precompCLM (W := Trivial M ℝ)
        ((trivializationAt F V y).contMDiff_cutoffDualFrame hψ
          (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j)))
        (BundleTest.precompCLM (contMDiff_toSpanSingletonSection
          ((trivializationAt F V y).cutoffFrameSection ψ hψ (Module.finBasis ℝ F j))) τ) = τ := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [BundleTest.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [BundleTest.precompCLM_apply, ContinuousLinearMap.comp_apply,
    toSpanSingletonSection_apply]
  rw [← map_sum, (trivializationAt F V y).sum_cutoffDualFrame_smul_cutoffFrameSection
    (Module.finBasis ℝ F) hψ x v]
  by_cases hx : τ x = 0
  · rw [hx, zero_apply, zero_apply]
  · rw [hτ x hx, one_pow, one_smul]

/-- **A distributional section is determined by its contractions** with the smooth sections of the
dual bundle `V* = Hom(V, ℝ)`. The values may lie in any topological vector space `U`. -/
theorem eq_of_forall_mapCLM_eq {U : Type} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousConstSMul ℝ U] {S T : BundleDistribution I M F V U}
    (h : ∀ (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))),
      mapCLM hε S = mapCLM hε T) :
    S = T := by
  -- Around each point `y`, a cutoff `ψ y` supported in the base set of the trivialization at `y`
  -- and equal to `1` near `y`.
  have hex (y : M) := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := I) (n := ∞)
    ((trivializationAt F V y).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V y))
  choose ψ hψ hψ1 using hex
  refine BundleTest.eq_of_forall_tsupport_subset
    (U := fun y ↦ ⟨interior {x | ψ y x = 1}, isOpen_interior⟩)
    (top_le_iff.1 fun y _ ↦ Opens.mem_iSup.2 ⟨y, mem_interior_iff_mem_nhds.2 (hψ1 y)⟩)
    fun y τ hτ ↦ ?_
  have hτ1 : ∀ x, τ x ≠ 0 → ψ y x = 1 := fun x hx ↦ interior_subset (hτ (subset_closure hx))
  rw [← sum_precompCLM_cutoffDualFrame_toSpanSingletonSection (hψ y) τ hτ1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- Each term is the contraction of `S` with a dual frame section, evaluated at a test.
  have hj := DFunLike.congr_fun (h _ ((trivializationAt F V y).contMDiff_cutoffDualFrame (hψ y)
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j))))
    (BundleTest.precompCLM (contMDiff_toSpanSingletonSection
      ((trivializationAt F V y).cutoffFrameSection (ψ y) (hψ y) (Module.finBasis ℝ F j))) τ)
  rwa [mapCLM_apply, mapCLM_apply] at hj

end TauCeti.BundleDistribution

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]

/-- **A functional on the tests of `V` is determined by its contractions** with the smooth sections
of `V`: if `S (φ s) = T (φ s)` for all smooth sections `s` of `V` and all compactly supported smooth
functions `φ`, then `S = T`. -/
theorem eq_of_forall_smulSectionCLM_eq {S T : BundleTest I F V →L_c[ℝ] U}
    (h : ∀ s : Cₛ^∞⟮I; F, V⟯, ∀ φ : BundleTest I ℝ (Trivial M ℝ),
      S (smulSectionCLM s φ) = T (smulSectionCLM s φ)) :
    S = T := by
  -- The sets where the cutoffs of the frame cutoffs are `1` cover `M`.
  refine eq_of_forall_tsupport_subset
    (U := fun d : FrameCutoff I F V ↦ ⟨interior {x | d.cutoff x = 1}, isOpen_interior⟩)
    (top_le_iff.1 fun y _ ↦ Opens.mem_iSup.2 (FrameCutoff.exists_mem_interior F V y))
    fun d τ hτ ↦ ?_
  -- The cut-off dual frame `εⁱ` is a smooth bundle map from `V` to the trivial line bundle.
  have hε (i : Fin (Module.finrank ℝ F)) : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : TotalSpace F V ↦
        (⟨p.proj, (d.dualFrame i p.proj).toLinearMap p.snd⟩ : TotalSpace ℝ (Trivial M ℝ))) :=
    ((d.contMDiff_dualFrame i).comp (Bundle.contMDiff_proj _)).clm_bundle_apply contMDiff_id
  -- Where the cutoff is `1`, the test `τ` is `∑ᵢ εⁱ(τ) eᵢ` for the cut-off frame `eᵢ`.
  have hτ1 : ∀ x, τ x ≠ 0 → d.cutoff x = 1 := fun x hx ↦ interior_subset (hτ (subset_closure hx))
  have hsum : τ = ∑ i, smulSectionCLM (d.frame i)
      (mapCLM (fun x ↦ (d.dualFrame i x).toLinearMap) (hε i) τ) := by
    refine BundleTest.ext fun x ↦ ?_
    simp only [BundleTest.sum_apply, smulSectionCLM_apply, mapCLM_apply,
      ContinuousLinearMap.coe_coe, d.sum_dualFrame_smul_frame]
    by_cases hx : τ x = 0
    · rw [hx, smul_zero]
    · rw [hτ1 x hx, one_pow, one_smul]
  rw [hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h _ _

end TauCeti.BundleTest
