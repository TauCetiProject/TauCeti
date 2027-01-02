/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing smooth representatives of a distributional section

Let `W → M` be a smooth real vector bundle over a σ-compact manifold without boundary. A smooth
section `u` of `W` defines the distributional section `TauCeti.BundleDistribution.ofSection`,
`φ ↦ ∫ φ (u)`. A distributional section `T` of `W` is smooth near `x` when it agrees near `x` with
the distributional section of a smooth section `u`, that is, when `x` lies outside the support of
`T - ofSection u`. This file shows that `T` is the distributional section of one smooth section as
soon as it is smooth near every point
(`TauCeti.BundleDistribution.exists_eq_ofSection_iff_forall_exists_notMem_dsupport_sub`): the sum
`∑ᵢ ρᵢ uᵢ` of the local representatives, for a smooth partition of unity `ρ` subordinate to the open
sets on which they represent `T`, represents `T`. Real multiples preserve the points near which a
distributional section is smooth
(`TauCeti.BundleDistribution.exists_notMem_dsupport_smul_sub_ofSection`).

The model space of `M` is any finite-dimensional normed space, so this statement applies to the
distributional sections over a product manifold, in particular to Schwartz kernels.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §2.2 (localization of distributions) and §6.3 (distributions on manifolds).
-/

public section

noncomputable section

open Bundle Set Function
open scoped Manifold ContDiff CompactConvergenceCLM Topology

namespace TauCeti.BundleDistribution

open BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- Smooth local representatives with respect to a subordinate partition give a smooth
representative of the distributional section. -/
private theorem exists_ofSection_eq_of_isVanishingOn_partition {ι : Type*}
    (ρ : SmoothPartitionOfUnity ι I M univ) {U : ι → Set M} (hρ : ρ.IsSubordinate U)
    {T : BundleDistribution I M G W} (u : ι → Cₛ^∞⟮I; G, W⟯)
    (hu : ∀ i, IsVanishingOn ⇑(T - ofSection I G (u i)) (U i)) :
    ∃ w : Cₛ^∞⟮I; G, W⟯, T = ofSection I G w := by
  classical
  let v (i : ι) (x : M) : W x := ρ i x • u i x
  have hv (i : ι) : ContMDiff I (I.prod 𝓘(ℝ, G)) ∞ (fun x ↦ TotalSpace.mk' G x (v i x)) :=
    (ρ i).contMDiff.smul_section (u i).contMDiff
  have hloc : LocallyFinite (fun i ↦ {x | v i x ≠ 0}) :=
    ρ.locallyFinite.subset fun _ _ hx ↦ left_ne_zero_of_smul hx
  let w (x : M) : W x := ∑ᶠ i, v i x
  have hw : ContMDiff I (I.prod 𝓘(ℝ, G)) ∞ (fun x ↦ TotalSpace.mk' G x (w x)) :=
    ContMDiff.finsum_section_of_locallyFinite hloc hv
  refine ⟨⟨w, hw⟩, ContinuousLinearMap.ext fun φ ↦ ?_⟩
  -- Only the parts that meet the test's compact support occur in its evaluation.
  let F := (ρ.locallyFinite.finite_nonempty_inter_compact φ.isCompact_tsupport).toFinset
  have hF {x : M} (hx : x ∈ closure {y | φ y ≠ 0}) {i : ι} (hi : ρ i x ≠ 0) : i ∈ F := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨x, hi, hx⟩
  have hsum : φ = ∑ i ∈ F, smulLeftCLM (ρ i) φ :=
    (sum_smulLeftCLM_eq_self F fun x hx ↦ by
      rw [← finsum_eq_sum_of_support_subset _ (fun _ hi ↦ hF hx hi),
        ρ.sum_eq_one (mem_univ x)]).symm
  have hpair (i : ι) : T (smulLeftCLM (ρ i) φ) =
      integralDensity (fun x ↦ φ x (v i x)) := by
    have hvan := isVanishingOn_iff.1 (hu i) (smulLeftCLM (ρ i) φ)
      ((tsupport_smulLeftCLM_subset (ρ i) φ).trans (inter_subset_left.trans (hρ i)))
    rw [_root_.sub_apply, sub_eq_zero] at hvan
    rw [hvan, ofSection_apply ((u i).contMDiff.continuous.locallyIntegrableSection I)]
    congr 1
    funext x
    simp only [smulLeftCLM_apply, map_smul, v, _root_.smul_apply]
  calc
    T φ = ∑ i ∈ F, T (smulLeftCLM (ρ i) φ) := (congrArg T hsum).trans (map_sum T _ _)
    _ = ∑ i ∈ F, integralDensity (fun x ↦ φ x (v i x)) :=
      Finset.sum_congr rfl fun i _ ↦ hpair i
    _ = ofSection I G w φ := by
      rw [ofSection_apply (hw.continuous.locallyIntegrableSection I),
        ← integralDensity_sum (fun i x ↦ φ x (v i x)) F
          (fun i _ ↦ ((hv i).continuous.locallyIntegrableSection I).integrableDensity φ)]
      congr 1
      funext x
      rw [Finset.sum_apply]
      by_cases hx : x ∈ closure {y | φ y ≠ 0}
      · have hread : w x = ∑ i ∈ F, v i x :=
          finsum_eq_sum_of_support_subset _ fun _ hi ↦ hF hx (left_ne_zero_of_smul hi)
        rw [hread, map_sum]
      · simp [Bundle.apply_eq_zero_of_notMem_closure hx]

/-- **Gluing smooth representatives.** A distributional section `T` is the distributional section of
a smooth section exactly when, near every point `x`, it agrees with the distributional section of
some smooth section `u`: `T - ofSection u` vanishes near `x`. -/
theorem exists_eq_ofSection_iff_forall_exists_notMem_dsupport_sub
    {T : BundleDistribution I M G W} :
    (∃ u : Cₛ^∞⟮I; G, W⟯, T = ofSection I G u) ↔
      ∀ x, ∃ u : Cₛ^∞⟮I; G, W⟯, x ∉ dsupport ⇑(T - ofSection I G u) := by
  refine ⟨fun ⟨u, hu⟩ x ↦ ⟨u, by simp [hu]⟩, fun h ↦ ?_⟩
  choose u hzero using h
  choose U hU hxU hvan using fun x ↦ notMem_dsupport_iff.1 (hzero x)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU
    fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩
  exact exists_ofSection_eq_of_isVanishingOn_partition ρ hρ u hvan

/-- Real multiples preserve smoothness near a point: if `T` agrees near `x` with the distributional
section of a smooth section, then so does `a T`. -/
theorem exists_notMem_dsupport_smul_sub_ofSection (a : ℝ) {T : BundleDistribution I M G W} {x : M}
    (hT : ∃ u : Cₛ^∞⟮I; G, W⟯, x ∉ dsupport ⇑(T - ofSection I G u)) :
    ∃ u : Cₛ^∞⟮I; G, W⟯, x ∉ dsupport ⇑(a • T - ofSection I G u) := by
  obtain ⟨u, hu⟩ := hT
  refine ⟨a • u, fun h ↦ hu (dsupport_smul_subset a _ ?_)⟩
  rwa [ContMDiffSection.coe_smul, ofSection_smul, ← smul_sub, FunLike.coe_smul] at h

end TauCeti.BundleDistribution
