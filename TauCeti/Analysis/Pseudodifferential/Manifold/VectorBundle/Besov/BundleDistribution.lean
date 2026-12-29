/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose.LocalRegularity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Besov
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Zygmund
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.BundleDistribution
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Besov and Schauder regularity of pseudodifferential operators on distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`. It acts on the distributional sections `u` of `E`
(`TauCeti.BundleDistribution`) through its density transpose
(`ContinuousLinearMap.extendBundleDistributionCLM`), extending its action on smooth sections. This
file proves that this action loses `m` orders of local Besov regularity, and no more when `P` is
elliptic, for every real `s` and `1 ≤ p, q ≤ ∞`; for `p = q = ∞` these are the Hölder–Zygmund
spaces `𝒞^s = B^s_{∞,∞}`, and for positive non-integer `s = k + α` the Hölder spaces `C^{k,α}`.

* `IsLocallyMemBesovAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM` (in the namespace
  `TauCeti.BundleTest`): if `u` is `B^s_{p,q}` near `x`, then `P u` is `B^{s - m}_{p,q}` near `x`;
  similarly for the little Besov spaces `b^s_{p,∞}` and, for integer orders, for the local Hölder
  spaces `C^{k,α}` (`IsLocallyCkHolderAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM`).
* `TauCeti.IsSectionClassicalElliptic.isLocallyMemBesovAt_of_extendBundleDistributionCLM`
  (**local Besov elliptic regularity**): if `P` is elliptic and `P u` is `B^{s - m}_{p,q}` near
  `x`, then `u` is `B^s_{p,q}` near `x`; similarly for the little Besov spaces `b^s_{p,∞}`
  (`TauCeti.IsSectionClassicalElliptic.isLocallyMemLittleBesovAt_of_extendBundleDistributionCLM`).
* `TauCeti.IsSectionClassicalElliptic.isLocallyCkHolderAt_of_extendBundleDistributionCLM` (the
  **local Schauder theorem**): if `P` is elliptic of integer order `m = j - k` and `P u` is
  `C^{k,α}` near `x`, `0 < α < 1`, then `u` is `C^{j,α}` near `x`.
* On a compact manifold, the global forms for the Besov spaces of square chart partitions
  (`MemBesov.extendBundleDistributionCLM_sectionPseudodifferentialCLM` and
  `memBesov_extendBundleDistributionCLM_iff`, in the namespace `TauCeti.SquareChartPartition`), for
  their little Besov spaces (`memLittleBesov_extendBundleDistributionCLM_iff`) and for the Hölder
  spaces `C^{k,α}(E)` of finite bundle atlases
  (`TauCeti.FiniteBundleAtlas.MemHolderSection`). The operator `P` maps the distributional section
  of every `C^{j,α}` section of `E`, not only of the smooth ones, to the distributional section of a
  `C^{k,α'}` section of `F` whenever `k + α' + m ≤ j + α`
  (`MemHolderSection.exists_memHolderSection_ofSection_eq_extendBundleDistributionCLM`, in the
  namespace `TauCeti.FiniteBundleAtlas`). If `P` is elliptic, `P u` is the distributional
  section of a `C^{k,α'}` section of `F` and `j + α ≤ k + α' + m`, then `u` is the distributional
  section of a `C^{j,α}` section of `E`
  (`exists_memHolderSection_ofSection_eq_of_extendBundleDistributionCLM_eq`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`).
* On a compact manifold, the action of `P` as a **bounded operator** from the Besov space
  `B^s_{p,q}` of a square chart partition `A` of the dual-density bundle of `E` to the Besov space
  `B^{s - m}_{p,q}` of one `B` of `F`
  (`TauCeti.SquareChartPartition.besovSectionPseudodifferentialCLM`), for every real `s` and `m`;
  for `p = q = ∞` this is the bounded operator `𝒞^s → 𝒞^{s - m}` between the Hölder–Zygmund spaces
  of distributional sections. It restricts to the little Besov spaces `b^s_{p,∞} → b^{s - m}_{p,∞}`
  (`TauCeti.SquareChartPartition.littleBesovSectionPseudodifferentialCLM`).
* The **elliptic estimate** on these spaces: if `P` is elliptic and `r ≤ s`, then
  `‖u‖_{B^s_{p,q}} ≤ C (‖P u‖_{B^{s - m}_{p,q}} + ‖u‖_{B^r_{p,q}})` for every distributional
  section `u` of `E` in `B^s_{p,q}`
  (`exists_norm_le_mul_norm_besovSectionPseudodifferentialCLM_add`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`).

## The argument

These statements are known for the transpose `T ↦ T ∘ P`
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) acting on functionals on the bundle tests of
`F`: `TauCeti.BundleTest.IsLocallyMemBesovAt.sectionPseudodifferentialDualCLM` and
`TauCeti.IsSectionClassicalElliptic.isLocallyMemBesovAt_of_sectionPseudodifferentialDualCLM`. Every
invariant notion of local regularity of `P u`, among them being `B^s_{p,q}` near a point, is the
same notion for the transpose by a classical pseudodifferential operator `Q : Γ(F) → Γ(E)` of order
`m`, elliptic when `P` is, of a functional with the regularity of `u`
(`TauCeti.BundleTest.exists_isLocallyAt_extendBundleDistributionCLM_iff`). Little Besov elliptic
regularity follows from the mapping theorem and a parametrix `Q`, as `u = Q (P u) - (Q ∘ P - 1) u`
and `Q ∘ P - 1` maps distributional sections to smooth sections. The Hölder statements
follow from the identification of `C^{k,α}` with `B^{k+α}_{∞,∞}`, locally
(`TauCeti.BundleTest.isLocallyCkHolderAt_iff_isLocallyMemBesovAt`) and for sections of a compact
manifold
(`TauCeti.FiniteBundleAtlas.exists_memHolderSection_ofSection_eq_iff_forall_isLocallyMemBesovAt`).
The global Besov spaces are local Besov regularity at every point
(`TauCeti.SquareChartPartition.memBesov_iff_forall_isLocallyMemBesovAt`).

The bounded operator comes from the closed graph theorem: the image of `u`, tested on a
dual-density test `Φ` of `F`, is `u` tested on `Pᵗ Φ`, which depends continuously on `u`. For the
elliptic estimate, take a parametrix `Q` of order `-m` with `R = Q ∘ P - 1` of order `-N`,
`N ≥ s - r`. Then `u = Q (P u) - R u` on distributional sections, and `Q` and `R` are bounded
`B^{s - m}_{p,q} → B^s_{p,q}` and `B^r_{p,q} → B^s_{p,q}`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (3.32)–(3.34)
  (the Zygmund spaces, their Hölder identification and the mapping theorem).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold ENNReal NNReal CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

namespace BundleTest

variable {s : ℝ}

/-- **Pseudodifferential operators lose their order on the Besov scale of distributional
sections.** If a distributional section `u` of `E` is `B^s_{p,q}` near `x`, then its image `P u`
under a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `B^{s - m}_{p,q}`
near `x`, for all `1 ≤ p, q ≤ ∞`. For `p = q = ∞` this is the order shift `𝒞^s → 𝒞^{s - m}` on the
local Hölder–Zygmund spaces. -/
theorem IsLocallyMemBesovAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemBesovAt φ s p q u x) :
    IsLocallyMemBesovAt φ (s - m) p q
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x :=
  isLocallyMemBesovAt_def.2 <| (isLocallyMemBesovAt_def.1 h
    ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP
    (Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt φ p q s)
    (Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt φ p q (s - m))
    fun _ hQ _ hT ↦ isLocallyMemBesovAt_def.1 <|
      (isLocallyMemBesovAt_def.2 hT).sectionPseudodifferentialDualCLM hQ

omit [Fact (1 ≤ q)] in
/-- **Pseudodifferential operators lose their order on the little Besov scale of distributional
sections.** If a distributional section `u` of `E` is `b^s_{p,∞}` near `x`, then its image `P u`
under a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `b^{s - m}_{p,∞}`
near `x`, for all `1 ≤ p ≤ ∞`. For `p = ∞` this is the order shift `c^s → c^{s - m}` on the local
little Hölder–Zygmund spaces. -/
theorem IsLocallyMemLittleBesovAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemLittleBesovAt φ s p u x) :
    IsLocallyMemLittleBesovAt φ (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x :=
  isLocallyMemLittleBesovAt_def.2 <| (isLocallyMemLittleBesovAt_def.1 h
    ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP
    (Distribution.isInvariantLocalRegularity_isLocallyMemLittleBesovAt φ p s)
    (Distribution.isInvariantLocalRegularity_isLocallyMemLittleBesovAt φ p (s - m))
    fun _ hQ _ hT ↦ isLocallyMemLittleBesovAt_def.1 <|
      (isLocallyMemLittleBesovAt_def.2 hT).sectionPseudodifferentialDualCLM hQ

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- **Pseudodifferential operators lose their order on the Hölder scale of distributional
sections.** Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of integer order
`m = j - k` and `0 < α < 1`. If a distributional section `u` of `E` is `C^{j,α}` near `x`, then
`P u` is `C^{k,α}` near `x`. -/
theorem IsLocallyCkHolderAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {k j : ℕ} (hkj : (k : ℝ) + m = j)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyCkHolderAt j α u x) :
    IsLocallyCkHolderAt k α ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)
      x := by
  let φ : ContDiffBump (0 : CoordinateSpace n) := default
  rw [isLocallyCkHolderAt_iff_isLocallyMemBesovAt φ hα0 hα1] at h ⊢
  simpa [show (j + α : ℝ) - m = k + α by linarith] using
    h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hP

end BundleTest

namespace IsSectionClassicalElliptic

open BundleTest

variable {s : ℝ}

/-- **Local Besov elliptic regularity of distributional sections.** On a σ-compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m`. If the image `P u` of a distributional section `u` of `E` is `B^{s - m}_{p,q}` near a
point `x`, then `u` is `B^s_{p,q}` near `x`, for every real `s` and `1 ≤ p, q ≤ ∞`. For
`p = q = ∞` this is elliptic regularity on the local Hölder–Zygmund spaces. -/
theorem isLocallyMemBesovAt_of_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemBesovAt φ (s - m) p q
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x) :
    IsLocallyMemBesovAt φ s p q u x :=
  isLocallyMemBesovAt_def.2 <| hPe.isLocallyAt_of_extendBundleDistributionCLM hP
    (Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt φ p q s)
    (Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt φ p q (s - m))
    (fun _ hQ hQe _ hT ↦ isLocallyMemBesovAt_def.1 <|
      hQe.isLocallyMemBesovAt_of_sectionPseudodifferentialDualCLM hQ
        (isLocallyMemBesovAt_def.2 hT))
    (isLocallyMemBesovAt_def.1 h)

/-- **Elliptic operators lose exactly their order on the Besov scale of distributional
sections.** On a σ-compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`. A distributional section `u` of `E` is
`B^s_{p,q}` near `x` exactly when `P u` is `B^{s - m}_{p,q}` near `x`. -/
theorem isLocallyMemBesovAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M} :
    IsLocallyMemBesovAt φ (s - m) p q
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
      IsLocallyMemBesovAt φ s p q u x :=
  ⟨hPe.isLocallyMemBesovAt_of_extendBundleDistributionCLM hP,
    fun h ↦ h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hP⟩

omit [Fact (1 ≤ q)] in
/-- **Local little Besov elliptic regularity of distributional sections.** On a σ-compact manifold
of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m`. If the image `P u` of a distributional section `u` of `E` is `b^{s - m}_{p,∞}` near a
point `x`, then `u` is `b^s_{p,∞}` near `x`, for every real `s` and `1 ≤ p ≤ ∞`. For `p = ∞` this is
elliptic regularity on the local little Hölder–Zygmund spaces. -/
theorem isLocallyMemLittleBesovAt_of_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemLittleBesovAt φ (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x) :
    IsLocallyMemLittleBesovAt φ s p u x := by
  obtain ⟨Q, hQ, -, hRs⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hRs
  -- `u = Q (P u) - (Q ∘ P - 1) u`, where the second term is smooth.
  rw [← sub_sub_cancel ((sectionPseudodifferentialCLM Q hQ).extendBundleDistributionCLM
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)) u,
    extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp_sub hP hQ hR u]
  refine .sub ?_ (isLocallyMemLittleBesovAt_of_notMem_singularSupport ?_)
  · simpa using h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hQ
  · rw [singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_empty hR hRs u]
    exact Set.notMem_empty x

omit [Fact (1 ≤ q)] in
/-- **Elliptic operators lose exactly their order on the little Besov scale of distributional
sections.** On a σ-compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`. A distributional section `u` of `E` is
`b^s_{p,∞}` near `x` exactly when `P u` is `b^{s - m}_{p,∞}` near `x`. -/
theorem isLocallyMemLittleBesovAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M} :
    IsLocallyMemLittleBesovAt φ (s - m) p
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
      IsLocallyMemLittleBesovAt φ s p u x :=
  ⟨hPe.isLocallyMemLittleBesovAt_of_extendBundleDistributionCLM hP,
    fun h ↦ h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hP⟩

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- **The local Schauder theorem for distributional sections.** On a σ-compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of integer
order `m = j - k`, properly supported like every operator of this class. For `0 < α < 1`, if the
image `P u` of a distributional section `u` of `E` is `C^{k,α}` near `x`, then `u` is `C^{j,α}`
near `x`. -/
theorem isLocallyCkHolderAt_of_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {k j : ℕ} (hkj : (k : ℝ) + m = j) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyCkHolderAt k α ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)
      x) :
    IsLocallyCkHolderAt j α u x := by
  let φ : ContDiffBump (0 : CoordinateSpace n) := default
  rw [isLocallyCkHolderAt_iff_isLocallyMemBesovAt φ hα0 hα1] at h ⊢
  refine hPe.isLocallyMemBesovAt_of_extendBundleDistributionCLM hP ?_
  rwa [show (j + α : ℝ) - m = k + α by linarith]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- **Elliptic operators lose exactly their order on the Hölder scale of distributional
sections.** On a σ-compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of integer order `m = j - k` and `0 < α < 1`. A
distributional section `u` of `E` is `C^{j,α}` near `x` exactly when `P u` is `C^{k,α}` near
`x`. -/
theorem isLocallyCkHolderAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {k j : ℕ} (hkj : (k : ℝ) + m = j) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M} :
    IsLocallyCkHolderAt k α ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u)
        x ↔
      IsLocallyCkHolderAt j α u x :=
  ⟨hPe.isLocallyCkHolderAt_of_extendBundleDistributionCLM hP hkj hα0 hα1,
    fun h ↦ h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hP hkj hα0 hα1⟩

end IsSectionClassicalElliptic

/-! ### Compact manifolds -/

namespace SquareChartPartition

open BundleTest

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s : ℝ}

variable {A} in
/-- **Besov mapping of pseudodifferential operators on distributional sections.** Let `A` and `B`
be square chart partitions of the dual-density bundles of `E` and `F`, which exist on every compact
manifold. If a distributional section `u` of `E` is `B^s_{p,q}` with respect to `A`, then its image
`P u` under a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is
`B^{s - m}_{p,q}` with respect to `B`, for all `1 ≤ p, q ≤ ∞`. For `p = q = ∞` this is the order
shift `𝒞^s → 𝒞^{s - m}` on the Hölder–Zygmund spaces of distributional sections. -/
theorem MemBesov.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (hu : A.MemBesov φ s p q u) :
    B.MemBesov φ (s - m) p q ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) :=
  (B.memBesov_iff_forall_isLocallyMemBesovAt φ).2 fun x ↦
    ((A.memBesov_iff_forall_isLocallyMemBesovAt φ).1 hu
      x).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP

/-- **Besov elliptic regularity of distributional sections.** Let `A` and `B` be square chart
partitions of the dual-density bundles of `E` and `F`, and let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`. The image `P u` of a distributional section `u`
of `E` is `B^{s - m}_{p,q}` with respect to `B` exactly when `u` is `B^s_{p,q}` with respect to
`A`, for every real `s` and `1 ≤ p, q ≤ ∞`. -/
theorem memBesov_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} :
    B.MemBesov φ (s - m) p q ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ↔
      A.MemBesov φ s p q u := by
  rw [B.memBesov_iff_forall_isLocallyMemBesovAt φ, A.memBesov_iff_forall_isLocallyMemBesovAt φ]
  exact forall_congr' fun _ ↦ hPe.isLocallyMemBesovAt_extendBundleDistributionCLM_iff hP

omit [Fact (1 ≤ q)] in
variable {A} in
/-- **Little Besov mapping of pseudodifferential operators on distributional sections.** Let `A`
and `B` be square chart partitions of the dual-density bundles of `E` and `F`. If a distributional
section `u` of `E` is `b^s_{p,∞}` with respect to `A`, then its image `P u` under a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `b^{s - m}_{p,∞}` with respect to
`B`, for all `1 ≤ p ≤ ∞`. For `p = ∞` this is the order shift `c^s → c^{s - m}` on the little
Hölder–Zygmund spaces of distributional sections. -/
theorem MemLittleBesov.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (hu : A.MemLittleBesov φ s p u) :
    B.MemLittleBesov φ (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) :=
  (B.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt φ).2 fun x ↦
    ((A.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt φ).1 hu
      x).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP

omit [Fact (1 ≤ q)] in
/-- **Little Besov elliptic regularity of distributional sections.** Let `A` and `B` be square chart
partitions of the dual-density bundles of `E` and `F`, and let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`. The image `P u` of a distributional section `u`
of `E` is `b^{s - m}_{p,∞}` with respect to `B` exactly when `u` is `b^s_{p,∞}` with respect to
`A`, for every real `s` and `1 ≤ p ≤ ∞`. -/
theorem memLittleBesov_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} :
    B.MemLittleBesov φ (s - m) p
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ↔
      A.MemLittleBesov φ s p u := by
  rw [B.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt φ,
    A.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt φ]
  exact forall_congr' fun _ ↦ hPe.isLocallyMemLittleBesovAt_extendBundleDistributionCLM_iff hP

/-- The image under `P` of an element of the Besov space `B^s_{p,q}` of `A`, as an element of the
Besov space `B^{s - m}_{p,q}` of `B`, as a linear map. -/
private def besovSectionPseudodifferentialLinearMap (φ : ContDiffBump (0 : CoordinateSpace n))
    (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    A.besovSpace φ s p q →ₗ[ℝ] B.besovSpace φ (s - m) p q :=
  (B.besovSpaceEquiv φ (s - m) p q).symm.toLinearMap ∘ₗ LinearMap.codRestrict _
    ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ∘ₗ
      A.besovToDistribution φ s p q) fun u ↦ (B.mem_memBesovSubmodule φ (s - m) p q).2
    ((A.memBesov_besovToDistribution φ u).extendBundleDistributionCLM_sectionPseudodifferentialCLM
      B hP)

private theorem besovToDistribution_besovSectionPseudodifferentialLinearMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (u : A.besovSpace φ s p q) :
    B.besovToDistribution φ (s - m) p q
        (besovSectionPseudodifferentialLinearMap A B φ s p q hP u) =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (A.besovToDistribution φ s p q u) := by
  simp [besovSectionPseudodifferentialLinearMap]

/-- **Pseudodifferential operators between Besov spaces of distributional sections.** For square
chart partitions `A` and `B` of the dual-density bundles of `E` and `F` and a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, the action of `P` on distributional
sections is a bounded operator from the Besov space `B^s_{p,q}` of `A` to the Besov space
`B^{s - m}_{p,q}` of `B`, for every real `s` and `1 ≤ p, q ≤ ∞`
(`TauCeti.SquareChartPartition.besovToDistribution_besovSectionPseudodifferentialCLM`). For
`p = q = ∞` this is the bounded operator `𝒞^s → 𝒞^{s - m}` between the Hölder–Zygmund spaces of
distributional sections. -/
def besovSectionPseudodifferentialCLM (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    A.besovSpace φ s p q →L[ℝ] B.besovSpace φ (s - m) p q :=
  -- The image of `u`, tested on a dual-density test `Φ`, is `u` tested on `Pᵗ Φ`, so it depends
  -- continuously on `u`; hence the graph is closed.
  ⟨besovSectionPseudodifferentialLinearMap A B φ s p q hP,
    (besovSectionPseudodifferentialLinearMap A B φ s p q hP).continuous_of_injective_comp_eq
      (continuous_pi fun Φ ↦ A.continuous_besovToDistribution_apply φ s p q
        ((sectionPseudodifferentialCLM P hP).densityTranspose Φ))
      (continuous_pi (B.continuous_besovToDistribution_apply φ (s - m) p q))
      (DFunLike.coe_injective.comp (B.besovToDistribution_injective φ)) fun u ↦ by
        ext Φ
        simp [besovToDistribution_besovSectionPseudodifferentialLinearMap]⟩

/-- The element of `B^{s - m}_{p,q}` of `B` obtained from `u` represents the image under `P` of the
distributional section represented by `u`. -/
@[simp]
theorem besovToDistribution_besovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (u : A.besovSpace φ s p q) :
    B.besovToDistribution φ (s - m) p q (A.besovSectionPseudodifferentialCLM B φ s p q hP u) =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (A.besovToDistribution φ s p q u) :=
  besovToDistribution_besovSectionPseudodifferentialLinearMap A B hP u

/-- The bounded operator sends the element of the Besov space of `A` representing `u` to the
element of the Besov space of `B` representing `P u`. -/
@[simp]
theorem besovSectionPseudodifferentialCLM_ofMemBesov
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (hu : A.MemBesov φ s p q u) :
    A.besovSectionPseudodifferentialCLM B φ s p q hP (A.ofMemBesov φ hu) =
      B.ofMemBesov φ (hu.extendBundleDistributionCLM_sectionPseudodifferentialCLM B hP) :=
  B.besovToDistribution_injective φ (by simp)

/-- **Pseudodifferential operators between little Besov spaces of distributional sections.** For
square chart partitions `A` and `B` of the dual-density bundles of `E` and `F` and a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, the bounded operator
`B^s_{p,∞}(A) → B^{s - m}_{p,∞}(B)`
(`TauCeti.SquareChartPartition.besovSectionPseudodifferentialCLM`) maps the little Besov space
`b^s_{p,∞}` of `A` into the little Besov space `b^{s - m}_{p,∞}` of `B`, for every real `s` and
`1 ≤ p ≤ ∞`; this is its restriction. For `p = ∞` it is the bounded operator `c^s → c^{s - m}`
between the little Hölder–Zygmund spaces of distributional sections. -/
def littleBesovSectionPseudodifferentialCLM (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    A.littleBesovSpace φ s p →L[ℝ] B.littleBesovSpace φ (s - m) p :=
  ((A.besovSectionPseudodifferentialCLM B φ s p ∞ hP).comp
      (A.littleBesovSpace φ s p).subtypeL).codRestrict _ fun u ↦
    (B.mem_littleBesovSpace_iff_memLittleBesov φ).2 <| by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        besovToDistribution_besovSectionPseudodifferentialCLM]
      exact ((A.mem_littleBesovSpace_iff_memLittleBesov φ).1
        u.property).extendBundleDistributionCLM_sectionPseudodifferentialCLM B hP

omit [Fact (1 ≤ q)] in
/-- On the little Besov space, the bounded operator of `P` is that on the Besov space
`B^s_{p,∞}`. -/
@[simp]
theorem coe_littleBesovSectionPseudodifferentialCLM_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (u : A.littleBesovSpace φ s p) :
    (A.littleBesovSectionPseudodifferentialCLM B φ s p hP u : B.besovSpace φ (s - m) p ∞) =
      A.besovSectionPseudodifferentialCLM B φ s p ∞ hP u :=
  (rfl)

omit [Fact (1 ≤ q)] in
/-- The bounded operator sends the element of the little Besov space of `A` representing `u` to
the element of the little Besov space of `B` representing `P u`. -/
@[simp]
theorem littleBesovSectionPseudodifferentialCLM_ofMemLittleBesov
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (hu : A.MemLittleBesov φ s p u) :
    A.littleBesovSectionPseudodifferentialCLM B φ s p hP (A.ofMemLittleBesov φ hu) =
      B.ofMemLittleBesov φ (hu.extendBundleDistributionCLM_sectionPseudodifferentialCLM B hP) :=
  Subtype.ext <| by
    rw [coe_littleBesovSectionPseudodifferentialCLM_apply, coe_ofMemLittleBesov,
      coe_ofMemLittleBesov, besovSectionPseudodifferentialCLM_ofMemBesov]

end SquareChartPartition

namespace IsSectionClassicalElliptic

open BundleTest

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s : ℝ}

/-- **The elliptic estimate on the Besov spaces of distributional sections.** Let `A` and `B` be
square chart partitions of the dual-density bundles of `E` and `F`, and let `P : Γ(E) → Γ(F)` be
an elliptic classical pseudodifferential operator of order `m`. For `r ≤ s` there is a constant
`C` such that every distributional section `u` of `E` in the Besov space `B^s_{p,q}` of `A`
satisfies

`‖u‖_{B^s_{p,q}} ≤ C (‖P u‖_{B^{s - m}_{p,q}} + ‖u‖_{B^r_{p,q}})`,

for all `1 ≤ p, q ≤ ∞`. For `p = q = ∞` this is the global Schauder estimate for distributional
sections in the Hölder–Zygmund norms. -/
theorem exists_norm_le_mul_norm_besovSectionPseudodifferentialCLM_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {r : ℝ} (hrs : r ≤ s) :
    ∃ C, ∀ u : A.besovSpace φ s p q,
      ‖u‖ ≤ C * (‖A.besovSectionPseudodifferentialCLM B φ s p q hP u‖ +
        ‖A.besovInclusion φ p hrs le_rfl u‖) := by
  -- A parametrix `Q` of order `-m`, with `R = Q ∘ P - 1` of order `-N`, `N ≥ s - r`.
  obtain ⟨Q, hQ, hQP⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hR := (hQP ⌈s - r⌉₊).2
  have hs : s ≤ s - m - -m := by linarith
  have hs' : s ≤ r - -(⌈s - r⌉₊ : ℝ) := by linarith [Nat.le_ceil (s - r)]
  set LQ := A.besovInclusion φ p hs le_rfl ∘L B.besovSectionPseudodifferentialCLM A φ (s - m) p q hQ
  set LR := A.besovInclusion φ p hs' le_rfl ∘L A.besovSectionPseudodifferentialCLM A φ r p q hR
  -- `u = Q (P u) - R u`, read in the Besov spaces.
  have hu (u : A.besovSpace φ s p q) : u = LQ (A.besovSectionPseudodifferentialCLM B φ s p q hP u) -
      LR (A.besovInclusion φ p hrs le_rfl u) := by
    refine A.besovToDistribution_injective φ ?_
    simp only [LQ, LR, ContinuousLinearMap.comp_apply, map_sub,
      SquareChartPartition.besovToDistribution_besovInclusion,
      SquareChartPartition.besovToDistribution_besovSectionPseudodifferentialCLM]
    rw [extendBundleDistributionCLM_sectionPseudodifferentialCLM_sub
        (comp_mem_sectionClassicalPseudodifferentialOperators hQ hP)
        id_mem_sectionClassicalPseudodifferentialOperators hR,
      extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp hQ hP,
      sectionPseudodifferentialCLM_id, ContinuousLinearMap.extendBundleDistributionCLM_id]
    simp
  refine ⟨max ‖LQ‖ ‖LR‖, fun u ↦ ?_⟩
  calc ‖u‖ = ‖LQ (A.besovSectionPseudodifferentialCLM B φ s p q hP u) -
        LR (A.besovInclusion φ p hrs le_rfl u)‖ := congrArg norm (hu u)
    _ ≤ ‖LQ‖ * ‖A.besovSectionPseudodifferentialCLM B φ s p q hP u‖ +
        ‖LR‖ * ‖A.besovInclusion φ p hrs le_rfl u‖ :=
      (norm_sub_le _ _).trans (add_le_add (LQ.le_opNorm _) (LR.le_opNorm _))
    _ ≤ max ‖LQ‖ ‖LR‖ * (‖A.besovSectionPseudodifferentialCLM B φ s p q hP u‖ +
        ‖A.besovInclusion φ p hrs le_rfl u‖) := by
      rw [mul_add]
      gcongr
      exacts [le_max_left _ _, le_max_right _ _]

end IsSectionClassicalElliptic

/-! ### Hölder sections -/

open BundleTest

variable {A : FiniteBundleAtlas (CoordinateSpace n) M V E}
  (A' : FiniteBundleAtlas (CoordinateSpace n) M W F) {k j : ℕ} {α : ℝ≥0}

namespace FiniteBundleAtlas

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- **Pseudodifferential operators on Hölder sections.** Let `A` and `A'` be finite bundle atlases
of `E` and `F`, so that `M` is compact, and let `P : Γ(E) → Γ(F)` be a classical pseudodifferential
operator of order `m`. For exponents `0 < α, α' < 1` and natural numbers `j`, `k` with
`k + α' + m ≤ j + α`, the image under `P` of the distributional section of a `C^{j,α}` section `w`
of `E` is the distributional section of a `C^{k,α'}` section of `F`. Here `w` need not be smooth,
and `C^{j,α}` regularity is read in the charts of `A`. -/
theorem MemHolderSection.exists_memHolderSection_ofSection_eq_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {α' : ℝ≥0}
    (hm : (k : ℝ) + α' + m ≤ j + α) (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1)
    {w : ∀ x, E x} (hw : A.MemHolderSection j α w) :
    ∃ w' : ∀ x, F x, A'.MemHolderSection k α' w' ∧
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W w' =
        (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
          (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V w) := by
  let φ : ContDiffBump (0 : CoordinateSpace n) := default
  refine (exists_memHolderSection_ofSection_eq_iff_forall_isLocallyMemBesovAt A' φ hα0' hα1').2
    fun x ↦ ?_
  -- `P` loses `m` orders of local Hölder–Zygmund regularity, and `k + α' ≤ j + α - m`.
  exact (((exists_memHolderSection_ofSection_eq_iff_forall_isLocallyMemBesovAt A φ hα0 hα1).1
    ⟨w, hw, rfl⟩ x).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP).mono
      (by linarith) le_rfl

end FiniteBundleAtlas

namespace IsSectionClassicalElliptic

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- **The Schauder theorem for distributional sections on compact manifolds.** Let `A` and `A'` be
finite bundle atlases of `E` and `F`, so that `M` is compact, and let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m`. For exponents `0 < α, α' < 1` and
natural numbers `j`, `k` with `j + α ≤ k + α' + m`, if the image `P u` of a distributional section
`u` of `E` is the distributional section of a `C^{k,α'}` section `f` of `F`, then `u` is the
distributional section of a `C^{j,α}` section of `E`. For an operator of integer order `m = j - k`
one can take `α' = α`. -/
theorem exists_memHolderSection_ofSection_eq_of_extendBundleDistributionCLM_eq
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    {A' : FiniteBundleAtlas (CoordinateSpace n) M W F}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {α' : ℝ≥0} (hm : (j : ℝ) + α ≤ k + α' + m) (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α')
    (hα1' : α' < 1) {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {f : ∀ x, F x}
    (hf : A'.MemHolderSection k α' f)
    (hPu : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W f) :
    ∃ w : ∀ x, E x, A.MemHolderSection j α w ∧
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V w = u := by
  let φ : ContDiffBump (0 : CoordinateSpace n) := default
  refine (FiniteBundleAtlas.exists_memHolderSection_ofSection_eq_iff_forall_isLocallyMemBesovAt A
    φ hα0 hα1).2 fun x ↦ (hPe.isLocallyMemBesovAt_of_extendBundleDistributionCLM hP
      (s := k + α' + m) ?_).mono hm le_rfl
  rw [add_sub_cancel_right, hPu]
  exact (FiniteBundleAtlas.exists_memHolderSection_ofSection_eq_iff_forall_isLocallyMemBesovAt A'
    φ hα0' hα1').1 ⟨f, hf, rfl⟩ x

end IsSectionClassicalElliptic

end TauCeti
