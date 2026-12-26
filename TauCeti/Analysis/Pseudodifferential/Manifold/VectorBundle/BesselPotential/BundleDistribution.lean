/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Regularity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose.LocalRegularity
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Lp
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.Lp
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Pseudodifferential operators on the `H^{s,p}` scale of distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`. It acts on the distributional sections of `E`
(`TauCeti.BundleDistribution`) through its density transpose,
`T ↦ T ∘ Pᵗ` (`ContinuousLinearMap.extendBundleDistributionCLM`), extending its action on smooth
sections (`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection`).
This file proves that this action loses `m` orders of local `H^{s,p}` regularity, and no more when
`P` is elliptic, for every real `s` and `1 < p < ∞`:

* `IsLocallyMemSobolevAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM` (in the
  namespace `TauCeti.BundleTest`): if a distributional section `u` of `E` is `H^{s,p}` near `x`,
  then `P u` is `H^{s - m,p}` near `x`;
* `TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_of_extendBundleDistributionCLM`
  (**local elliptic regularity**): if `P` is elliptic and `P u` is `H^{s - m,p}` near `x`, then `u`
  is `H^{s,p}` near `x`;
* `TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_extendBundleDistributionCLM_iff`: the
  two together.

The corresponding statements for the transpose action `T ↦ T ∘ P` on functionals on the bundle
tests of `F` are `TauCeti.BundleTest.IsLocallyMemSobolevAt.sectionPseudodifferentialDualCLM` and
`TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_sectionPseudodifferentialDualCLM_iff`.
They transfer to the action on distributional sections because, for any invariant notion of local
regularity such as being `H^{s,p}` near a point, `P u` behaves like the transpose of a functional
with the regularity of `u` by a classical pseudodifferential operator `Q : Γ(F) → Γ(E)` of order
`m`, elliptic when `P` is (`TauCeti.BundleTest.exists_isLocallyAt_extendBundleDistributionCLM_iff`,
with `Q` a formal adjoint of `P`; packaged as
`TauCeti.BundleTest.IsLocallyAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM` and
`TauCeti.IsSectionClassicalElliptic.isLocallyAt_of_extendBundleDistributionCLM`). The Besov and
Hölder–Zygmund counterparts are in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution`.

## Compact manifolds

On a compact manifold, read the `H^{s,p}` distributional sections of `E` and `F` through square
chart partitions `A` and `B` of their dual-density bundles
(`TauCeti.SquareChartPartition.besselPotentialSpace`): being `H^{s,p}` with respect to a partition
is being `H^{s,p}` near every point. So the local statements give their global forms,
`MemBesselPotential.extendBundleDistributionCLM_sectionPseudodifferentialCLM` and
`memBesselPotential_extendBundleDistributionCLM_iff` (in the namespace
`TauCeti.SquareChartPartition`), and `P` is a bounded operator `H^{s,p}(A) → H^{s - m,p}(B)`
(`TauCeti.SquareChartPartition.besselPotentialSectionPseudodifferentialCLM`), by the closed graph
theorem. This is the action of `P` itself, where
`TauCeti.SquareChartPartition.besselPotentialSectionPseudodifferentialDualCLM` is that of its
transpose on functionals on the bundle tests of `F`.

If `P` is elliptic, this operator is **Fredholm** for every real `s`
(`TauCeti.IsSectionClassicalElliptic.isFredholm_besselPotentialSectionPseudodifferentialCLM`). A
parametrix `Q` of `P` acts on distributional sections, and `Q (P u) - u = (Q ∘ P - 1) u`
(`TauCeti.BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp_sub`), where
`Q ∘ P - 1` has negative order and so acts compactly on `H^{s,p}(A)` by the Rellich theorem; the
same holds for `P ∘ Q - 1`, and Atkinson's criterion applies. The same identity gives the elliptic
estimate `‖u‖_{H^{s,p}} ≤ C (‖P u‖_{H^{s - m,p}} + ‖u‖_{H^{r,p}})`
(`exists_norm_le_mul_norm_besselPotentialSectionPseudodifferentialCLM_add`). By elliptic regularity
the kernel and the range do not depend on `s` nor on `p`
(`TauCeti.IsSectionClassicalElliptic.map_ker_besselPotentialSectionPseudodifferentialCLM`,
`TauCeti.IsSectionClassicalElliptic.comap_range_besselPotentialSectionPseudodifferentialCLM` and
their `_of_exponent` forms), and the index does not depend on `s`, on `p`
(`TauCeti.IsSectionClassicalElliptic.index_besselPotentialSectionPseudodifferentialCLM_eq`) nor on
the partitions
(`TauCeti.SquareChartPartition.index_besselPotentialSectionPseudodifferentialCLM_congr`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II,
  (3.1)–(3.8) (the `H^{s,p}` estimates and elliptic regularity).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the Fredholm property from a two-sided parametrix, and the
  independence of the index from the Sobolev order).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold ENNReal CompactConvergenceCLM

namespace TauCeti.BundleTest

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
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Pseudodifferential operators lose their order on distributional sections.** Let
`1 < p < ∞`. If a distributional section `u` of `E` is `H^{s,p}` near `x`, then its image `P u`
under a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `H^{s - m,p}` near
`x`. -/
theorem IsLocallyMemSobolevAt.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemSobolevAt s p u x) :
    IsLocallyMemSobolevAt (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x :=
  isLocallyMemSobolevAt_def.2 <| (isLocallyMemSobolevAt_def.1 h
    ).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt (s - m) hp hp_top)
    fun _ hQ _ hT ↦ isLocallyMemSobolevAt_def.1 <|
      (isLocallyMemSobolevAt_def.2 hT).sectionPseudodifferentialDualCLM hQ hp hp_top

end TauCeti.BundleTest

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest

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
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Local elliptic regularity of distributional sections.** On a σ-compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`,
and let `1 < p < ∞`. If the image `P u` of a distributional section `u` of `E` is `H^{s - m,p}`
near a point `x`, then `u` is `H^{s,p}` near `x`. -/
theorem isLocallyMemSobolevAt_of_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    (h : IsLocallyMemSobolevAt (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x) :
    IsLocallyMemSobolevAt s p u x :=
  isLocallyMemSobolevAt_def.2 <| hPe.isLocallyAt_of_extendBundleDistributionCLM hP
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt (s - m) hp hp_top)
    (fun _ hQ hQe _ hT ↦ isLocallyMemSobolevAt_def.1 <|
      hQe.isLocallyMemSobolevAt_of_sectionPseudodifferentialDualCLM hQ hp hp_top
        (isLocallyMemSobolevAt_def.2 hT))
    (isLocallyMemSobolevAt_def.1 h)

/-- **Elliptic operators lose exactly their order on distributional sections.** On a σ-compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m`, and let `1 < p < ∞`. A distributional section `u` of `E` is `H^{s,p}` near
`x` exactly when `P u` is `H^{s - m,p}` near `x`. -/
theorem isLocallyMemSobolevAt_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M} :
    IsLocallyMemSobolevAt (s - m) p
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) x ↔
      IsLocallyMemSobolevAt s p u x :=
  ⟨hPe.isLocallyMemSobolevAt_of_extendBundleDistributionCLM hP hp hp_top,
    fun h ↦ h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hP hp hp_top⟩

end TauCeti.IsSectionClassicalElliptic

/-! ### Bessel-potential spaces of distributional sections on a compact manifold -/

namespace TauCeti.SquareChartPartition

open BundleTest

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

section Mapping

variable [SigmaCompactSpace M]

variable {A} in
/-- **`H^{s,p}` mapping of pseudodifferential operators on distributional sections.** Let `A` and
`B` be square chart partitions of the dual-density bundles of `E` and `F`, and let `1 < p < ∞`. If a
distributional section `u` of `E` is `H^{s,p}` with respect to `A`, then its image `P u` under a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is `H^{s - m,p}` with respect
to `B`. -/
theorem MemBesselPotential.extendBundleDistributionCLM_sectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    (hu : A.MemBesselPotential s p u) :
    B.MemBesselPotential (s - m) p
      ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) :=
  (B.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top).2 fun x ↦
    ((A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top).1 hu
      x).extendBundleDistributionCLM_sectionPseudodifferentialCLM hP hp hp_top

/-- **`H^{s,p}` elliptic regularity of distributional sections.** Let `A` and `B` be square chart
partitions of the dual-density bundles of `E` and `F`, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`, and let `1 < p < ∞`. The image `P u` of a
distributional section `u` of `E` is `H^{s - m,p}` with respect to `B` exactly when `u` is `H^{s,p}`
with respect to `A`. -/
theorem memBesselPotential_extendBundleDistributionCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} :
    B.MemBesselPotential (s - m) p
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ↔
      A.MemBesselPotential s p u := by
  simp only [memBesselPotential_iff_forall_isLocallyMemSobolevAt _ hp hp_top,
    hPe.isLocallyMemSobolevAt_extendBundleDistributionCLM_iff hP hp hp_top]

variable (s p)

/-- The image under `P` of an element of the Bessel-potential space `H^{s,p}` of `A`, as an
element of the Bessel-potential space `H^{s - m,p}` of `B`, as a linear map. -/
private def besselPotentialSectionPseudodifferentialLinearMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →ₗ[ℝ] B.besselPotentialSpace (s - m) p :=
  (B.besselPotentialSpaceEquiv (s - m) p).symm.toLinearMap ∘ₗ LinearMap.codRestrict _
    ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ∘ₗ
      A.besselPotentialToDistribution s p) fun u ↦
    (B.mem_memBesselPotentialSubmodule (s - m) p).2
      ((A.memBesselPotential_besselPotentialToDistribution
        u).extendBundleDistributionCLM_sectionPseudodifferentialCLM B hP hp hp_top)

private theorem besselPotentialToDistribution_besselPotentialSectionPseudodifferentialLinearMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution (s - m) p
        (besselPotentialSectionPseudodifferentialLinearMap A B s p hP hp hp_top u) =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (A.besselPotentialToDistribution s p u) := by
  simp [besselPotentialSectionPseudodifferentialLinearMap]

/-- **A pseudodifferential operator between Bessel-potential spaces of distributional sections.**
For square chart partitions `A` and `B` of the dual-density bundles of `E` and `F`, a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and `1 < p < ∞`, the action of `P` on
distributional sections is a bounded operator from the Bessel-potential space `H^{s,p}` of `A` to
the Bessel-potential space `H^{s - m,p}` of `B`, for every real `s`: the element it assigns to `u`
represents the image under `P` of the distributional section represented by `u`. -/
def besselPotentialSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →L[ℝ] B.besselPotentialSpace (s - m) p :=
  -- The represented distributional section, tested on each dual-density test, depends continuously
  -- on an element of either Bessel-potential space, so the graph is closed.
  ⟨besselPotentialSectionPseudodifferentialLinearMap A B s p hP hp hp_top,
    (besselPotentialSectionPseudodifferentialLinearMap A B s p hP hp hp_top
      ).continuous_of_injective_comp_eq
      (continuous_pi fun φ ↦ A.continuous_besselPotentialToDistribution_apply s p
        ((sectionPseudodifferentialCLM P hP).densityTranspose φ))
      (continuous_pi (B.continuous_besselPotentialToDistribution_apply (s - m) p))
      (DFunLike.coe_injective.comp B.besselPotentialToDistribution_injective) fun u ↦ by
        ext φ
        simp [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialLinearMap]⟩

variable {s p}

/-- The element of `H^{s - m,p}` of `B` obtained from `u` represents the image under `P` of the
distributional section represented by `u`. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution (s - m) p
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top u) =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (A.besselPotentialToDistribution s p u) :=
  besselPotentialToDistribution_besselPotentialSectionPseudodifferentialLinearMap A B s p hP hp
    hp_top u

/-- The operator sends the tuple of localizations of `u` with respect to `A` to the tuple of
localizations of `P u` with respect to `B`. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialCLM_ofMemBesselPotential
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    (hu : A.MemBesselPotential s p u) :
    A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top (A.ofMemBesselPotential hu) =
      B.ofMemBesselPotential
        (hu.extendBundleDistributionCLM_sectionPseudodifferentialCLM B hP hp hp_top) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The action of a pseudodifferential operator on distributional sections commutes with the
inclusions `H^{s,p} ⊆ H^{r,p}`. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialCLM_besselPotentialInclusion
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {r : ℝ} (h : r ≤ s) (u : A.besselPotentialSpace s p) :
    A.besselPotentialSectionPseudodifferentialCLM B r p hP hp hp_top
        (A.besselPotentialInclusion h u) =
      B.besselPotentialInclusion (sub_le_sub_right h m)
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top u) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The action of a pseudodifferential operator on distributional sections commutes with the
inclusions `H^{s,p} ⊆ H^{s,q}`, for `1 < q ≤ p < ∞`. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialCLM_besselPotentialExponentInclusion
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hq : 1 < q)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (u : A.besselPotentialSpace s p) :
    A.besselPotentialSectionPseudodifferentialCLM B s q hP hq (ne_top_of_le_ne_top hp_top hqp)
        (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      B.besselPotentialExponentInclusion (s - m) hq hp_top hqp
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP (hq.trans_le hqp) hp_top u) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- **The parametrix identity on the `H^{s,p}` scale of distributional sections.** Let
`P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` be classical pseudodifferential operators of orders `m` and
`m'`. For `u` in the Bessel-potential space `H^{s,p}` of `A`, the element `Q (P u) - u`, read in
`H^{s,p}(A)`, represents the image under `Q ∘ P - 1` of the distributional section represented by
`u`. -/
theorem besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM_comp_sub
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {m' r : ℝ} (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hR : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators r) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : s ≤ s - m - m') (u : A.besselPotentialSpace s p) :
    A.besselPotentialToDistribution s p (A.besselPotentialInclusion h
        (B.besselPotentialSectionPseudodifferentialCLM A (s - m) p hQ hp hp_top
          (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top u)) - u) =
      (sectionPseudodifferentialCLM _ hR).extendBundleDistributionCLM
        (A.besselPotentialToDistribution s p u) := by
  simpa using extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp_sub hP hQ hR
    (A.besselPotentialToDistribution s p u)

/-- **Operators of negative order are compact on distributional sections.** Let `1 < p < ∞` and
let `R : Γ(E) → Γ(E)` be a classical pseudodifferential operator of negative order. A bounded
operator on `H^{s,p}(A)` which acts on the represented distributional sections as `R` is
compact. -/
theorem isCompactOperator_of_besselPotentialToDistribution_eq_extendBundleDistributionCLM
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {r : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators r) (hr : r < 0) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {X : A.besselPotentialSpace s p →L[ℝ] A.besselPotentialSpace s p}
    (hX : ∀ u, A.besselPotentialToDistribution s p (X u) =
      (sectionPseudodifferentialCLM R hR).extendBundleDistributionCLM
        (A.besselPotentialToDistribution s p u)) :
    IsCompactOperator X := by
  have h : s < s - r := by linarith
  -- `X` is the action `H^{s,p} → H^{s - r,p}` followed by the compact inclusion into `H^{s,p}`.
  convert (A.isCompactOperator_besselPotentialInclusion hp hp_top h).comp_clm
    (A.besselPotentialSectionPseudodifferentialCLM A s p hR hp hp_top) using 1
  ext1 u
  exact A.besselPotentialToDistribution_injective (by simp [hX])

section Congr

variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  (A' : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B' : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- The action of a pseudodifferential operator on distributional sections commutes with the
identifications `TauCeti.SquareChartPartition.besselPotentialSpaceCongr` of the `H^{s,p}` spaces
of two partitions. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialCLM_besselPotentialSpaceCongr
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    A'.besselPotentialSectionPseudodifferentialCLM B' s p hP hp hp_top
        (A.besselPotentialSpaceCongr A' s hp hp_top u) =
      B.besselPotentialSpaceCongr B' (s - m) hp hp_top
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top u) :=
  B'.besselPotentialToDistribution_injective (by simp)

/-- **The index does not depend on the partitions.** Let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` and `1 < p < ∞`. Its actions
`H^{s,p}(A) → H^{s - m,p}(B)` and `H^{s,p}(A') → H^{s - m,p}(B')` on distributional sections, for
two pairs of square chart partitions of the dual-density bundles of `E` and `F`, have the same
index. -/
theorem index_besselPotentialSectionPseudodifferentialCLM_congr
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    (A'.besselPotentialSectionPseudodifferentialCLM B' s p hP hp hp_top).index =
      (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).index := by
  have h : A'.besselPotentialSectionPseudodifferentialCLM B' s p hP hp hp_top =
      ((B.besselPotentialSpaceCongr B' (s - m) hp hp_top : _ →L[ℝ] _) ∘L
        A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top) ∘L
          ((A.besselPotentialSpaceCongr A' s hp hp_top).symm : _ →L[ℝ] _) := by
    ext1 u
    exact B'.besselPotentialToDistribution_injective (by simp)
  rw [h, ContinuousLinearMap.index_comp_equiv, ContinuousLinearMap.index_equiv_comp]

end Congr

end Mapping

end TauCeti.SquareChartPartition

/-! ### Elliptic operators on the `H^{s,p}` scale of distributional sections -/

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest SquareChartPartition

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [CompactSpace M]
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
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Elliptic operators are Fredholm on the `H^{s,p}` spaces of distributional sections.** On a
compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`, let `A` and `B` be square chart partitions of the
dual-density bundles of `E` and `F`, and let `1 < p < ∞`. For every real `s`, the action of `P` on
distributional sections is a Fredholm operator from `H^{s,p}(A)` to `H^{s - m,p}(B)`. -/
theorem isFredholm_besselPotentialSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).IsFredholm := by
  -- A parametrix `Q` of order `-m`, inverting `P` modulo operators of order `-1`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have h1 : -((1 : ℕ) : ℝ) < 0 := by norm_num
  have hs : s ≤ s - m - -m := by linarith
  -- The action of `Q`, read back in `H^{s,p}(A)`, inverts that of `P` up to the actions of
  -- `Q ∘ P - 1` and `P ∘ Q - 1`.
  refine .of_isCompactOperator_comp_sub_one (S := A.besselPotentialInclusion hs ∘L
    B.besselPotentialSectionPseudodifferentialCLM A (s - m) p hQ hp hp_top) ?_ ?_
  · -- On `H^{s,p}(A)`: `Q (P u) - u = (Q ∘ P - 1) u`.
    refine A.isCompactOperator_of_besselPotentialToDistribution_eq_extendBundleDistributionCLM
      (hN 1).2 h1 hp hp_top fun u ↦ ?_
    simpa using
      A.besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM_comp_sub B hP
        hQ (hN 1).2 hp hp_top hs u
  · -- On `H^{s - m,p}(B)`: `P (Q u) - u = (P ∘ Q - 1) u`.
    refine B.isCompactOperator_of_besselPotentialToDistribution_eq_extendBundleDistributionCLM
      (hN 1).1 h1 hp hp_top fun u ↦ ?_
    simpa using
      B.besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM_comp_sub A hQ
        hP (hN 1).1 hp hp_top (by linarith) u

/-- **The elliptic estimate on the `H^{s,p}` scale of distributional sections.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m`, let `A` and `B` be square chart partitions of the dual-density bundles of
`E` and `F`, let `1 < p < ∞` and `r ≤ s`. There is a constant `C` with
`‖u‖_{H^{s,p}} ≤ C (‖P u‖_{H^{s - m,p}} + ‖u‖_{H^{r,p}})` for every `u ∈ H^{s,p}(A)`. -/
theorem exists_norm_le_mul_norm_besselPotentialSectionPseudodifferentialCLM_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {r s : ℝ} (hrs : r ≤ s) :
    ∃ C, ∀ u : A.besselPotentialSpace s p,
      ‖u‖ ≤ C * (‖A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top u‖ +
        ‖A.besselPotentialInclusion hrs u‖) := by
  -- A parametrix `Q` of order `-m` with `R = Q ∘ P - 1` of order `-N`, where `s ≤ r + N`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hR := (hN ⌈s - r⌉₊).2
  have hNs : s ≤ r - -(⌈s - r⌉₊ : ℝ) := by linarith [Nat.le_ceil (s - r)]
  have hs : s ≤ s - m - -m := by linarith
  set S := A.besselPotentialInclusion hs ∘L
    B.besselPotentialSectionPseudodifferentialCLM A (s - m) p hQ hp hp_top
  set K := A.besselPotentialInclusion hNs ∘L
    A.besselPotentialSectionPseudodifferentialCLM A r p hR hp hp_top
  -- `u = Q (P u) - R u`, where `R u` only depends on the image of `u` in `H^{r,p}(A)`.
  have hu (u : A.besselPotentialSpace s p) :
      u = S (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top u) -
        K (A.besselPotentialInclusion hrs u) := by
    rw [eq_sub_iff_add_eq, eq_comm, ← sub_eq_iff_eq_add']
    refine A.besselPotentialToDistribution_injective ?_
    simpa [S, K] using
      A.besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM_comp_sub B hP hQ
        hR hp hp_top hs u
  refine ⟨max ‖S‖ ‖K‖, fun u ↦ ?_⟩
  conv_lhs => rw [hu u]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add]
  gcongr
  · exact (S.le_opNorm _).trans (by gcongr; exact le_max_left _ _)
  · exact (K.le_opNorm _).trans (by gcongr; exact le_max_right _ _)

/-- **Elliptic regularity of distributional sections on the `H^{s,p}` scale.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m`, let `1 < p < ∞` and `s ≤ u`. If the image under `P` of `x ∈ H^{s,p}(A)` lies
in `H^{u - m,p}(B) ⊆ H^{s - m,p}(B)`, then `x` lies in `H^{u,p}(A) ⊆ H^{s,p}(A)`. -/
theorem exists_besselPotentialInclusion_eq_of_besselPotentialSectionPseudodifferentialCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {s u : ℝ} (hsu : s ≤ u)
    {x : A.besselPotentialSpace s p} {y : B.besselPotentialSpace (u - m) p}
    (hxy : A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top x =
      B.besselPotentialInclusion (sub_le_sub_right hsu m) y) :
    ∃ x', A.besselPotentialInclusion hsu x' = x := by
  have hy := congrArg (B.besselPotentialToDistribution (s - m) p) hxy
  simp only [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM,
    besselPotentialToDistribution_besselPotentialInclusion] at hy
  have hx : A.MemBesselPotential u p (A.besselPotentialToDistribution s p x) :=
    (memBesselPotential_extendBundleDistributionCLM_iff A B hP hPe hp hp_top).1
      (hy ▸ B.memBesselPotential_besselPotentialToDistribution y)
  exact ⟨A.ofMemBesselPotential hx, A.besselPotentialToDistribution_injective (by simp)⟩

/-- **The kernel of an elliptic operator on distributional sections does not depend on the order.**
On a compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`, let `1 < p < ∞` and `s ≤ u`. The inclusion
`H^{u,p}(A) ⊆ H^{s,p}(A)` maps the kernel of `P : H^{u,p}(A) → H^{u - m,p}(B)` onto the kernel of
`P : H^{s,p}(A) → H^{s - m,p}(B)`. -/
theorem map_ker_besselPotentialSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {s u : ℝ} (hsu : s ≤ u) :
    (LinearMap.ker (A.besselPotentialSectionPseudodifferentialCLM B u p hP hp hp_top
        ).toLinearMap).map (A.besselPotentialInclusion (p := p) hsu).toLinearMap =
      LinearMap.ker
        (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).toLinearMap :=
  LinearMap.map_ker_eq_ker_of_regularity
    (A.besselPotentialSectionPseudodifferentialCLM_besselPotentialInclusion B hP hp hp_top hsu)
    (B.besselPotentialInclusion_injective _)
    fun _ _ h ↦ exists_besselPotentialInclusion_eq_of_besselPotentialSectionPseudodifferentialCLM_eq
      A B hP hPe hp hp_top hsu h

/-- **Solvability on distributional sections does not depend on the order.** On a compact manifold
of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator
of order `m`, let `1 < p < ∞` and `s ≤ u`. An element `y` of `H^{u - m,p}(B)` is `P x` for some
`x ∈ H^{u,p}(A)` exactly when it is `P x` for some `x ∈ H^{s,p}(A)`. -/
theorem comap_range_besselPotentialSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {s u : ℝ} (hsu : s ≤ u) :
    (LinearMap.range (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top
        ).toLinearMap).comap (B.besselPotentialInclusion (p := p) (sub_le_sub_right hsu m)
        ).toLinearMap =
      LinearMap.range
        (A.besselPotentialSectionPseudodifferentialCLM B u p hP hp hp_top).toLinearMap :=
  LinearMap.comap_range_eq_range_of_regularity
    (A.besselPotentialSectionPseudodifferentialCLM_besselPotentialInclusion B hP hp hp_top hsu)
    (B.besselPotentialInclusion_injective _)
    fun _ _ h ↦ exists_besselPotentialInclusion_eq_of_besselPotentialSectionPseudodifferentialCLM_eq
      A B hP hPe hp hp_top hsu h

/-- The index does not depend on the order, for a fixed exponent. -/
private theorem index_besselPotentialSectionPseudodifferentialCLM_eq_of_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {s u : ℝ} (hsu : s ≤ u) :
    (A.besselPotentialSectionPseudodifferentialCLM B u p hP hp hp_top).index =
      (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).index :=
  (isFredholm_besselPotentialSectionPseudodifferentialCLM A B hP hPe hp hp_top s
    ).index_eq_of_regularity
    (A.besselPotentialSectionPseudodifferentialCLM_besselPotentialInclusion B hP hp hp_top hsu)
    (A.besselPotentialInclusion_injective hsu) (B.besselPotentialInclusion_injective _)
    (B.denseRange_besselPotentialInclusion (u - m) hp hp_top _)
    fun _ _ h ↦ exists_besselPotentialInclusion_eq_of_besselPotentialSectionPseudodifferentialCLM_eq
      A B hP hPe hp hp_top hsu h

/-- **Elliptic regularity of distributional sections across exponents.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m` and let `1 < q ≤ p < ∞`. If the image under `P` of `x ∈ H^{s,q}(A)` lies in
`H^{s - m,p}(B) ⊆ H^{s - m,q}(B)`, then `x` lies in `H^{s,p}(A) ⊆ H^{s,q}(A)`. -/
theorem exists_besselPotentialExponentInclusion_eq_of_besselPotentialSectionPseudodifferentialCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) {s : ℝ}
    {x : A.besselPotentialSpace s q} {y : B.besselPotentialSpace (s - m) p}
    (hxy : A.besselPotentialSectionPseudodifferentialCLM B s q hP hq
        (ne_top_of_le_ne_top hp_top hqp) x =
      B.besselPotentialExponentInclusion (s - m) hq hp_top hqp y) :
    ∃ x', A.besselPotentialExponentInclusion s hq hp_top hqp x' = x := by
  have hy := congrArg (B.besselPotentialToDistribution (s - m) q) hxy
  simp only [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialCLM,
    besselPotentialToDistribution_besselPotentialExponentInclusion] at hy
  have hx : A.MemBesselPotential s p (A.besselPotentialToDistribution s q x) :=
    (memBesselPotential_extendBundleDistributionCLM_iff A B hP hPe (hq.trans_le hqp)
      hp_top).1 (hy ▸ B.memBesselPotential_besselPotentialToDistribution y)
  exact ⟨A.ofMemBesselPotential hx, A.besselPotentialToDistribution_injective (by simp)⟩

/-- **The kernel of an elliptic operator on distributional sections does not depend on the
exponent.** On a compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m` and let `1 < q ≤ p < ∞`. The inclusion
`H^{s,p}(A) ⊆ H^{s,q}(A)` maps the kernel of `P : H^{s,p}(A) → H^{s - m,p}(B)` onto the kernel of
`P : H^{s,q}(A) → H^{s - m,q}(B)`. -/
theorem map_ker_besselPotentialSectionPseudodifferentialCLM_of_exponent
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (s : ℝ) :
    (LinearMap.ker (A.besselPotentialSectionPseudodifferentialCLM B s p hP (hq.trans_le hqp)
        hp_top).toLinearMap).map (A.besselPotentialExponentInclusion s hq hp_top hqp).toLinearMap =
      LinearMap.ker (A.besselPotentialSectionPseudodifferentialCLM B s q hP hq
        (ne_top_of_le_ne_top hp_top hqp)).toLinearMap :=
  LinearMap.map_ker_eq_ker_of_regularity
    (A.besselPotentialSectionPseudodifferentialCLM_besselPotentialExponentInclusion B hP hq
      hp_top hqp)
    (B.besselPotentialExponentInclusion_injective hq hp_top hqp)
    fun _ _ h ↦
      exists_besselPotentialExponentInclusion_eq_of_besselPotentialSectionPseudodifferentialCLM_eq A
        B hP hPe hq hp_top hqp h

/-- **Solvability on distributional sections does not depend on the exponent.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m` and let `1 < q ≤ p < ∞`. An element `y` of `H^{s - m,p}(B)` is `P x` for some
`x ∈ H^{s,p}(A)` exactly when it is `P x` for some `x ∈ H^{s,q}(A)`. -/
theorem comap_range_besselPotentialSectionPseudodifferentialCLM_of_exponent
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (s : ℝ) :
    (LinearMap.range (A.besselPotentialSectionPseudodifferentialCLM B s q hP hq
        (ne_top_of_le_ne_top hp_top hqp)).toLinearMap).comap
        (B.besselPotentialExponentInclusion (s - m) hq hp_top hqp).toLinearMap =
      LinearMap.range (A.besselPotentialSectionPseudodifferentialCLM B s p hP
        (hq.trans_le hqp) hp_top).toLinearMap :=
  LinearMap.comap_range_eq_range_of_regularity
    (A.besselPotentialSectionPseudodifferentialCLM_besselPotentialExponentInclusion B hP hq
      hp_top hqp)
    (B.besselPotentialExponentInclusion_injective hq hp_top hqp)
    fun _ _ h ↦
      exists_besselPotentialExponentInclusion_eq_of_besselPotentialSectionPseudodifferentialCLM_eq A
        B hP hPe hq hp_top hqp h

/-- The index does not depend on the exponent, for a fixed order. -/
private theorem index_besselPotentialSectionPseudodifferentialCLM_eq_of_exponent_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (s : ℝ) :
    (A.besselPotentialSectionPseudodifferentialCLM B s p hP (hq.trans_le hqp) hp_top).index =
      (A.besselPotentialSectionPseudodifferentialCLM B s q hP hq
        (ne_top_of_le_ne_top hp_top hqp)).index :=
  (isFredholm_besselPotentialSectionPseudodifferentialCLM A B hP hPe hq
    (ne_top_of_le_ne_top hp_top hqp) s).index_eq_of_regularity
    (A.besselPotentialSectionPseudodifferentialCLM_besselPotentialExponentInclusion B hP hq
      hp_top hqp)
    (A.besselPotentialExponentInclusion_injective hq hp_top hqp)
    (B.besselPotentialExponentInclusion_injective hq hp_top hqp)
    (B.denseRange_besselPotentialExponentInclusion hq hp_top hqp)
    fun _ _ h ↦
      exists_besselPotentialExponentInclusion_eq_of_besselPotentialSectionPseudodifferentialCLM_eq A
        B hP hPe hq hp_top hqp h

/-- **The index of an elliptic operator on distributional sections does not depend on the order
nor on the exponent.** On a compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m`. For all real `s`, `u` and all
`1 < p, q < ∞`, its actions `H^{s,p}(A) → H^{s - m,p}(B)` and `H^{u,q}(A) → H^{u - m,q}(B)` on
distributional sections have the same index. -/
theorem index_besselPotentialSectionPseudodifferentialCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hq : 1 < q) (hq_top : q ≠ (∞ : ℝ≥0∞)) (s u : ℝ) :
    (A.besselPotentialSectionPseudodifferentialCLM B u q hP hq hq_top).index =
      (A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top).index := by
  -- Change the order at the exponent `q`, then the exponent at the order `s`.
  have hs : ∀ {s u : ℝ},
      (A.besselPotentialSectionPseudodifferentialCLM B u q hP hq hq_top).index =
        (A.besselPotentialSectionPseudodifferentialCLM B s q hP hq hq_top).index := by
    intro s u
    rcases le_total s u with hsu | hus
    · exact index_besselPotentialSectionPseudodifferentialCLM_eq_of_le A B hP hPe hq hq_top hsu
    · exact (index_besselPotentialSectionPseudodifferentialCLM_eq_of_le A B hP hPe hq hq_top
        hus).symm
  rw [hs (s := s)]
  rcases le_total q p with hqp | hpq
  · exact (index_besselPotentialSectionPseudodifferentialCLM_eq_of_exponent_le A B hP hPe hq
      hp_top hqp s).symm
  · exact index_besselPotentialSectionPseudodifferentialCLM_eq_of_exponent_le A B hP hPe hp
      hq_top hpq s

end TauCeti.IsSectionClassicalElliptic
