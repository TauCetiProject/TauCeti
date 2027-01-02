/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Conjugation.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Besov.MetricPairing
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LittleBesov
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Besov.Restrict

/-!
# Real pseudodifferential operators on the Besov and Hölder–Zygmund spaces

Let `V` and `W` be smooth real vector bundles of finite rank over a manifold `M` of positive
dimension modelled on `ℝⁿ`, and let `D : Γ(V) → Γ(W)` be a real operator whose complexification
`D_ℂ : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` is a classical pseudodifferential operator of real order `m`. Besides
differential operators, these include parametrices of real elliptic operators. The operator `D` acts
on distributional sections of `V` (`TauCeti.BundleTest.realSectionPseudodifferentialCLM`), and
`D_ℂ (1 ⊗ v) = 1 ⊗ D v`.

**Local regularity.** Since `1 ⊗ v` is `B^s_{p,q}` near a point exactly when `v` is, the mapping
property and the elliptic regularity of `D_ℂ` near a point hold for `D`, for every real `s` and
`1 ≤ p, q ≤ ∞`: if `v` is `B^s_{p,q}` near `x`, then `D v` is `B^{s - m}_{p,q}` near `x`, and the
converse holds if `D_ℂ` is elliptic. The same is true for the little Besov spaces `b^s_{p,∞}`. For
`p = q = ∞` these are the local Hölder–Zygmund spaces `𝒞^s` and their little versions.

**The bounded operators.** Let `M` be compact. For all real orders with `t + m ≤ s`, the operator
`D` restricts to bounded operators

`D : B^s_{p,q}(V) →L[ℝ] B^t_{p,q}(W)` and `D : b^s_{p,∞}(V) →L[ℝ] b^t_{p,∞}(W)`

between the Besov and little Besov spaces of square chart partitions
(`TauCeti.SquareChartPartition.besovRealSectionPseudodifferentialCLM`,
`TauCeti.SquareChartPartition.littleBesovRealSectionPseudodifferentialCLM`). As for real
differential operators on the spaces `H^{s,p}`
(`TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM`), the target order `t` is a
separate parameter, so that the operators compose. Smooth sections are not dense in `B^s_{p,q}` if
`p` or `q` is infinite, so identities between these operators are proved on distributional sections
and not by approximation.

## Main definitions

* `TauCeti.SquareChartPartition.besovRealSectionPseudodifferentialCLM`: the bounded operator
  `B^s_{p,q}(V) → B^t_{p,q}(W)`, for `t + m ≤ s`.
* `TauCeti.SquareChartPartition.littleBesovRealSectionPseudodifferentialCLM`: its restriction
  `b^s_{p,∞}(V) → b^t_{p,∞}(W)`.

## Main results

* `IsLocallyMemBesovAt.extendBundleDistributionCLM_realSectionPseudodifferentialCLM` and
  `IsLocallyMemLittleBesovAt.extendBundleDistributionCLM_realSectionPseudodifferentialCLM` in the
  namespace `TauCeti.BundleTest`: the local mapping property.
* `TauCeti.IsSectionClassicalElliptic.isLocallyMemBesovAt_extendBundleDistributionCLM_real_iff`,
  `TauCeti.IsSectionClassicalElliptic.isLocallyMemLittleBesovAt_extendBundleDistributionCLM_real_iff`:
  local elliptic regularity.
* `besovRealSectionPseudodifferentialCLM_besovOfContMDiffSection` in the namespace
  `TauCeti.SquareChartPartition`: the operator extends the action on smooth sections.
* `TauCeti.SquareChartPartition.besovRealSectionPseudodifferentialCLM_comp`,
  `TauCeti.SquareChartPartition.besovRealSectionPseudodifferentialCLM_add`,
  `TauCeti.SquareChartPartition.besovRealSectionPseudodifferentialCLM_sub`,
  `TauCeti.SquareChartPartition.besovRealSectionPseudodifferentialCLM_smul`: compatibility with
  composition, and linearity in `D`.
* `TauCeti.SquareChartPartition.littleBesovRealSectionPseudodifferentialCLM_comp`,
  `TauCeti.SquareChartPartition.littleBesovRealSectionPseudodifferentialCLM_add`,
  `TauCeti.SquareChartPartition.littleBesovRealSectionPseudodifferentialCLM_sub`,
  `TauCeti.SquareChartPartition.littleBesovRealSectionPseudodifferentialCLM_smul`: the same on the
  little Besov spaces.
* `TauCeti.SquareChartPartition.besovMetricPairing_besovRealSectionPseudodifferentialCLM`: formal
  adjoints are adjoint for the `L²` pairings.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (3.32)–(3.34)
  (the Zygmund spaces and the mapping theorem on them).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds).
-/

public section

noncomputable section

open Bundle ContMDiffSection TauCeti.BundleTest
open scoped ContDiff Manifold TensorProduct ENNReal

namespace TauCeti

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {φ : ContDiffBump (0 : CoordinateSpace n)} {m r s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Local regularity -/

section Local

variable [SigmaCompactSpace M] {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V} {x : M}

/-- **Real pseudodifferential operators lose their order on the Besov scale.** If a distributional
section `v` of `V` is `B^s_{p,q}` near `x`, then its image `D v` under a real operator `D` whose
complexification is a classical pseudodifferential operator of order `m` is `B^{s - m}_{p,q}` near
`x`, for all `1 ≤ p, q ≤ ∞`. For `p = q = ∞` this is the order shift `𝒞^s → 𝒞^{s - m}` on the local
Hölder–Zygmund spaces. -/
theorem BundleTest.IsLocallyMemBesovAt.extendBundleDistributionCLM_realSectionPseudodifferentialCLM
    [Fact (1 ≤ q)] (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (h : IsLocallyMemBesovAt φ s p q v x) :
    IsLocallyMemBesovAt φ (s - m) p q
      ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) x := by
  rw [← BundleDistribution.isLocallyMemBesovAt_oneTmulCLM_iff] at h ⊢
  rw [← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM]
  exact h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hD

/-- **Real pseudodifferential operators lose their order on the little Besov scale.** If a
distributional section `v` of `V` is `b^s_{p,∞}` near `x`, then its image `D v` under a real
operator `D` whose complexification is a classical pseudodifferential operator of order `m` is
`b^{s - m}_{p,∞}` near `x`, for all `1 ≤ p ≤ ∞`. -/
theorem
BundleTest.IsLocallyMemLittleBesovAt.extendBundleDistributionCLM_realSectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (h : IsLocallyMemLittleBesovAt φ s p v x) :
    IsLocallyMemLittleBesovAt φ (s - m) p
      ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) x := by
  rw [← BundleDistribution.isLocallyMemLittleBesovAt_oneTmulCLM_iff] at h ⊢
  rw [← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM]
  exact h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hD

/-- **Real elliptic operators lose exactly their order on the Besov scale.** Let `D` be a real
operator whose complexification is an elliptic classical pseudodifferential operator of order `m`.
A distributional section `v` of `V` is `B^s_{p,q}` near `x` exactly when `D v` is `B^{s - m}_{p,q}`
near `x`, for all `1 ≤ p, q ≤ ∞`. -/
theorem IsSectionClassicalElliptic.isLocallyMemBesovAt_extendBundleDistributionCLM_real_iff
    [Fact (1 ≤ q)] (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    IsLocallyMemBesovAt φ (s - m) p q
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) x ↔
      IsLocallyMemBesovAt φ s p q v x := by
  rw [← BundleDistribution.isLocallyMemBesovAt_oneTmulCLM_iff,
    ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM,
    hDe.isLocallyMemBesovAt_extendBundleDistributionCLM_iff hD,
    BundleDistribution.isLocallyMemBesovAt_oneTmulCLM_iff]

/-- **Real elliptic operators lose exactly their order on the little Besov scale.** Let `D` be a
real operator whose complexification is an elliptic classical pseudodifferential operator of order
`m`. A distributional section `v` of `V` is `b^s_{p,∞}` near `x` exactly when `D v` is
`b^{s - m}_{p,∞}` near `x`, for all `1 ≤ p ≤ ∞`. -/
theorem IsSectionClassicalElliptic.isLocallyMemLittleBesovAt_extendBundleDistributionCLM_real_iff
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    IsLocallyMemLittleBesovAt φ (s - m) p
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) x ↔
      IsLocallyMemLittleBesovAt φ s p v x := by
  rw [← BundleDistribution.isLocallyMemLittleBesovAt_oneTmulCLM_iff,
    ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM,
    hDe.isLocallyMemLittleBesovAt_extendBundleDistributionCLM_iff hD,
    BundleDistribution.isLocallyMemLittleBesovAt_oneTmulCLM_iff]

end Local

/-! ### The action on the Besov spaces -/

namespace SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Mapping

variable [SigmaCompactSpace M]
  {A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V}

/-- **Real pseudodifferential operators cost their order in Besov regularity.** If the
complexification of `D` is a classical pseudodifferential operator of order `m` and `v` is
`B^s_{p,q}`, then `D v` is `B^t_{p,q}` whenever `t + m ≤ s`, for all `1 ≤ p, q ≤ ∞`. -/
theorem MemBesov.extendBundleDistributionCLM_realSectionPseudodifferentialCLM [Fact (1 ≤ q)]
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (hv : A.MemBesov φ s p q v) :
    B.MemBesov φ t p q ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) := by
  refine MemBesov.mono ?_ (le_sub_iff_add_le.2 h) le_rfl
  rw [memBesov_iff_forall_isLocallyMemBesovAt] at hv ⊢
  exact fun x ↦ (hv x).extendBundleDistributionCLM_realSectionPseudodifferentialCLM hD

/-- **Real pseudodifferential operators cost their order in little Besov regularity.** If the
complexification of `D` is a classical pseudodifferential operator of order `m` and `v` is
`b^s_{p,∞}`, then `D v` is `b^t_{p,∞}` whenever `t + m ≤ s`, for all `1 ≤ p ≤ ∞`. -/
theorem MemLittleBesov.extendBundleDistributionCLM_realSectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (hv : A.MemLittleBesov φ s p v) :
    B.MemLittleBesov φ t p
      ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) := by
  refine MemLittleBesov.mono ?_ (le_sub_iff_add_le.2 h)
  rw [memLittleBesov_iff_forall_isLocallyMemLittleBesovAt] at hv ⊢
  exact fun x ↦ (hv x).extendBundleDistributionCLM_realSectionPseudodifferentialCLM hD

end Mapping

section Operator

variable [SigmaCompactSpace M] [Fact (1 ≤ q)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- **Real pseudodifferential operators on the Besov spaces.** A real operator `D : Γ(V) → Γ(W)`
whose complexification is a classical pseudodifferential operator of order `m`, as a bounded
operator `B^s_{p,q}(V) → B^t_{p,q}(W)`, for real orders with `t + m ≤ s` and all `1 ≤ p, q ≤ ∞`. It
is the restriction of the action of `D` on distributional sections
(`besovToDistribution_besovRealSectionPseudodifferentialCLM`), and agrees with `D` on smooth
sections (`besovRealSectionPseudodifferentialCLM_besovOfContMDiffSection`). For `p = q = ∞` it is a
bounded operator between Hölder–Zygmund spaces. -/
def besovRealSectionPseudodifferentialCLM (φ : ContDiffBump (0 : CoordinateSpace n))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s) :
    A.besovSpace φ s p q →L[ℝ] B.besovSpace φ t p q :=
  A.besovRestrictCLM B φ φ
    (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM.toLinearMap _
    (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM_apply
    fun _ hv ↦ hv.extendBundleDistributionCLM_realSectionPseudodifferentialCLM B hD h

/-- The operator on the Besov spaces is the restriction of the action on distributional sections. -/
@[simp]
theorem besovToDistribution_besovRealSectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (u : A.besovSpace φ s p q) :
    B.besovToDistribution φ t p q (A.besovRealSectionPseudodifferentialCLM B φ p q hD h u) =
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM
        (A.besovToDistribution φ s p q u) :=
  A.besovToDistribution_besovRestrictCLM B φ φ _ _ _ _ u

/-- The bounded operator sends the element of the Besov space of `A` representing `v` to the element
of the Besov space of `B` representing `D v`. -/
@[simp]
theorem besovRealSectionPseudodifferentialCLM_ofMemBesov
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V} (hv : A.MemBesov φ s p q v) :
    A.besovRealSectionPseudodifferentialCLM B φ p q hD h (A.ofMemBesov φ hv) =
      B.ofMemBesov φ (hv.extendBundleDistributionCLM_realSectionPseudodifferentialCLM B hD h) :=
  B.besovToDistribution_injective φ (by simp)

/-- On smooth sections, the operator on the Besov spaces is the given operator. -/
@[simp]
theorem besovRealSectionPseudodifferentialCLM_besovOfContMDiffSection
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
    A.besovRealSectionPseudodifferentialCLM B φ p q hD h (A.besovOfContMDiffSection φ s p q u) =
      B.besovOfContMDiffSection φ t p q (D u) :=
  B.besovToDistribution_injective φ (by simp)

/-- The actions of a real pseudodifferential operator on two Besov spaces
`B^s_{p,q} ⊆ B^{s'}_{p,q'}` agree, for any target orders. -/
theorem besovRealSectionPseudodifferentialCLM_besovInclusion {s' t' : ℝ} {q' : ℝ≥0∞}
    [Fact (1 ≤ q')] (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (h : t + m ≤ s) (h' : t' + m ≤ s') (hs : s' ≤ s) (ht : t' ≤ t) (hq : q ≤ q')
    (u : A.besovSpace φ s p q) :
    A.besovRealSectionPseudodifferentialCLM B φ p q' hD h' (A.besovInclusion φ p hs hq u) =
      B.besovInclusion φ p ht hq (A.besovRealSectionPseudodifferentialCLM B φ p q hD h u) :=
  B.besovToDistribution_injective φ (by simp)

/-- The identity acts on the Besov spaces as the inclusion `B^s_{p,q}(V) ⊆ B^t_{p,q}(V)`, whatever
nonnegative order is assigned to it. -/
theorem besovRealSectionPseudodifferentialCLM_id
    (hid : complexifyLinearMap (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] _) ∈
      sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s) (hts : t ≤ s) :
    A.besovRealSectionPseudodifferentialCLM A φ p q hid h = A.besovInclusion φ p hts le_rfl :=
  ContinuousLinearMap.ext fun u ↦ A.besovToDistribution_injective φ (by simp)

/-- **Composition.** On the Besov spaces, the composite of the operators of `R` and `D` is the
operator of `R ∘ D`. The order `m''` of the composite is a separate parameter, since `R ∘ D` may be
known to have another order than the sum of those of `R` and `D`. -/
theorem besovRealSectionPseudodifferentialCLM_comp
    {ν : Type*} [Fintype ν] {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] {U : M → Type*} [TopologicalSpace (TotalSpace K U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [∀ x, IsTopologicalAddGroup (U x)] [∀ x, ContinuousSMul ℝ (U x)] [FiberBundle K U]
    [VectorBundle ℝ K U] [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] U x)] [∀ x, IsComplexificationTopology (U x)]
    (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (K →L[ℝ] ℝ)
      (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯}
    {m' m'' : ℝ} (hR : complexifyLinearMap R ∈ sectionClassicalPseudodifferentialOperators m')
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hRD : complexifyLinearMap (R ∘ₗ D) ∈ sectionClassicalPseudodifferentialOperators m'')
    (h₁ : t + m' ≤ s) (h₂ : s + m ≤ r) (h : t + m'' ≤ r) :
    B.besovRealSectionPseudodifferentialCLM C φ p q hR h₁ ∘L
        A.besovRealSectionPseudodifferentialCLM B φ p q hD h₂ =
      A.besovRealSectionPseudodifferentialCLM C φ p q hRD h :=
  ContinuousLinearMap.ext fun u ↦ C.besovToDistribution_injective φ <| by
    simp [extendBundleDistributionCLM_realSectionPseudodifferentialCLM_comp hR hD hRD]

section Linearity

variable {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {m' m'' : ℝ}

/-- **Additivity in the operator.** On the Besov spaces, the operator of `D + D'` is the sum of the
operators of `D` and `D'`. The three orders are separate parameters, so that `D'` may be a
perturbation of lower order than `D`. -/
theorem besovRealSectionPseudodifferentialCLM_add
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D + D') ∈ sectionClassicalPseudodifferentialOperators m'')
    (h : t + m ≤ s) (h' : t + m' ≤ s) (h'' : t + m'' ≤ s) :
    A.besovRealSectionPseudodifferentialCLM B φ p q hDD' h'' =
      A.besovRealSectionPseudodifferentialCLM B φ p q hD h +
        A.besovRealSectionPseudodifferentialCLM B φ p q hD' h' :=
  ContinuousLinearMap.ext fun u ↦ B.besovToDistribution_injective φ <| by
    simp [extendBundleDistributionCLM_realSectionPseudodifferentialCLM_add hD hD' hDD']

/-- **Subtraction in the operator.** On the Besov spaces, the operator of `D - D'` is the difference
of the operators of `D` and `D'`. The three orders are separate parameters, since `D - D'` may have
lower order than `D` and `D'`. -/
theorem besovRealSectionPseudodifferentialCLM_sub
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D - D') ∈ sectionClassicalPseudodifferentialOperators m'')
    (h : t + m ≤ s) (h' : t + m' ≤ s) (h'' : t + m'' ≤ s) :
    A.besovRealSectionPseudodifferentialCLM B φ p q hDD' h'' =
      A.besovRealSectionPseudodifferentialCLM B φ p q hD h -
        A.besovRealSectionPseudodifferentialCLM B φ p q hD' h' :=
  ContinuousLinearMap.ext fun u ↦ B.besovToDistribution_injective φ <| by
    simp [extendBundleDistributionCLM_realSectionPseudodifferentialCLM_sub hD hD' hDD']

/-- **Homogeneity in the operator.** On the Besov spaces, the operator of `c D` is `c` times the
operator of `D`. The orders of `D` and `c D` are separate parameters. -/
theorem besovRealSectionPseudodifferentialCLM_smul (c : ℝ)
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hcD : complexifyLinearMap (c • D) ∈ sectionClassicalPseudodifferentialOperators m')
    (h : t + m ≤ s) (h' : t + m' ≤ s) :
    A.besovRealSectionPseudodifferentialCLM B φ p q hcD h' =
      c • A.besovRealSectionPseudodifferentialCLM B φ p q hD h :=
  ContinuousLinearMap.ext fun u ↦ B.besovToDistribution_injective φ <| by
    simp [extendBundleDistributionCLM_realSectionPseudodifferentialCLM_smul c hD hcD]

end Linearity

end Operator

/-! ### The action on the little Besov spaces -/

section Little

variable [SigmaCompactSpace M]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- **Real pseudodifferential operators on the little Besov spaces.** The bounded operator
`D : B^s_{p,∞}(V) → B^t_{p,∞}(W)`, `t + m ≤ s`
(`TauCeti.SquareChartPartition.besovRealSectionPseudodifferentialCLM`), maps the little Besov space
`b^s_{p,∞}(V)` into `b^t_{p,∞}(W)`; this is its restriction. For `p = ∞` it is a bounded operator
between little Hölder–Zygmund spaces. -/
def littleBesovRealSectionPseudodifferentialCLM (φ : ContDiffBump (0 : CoordinateSpace n))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s) :
    A.littleBesovSpace φ s p →L[ℝ] B.littleBesovSpace φ t p :=
  ((A.besovRealSectionPseudodifferentialCLM B φ p ∞ hD h).comp
      (A.littleBesovSpace φ s p).subtypeL).codRestrict _ fun u ↦
    (B.mem_littleBesovSpace_iff_memLittleBesov φ).2 <| by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        besovToDistribution_besovRealSectionPseudodifferentialCLM]
      exact ((A.mem_littleBesovSpace_iff_memLittleBesov φ).1
        u.property).extendBundleDistributionCLM_realSectionPseudodifferentialCLM B hD h

/-- On the little Besov space, the action of `D` is its action on the Besov space `B^s_{p,∞}`. -/
@[simp]
theorem coe_littleBesovRealSectionPseudodifferentialCLM_apply
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (u : A.littleBesovSpace φ s p) :
    (A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h u : B.besovSpace φ t p ∞) =
      A.besovRealSectionPseudodifferentialCLM B φ p ∞ hD h u :=
  (rfl)

/-- The bounded operator sends the element of the little Besov space of `A` representing `v` to the
element of the little Besov space of `B` representing `D v`. -/
@[simp]
theorem littleBesovRealSectionPseudodifferentialCLM_ofMemLittleBesov
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V} (hv : A.MemLittleBesov φ s p v) :
    A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h (A.ofMemLittleBesov φ hv) =
      B.ofMemLittleBesov φ
        (hv.extendBundleDistributionCLM_realSectionPseudodifferentialCLM B hD h) :=
  Subtype.ext <| by
    rw [coe_littleBesovRealSectionPseudodifferentialCLM_apply, coe_ofMemLittleBesov,
      coe_ofMemLittleBesov, besovRealSectionPseudodifferentialCLM_ofMemBesov]

/-- The identity acts on the little Besov spaces as the inclusion `b^s_{p,∞}(V) ⊆ b^t_{p,∞}(V)`,
whatever nonnegative order is assigned to it. -/
theorem coe_littleBesovRealSectionPseudodifferentialCLM_id_apply
    (hid : complexifyLinearMap (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] _) ∈
      sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s) (hts : t ≤ s)
    (u : A.littleBesovSpace φ s p) :
    (A.littleBesovRealSectionPseudodifferentialCLM A φ p hid h u : A.besovSpace φ t p ∞) =
      A.besovInclusion φ p hts le_rfl u := by
  rw [coe_littleBesovRealSectionPseudodifferentialCLM_apply,
    besovRealSectionPseudodifferentialCLM_id A hid h hts]

/-- **Composition.** On the little Besov spaces, the composite of the operators of `R` and `D` is
the operator of `R ∘ D`, for any order `m''` of the composite. -/
theorem littleBesovRealSectionPseudodifferentialCLM_comp
    {ν : Type*} [Fintype ν] {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] {U : M → Type*} [TopologicalSpace (TotalSpace K U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [∀ x, IsTopologicalAddGroup (U x)] [∀ x, ContinuousSMul ℝ (U x)] [FiberBundle K U]
    [VectorBundle ℝ K U] [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] U x)] [∀ x, IsComplexificationTopology (U x)]
    (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (K →L[ℝ] ℝ)
      (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯}
    {m' m'' : ℝ} (hR : complexifyLinearMap R ∈ sectionClassicalPseudodifferentialOperators m')
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hRD : complexifyLinearMap (R ∘ₗ D) ∈ sectionClassicalPseudodifferentialOperators m'')
    (h₁ : t + m' ≤ s) (h₂ : s + m ≤ r) (h : t + m'' ≤ r) :
    B.littleBesovRealSectionPseudodifferentialCLM C φ p hR h₁ ∘L
        A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h₂ =
      A.littleBesovRealSectionPseudodifferentialCLM C φ p hRD h :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
    simpa using DFunLike.congr_fun
      (A.besovRealSectionPseudodifferentialCLM_comp B C hR hD hRD h₁ h₂ h)
      (u : A.besovSpace φ r p ∞)

section Linearity

variable {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {m' m'' : ℝ}

/-- **Additivity in the operator.** On the little Besov spaces, the operator of `D + D'` is the sum
of the operators of `D` and `D'`, for any three orders. -/
theorem littleBesovRealSectionPseudodifferentialCLM_add
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D + D') ∈ sectionClassicalPseudodifferentialOperators m'')
    (h : t + m ≤ s) (h' : t + m' ≤ s) (h'' : t + m'' ≤ s) :
    A.littleBesovRealSectionPseudodifferentialCLM B φ p hDD' h'' =
      A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h +
        A.littleBesovRealSectionPseudodifferentialCLM B φ p hD' h' :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
    simpa using DFunLike.congr_fun
      (A.besovRealSectionPseudodifferentialCLM_add B hD hD' hDD' h h' h'')
      (u : A.besovSpace φ s p ∞)

/-- **Subtraction in the operator.** On the little Besov spaces, the operator of `D - D'` is the
difference of the operators of `D` and `D'`, for any three orders. -/
theorem littleBesovRealSectionPseudodifferentialCLM_sub
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D - D') ∈ sectionClassicalPseudodifferentialOperators m'')
    (h : t + m ≤ s) (h' : t + m' ≤ s) (h'' : t + m'' ≤ s) :
    A.littleBesovRealSectionPseudodifferentialCLM B φ p hDD' h'' =
      A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h -
        A.littleBesovRealSectionPseudodifferentialCLM B φ p hD' h' :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
    simpa using DFunLike.congr_fun
      (A.besovRealSectionPseudodifferentialCLM_sub B hD hD' hDD' h h' h'')
      (u : A.besovSpace φ s p ∞)

/-- **Homogeneity in the operator.** On the little Besov spaces, the operator of `c D` is `c` times
the operator of `D`, for any orders of `D` and `c D`. -/
theorem littleBesovRealSectionPseudodifferentialCLM_smul (c : ℝ)
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hcD : complexifyLinearMap (c • D) ∈ sectionClassicalPseudodifferentialOperators m')
    (h : t + m ≤ s) (h' : t + m' ≤ s) :
    A.littleBesovRealSectionPseudodifferentialCLM B φ p hcD h' =
      c • A.littleBesovRealSectionPseudodifferentialCLM B φ p hD h :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
    simpa using DFunLike.congr_fun
      (A.besovRealSectionPseudodifferentialCLM_smul B c hD hcD h h')
      (u : A.besovSpace φ s p ∞)

end Linearity

end Little

end SquareChartPartition

end TauCeti

/-! ### Formal adjoints -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti

-- A smooth Riemannian metric on `M` is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  (gV : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  (hgV : ∀ x (v w : V x), gV.inner x v w = ⟪v, w⟫)
  (gW : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W)
  (hgW : ∀ x (v w : W x), gW.inner x v w = ⟪v, w⟫)
  (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))
  {m s t : ℝ} (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)

namespace SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

include hgV hgW hDD' in
/-- **Formal adjoints on the Besov spaces.** Let `D` be a real operator whose complexification is a
classical pseudodifferential operator, and let `D'` be a formal adjoint of `D` for the Riemannian
volume. Then `∫ ⟪w, D u⟫ dV = ∫ ⟪D' w, u⟫ dV` for every `u ∈ B^s_{p,q}(V)` and every smooth section
`w` of `W`, for the extensions of the `L²` pairings to `B^t_{p,q}(W)` and `B^s_{p,q}(V)`. -/
theorem besovMetricPairing_besovRealSectionPseudodifferentialCLM (h : t + m ≤ s)
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯) (u : A.besovSpace φ s p q) :
    B.besovMetricPairing φ t p q gW w (A.besovRealSectionPseudodifferentialCLM B φ p q hD h u) =
      A.besovMetricPairing φ s p q gV (D' w) u := by
  rw [besovMetricPairing_apply, besovMetricPairing_apply,
    besovToDistribution_besovRealSectionPseudodifferentialCLM,
    ContinuousLinearMap.extendBundleDistributionCLM_apply,
    densityTranspose_realSectionPseudodifferentialCLM_dualDensityCLE gV hgV gW hgW hDD' hD]

end SquareChartPartition

end TauCeti
