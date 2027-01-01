/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Conjugation.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.BesselPotential
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.Lp
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Real pseudodifferential operators on the spaces `H^{s,p}` of distributional sections

Let `V` and `W` be smooth real vector bundles of finite rank over a manifold `M` of positive
dimension modelled on `ℝⁿ`, and let `D : Γ(V) → Γ(W)` be a real operator whose complexification
`D_ℂ : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` is a classical pseudodifferential operator of real order `m`. Besides
differential operators, these include parametrices and powers of real elliptic operators. The
operator `D` acts on distributional sections of `V`
(`TauCeti.BundleTest.realSectionPseudodifferentialCLM`), and `D_ℂ (1 ⊗ v) = 1 ⊗ D v`. Let
`1 < p < ∞`.

**Local regularity.** Since `1 ⊗ v` is `H^{s,p}` near a point exactly when `v` is, the mapping
property and the elliptic regularity of `D_ℂ` near a point hold for `D`: if `v` is `H^{s,p}` near
`x`, then `D v` is `H^{s - m,p}` near `x`, and the converse holds if `D_ℂ` is elliptic.

**The bounded operator.** For all real orders with `t + m ≤ s`, the operator `D` restricts to

`D : H^{s,p}(V) →L[ℝ] H^{t,p}(W)`

between the Bessel-potential spaces of square chart partitions
(`TauCeti.SquareChartPartition.besselPotentialRealSectionPseudodifferentialCLM`), bounded by the
closed graph theorem. On a compact manifold it is the unique bounded operator that agrees with `D`
on smooth sections. As for differential operators, whose action
`TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM` it extends, the target order
`t` is a separate parameter. If `t + m < s` the operator is compact, by Rellich's theorem. If `D'`
is a formal adjoint of `D`, then `∫ ⟪w, D u⟫ dV = ∫ ⟪D' w, u⟫ dV` for `u ∈ H^{s,p}(V)` and smooth
`w`.

## Main definitions

* `TauCeti.SquareChartPartition.besselPotentialRealSectionPseudodifferentialCLM`: the bounded
  operator `H^{s,p}(V) → H^{t,p}(W)`, for `t + m ≤ s`.

## Main results

* `IsLocallyMemSobolevAt.extendBundleDistributionCLM_realSectionPseudodifferentialCLM` in the
  namespace `TauCeti.BundleTest`, and
  `TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_extendBundleDistributionCLM_real_iff`:
  the local mapping property and local elliptic regularity.
* `besselPotentialRealSectionPseudodifferentialCLM_besselPotentialOfContMDiffSection` in the
  namespace `TauCeti.SquareChartPartition`: the operator extends the action on smooth sections.
* `besselPotentialRealSectionPseudodifferentialCLM_eq_besselPotentialDifferentialOperatorCLM` in
  the namespace `TauCeti.SquareChartPartition`: the comparison for differential operators.
* `TauCeti.SquareChartPartition.besselPotentialRealSectionPseudodifferentialCLM_comp`,
  `TauCeti.SquareChartPartition.besselPotentialRealSectionPseudodifferentialCLM_add`,
  `TauCeti.SquareChartPartition.besselPotentialRealSectionPseudodifferentialCLM_sub`,
  `TauCeti.SquareChartPartition.besselPotentialRealSectionPseudodifferentialCLM_smul`:
  compatibility with composition, and linearity in `D`.
* `isCompactOperator_besselPotentialRealSectionPseudodifferentialCLM_sub` in the namespace
  `TauCeti.SquareChartPartition`: lower-order perturbations are compact.
* `besselPotentialMetricPairing_besselPotentialRealSectionPseudodifferentialCLM` in the namespace
  `TauCeti.SquareChartPartition`: formal adjoints are adjoint for the `L²` pairings.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles and their action on
  distributional sections).
* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, §6 (operators on the spaces `H^{s,p}`).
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
  {m r s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Local regularity -/

section Local

variable [SigmaCompactSpace M] {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V} {x : M}

/-- **Real pseudodifferential operators lose their order on distributional sections.** Let
`1 < p < ∞`. If a distributional section `v` of `V` is `H^{s,p}` near `x`, then its image `D v`
under a real operator `D` whose complexification is a classical pseudodifferential operator of order
`m` is `H^{s - m,p}` near `x`. -/
theorem
BundleTest.IsLocallyMemSobolevAt.extendBundleDistributionCLM_realSectionPseudodifferentialCLM
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : IsLocallyMemSobolevAt s p v x) :
    IsLocallyMemSobolevAt (s - m) p
      ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) x := by
  rw [← BundleDistribution.isLocallyMemSobolevAt_oneTmulCLM_iff hp hp_top] at h ⊢
  rw [← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM]
  exact h.extendBundleDistributionCLM_sectionPseudodifferentialCLM hD hp hp_top

/-- **Real elliptic operators lose exactly their order on distributional sections.** Let
`1 < p < ∞`, and let `D` be a real operator whose complexification is an elliptic classical
pseudodifferential operator of order `m`. A distributional section `v` of `V` is `H^{s,p}` near `x`
exactly when `D v` is `H^{s - m,p}` near `x`. -/
theorem IsSectionClassicalElliptic.isLocallyMemSobolevAt_extendBundleDistributionCLM_real_iff
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    IsLocallyMemSobolevAt (s - m) p
        ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) x ↔
      IsLocallyMemSobolevAt s p v x := by
  rw [← BundleDistribution.isLocallyMemSobolevAt_oneTmulCLM_iff hp hp_top,
    ← extendBundleDistributionCLM_complexifyLinearMap_oneTmulCLM,
    hDe.isLocallyMemSobolevAt_extendBundleDistributionCLM_iff hD hp hp_top,
    BundleDistribution.isLocallyMemSobolevAt_oneTmulCLM_iff hp hp_top]

end Local

/-! ### The action on the spaces `H^{s,p}` -/

namespace SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section SigmaCompact

variable [SigmaCompactSpace M]

/-- **Real pseudodifferential operators cost their order in `H^{s,p}` regularity.** Let
`1 < p < ∞`. If the complexification of `D` is a classical pseudodifferential operator of order `m`
and `v` is `H^{s,p}`, then `D v` is `H^{t,p}` whenever `t + m ≤ s`. -/
theorem MemBesselPotential.extendBundleDistributionCLM_realSectionPseudodifferentialCLM
    {A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    {v : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V} (hv : A.MemBesselPotential s p v) :
    B.MemBesselPotential t p
      ((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM v) := by
  refine MemBesselPotential.of_le ?_ (le_sub_iff_add_le.2 h)
  rw [memBesselPotential_iff_forall_isLocallyMemSobolevAt _ hp hp_top] at hv ⊢
  exact fun x ↦
    (hv x).extendBundleDistributionCLM_realSectionPseudodifferentialCLM hD hp hp_top

variable
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

/-- The linear map underlying
`TauCeti.SquareChartPartition.besselPotentialRealSectionPseudodifferentialCLM`. -/
private def besselPotentialRealSectionPseudodifferentialₗ (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s) :
    A.besselPotentialSpace s p →ₗ[ℝ] B.besselPotentialSpace t p where
  toFun u := B.ofMemBesselPotential
    ((A.memBesselPotential_besselPotentialToDistribution
      u).extendBundleDistributionCLM_realSectionPseudodifferentialCLM B hp hp_top hD h)
  map_add' u v := B.besselPotentialToDistribution_injective (by simp)
  map_smul' c u := B.besselPotentialToDistribution_injective (by simp)

/-- **Real pseudodifferential operators on the spaces `H^{s,p}`.** For `1 < p < ∞`, a real operator
`D : Γ(V) → Γ(W)` whose complexification is a classical pseudodifferential operator of order `m`, as
a bounded operator `H^{s,p}(V) → H^{t,p}(W)`, for real orders with `t + m ≤ s`. It is the
restriction of the action of `D` on distributional sections
(`besselPotentialToDistribution_besselPotentialRealSectionPseudodifferentialCLM`), and agrees with
`D` on smooth sections
(`besselPotentialRealSectionPseudodifferentialCLM_besselPotentialOfContMDiffSection`). -/
def besselPotentialRealSectionPseudodifferentialCLM (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s) :
    A.besselPotentialSpace s p →L[ℝ] B.besselPotentialSpace t p where
  toLinearMap := A.besselPotentialRealSectionPseudodifferentialₗ B hp hp_top hD h
  -- Evaluation at each dual-density test is continuous on both spaces, so the graph is closed.
  cont := (A.besselPotentialRealSectionPseudodifferentialₗ B hp hp_top hD
      h).continuous_of_injective_comp_eq
    (f := fun u ↦ ⇑((realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM
      (A.besselPotentialToDistribution s p u)))
    (g := fun v ↦ ⇑(B.besselPotentialToDistribution t p v))
    (continuous_pi fun φ ↦ by
      simp only [ContinuousLinearMap.extendBundleDistributionCLM_apply]
      exact A.continuous_besselPotentialToDistribution_apply s p _)
    (continuous_pi (B.continuous_besselPotentialToDistribution_apply t p))
    (DFunLike.coe_injective.comp B.besselPotentialToDistribution_injective)
    fun u ↦ congrArg DFunLike.coe (B.besselPotentialToDistribution_ofMemBesselPotential _)

/-- The operator on the spaces `H^{s,p}` is the restriction of the action on distributional
sections. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialRealSectionPseudodifferentialCLM (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution t p
        (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h u) =
      (realSectionPseudodifferentialCLM D hD).extendBundleDistributionCLM
        (A.besselPotentialToDistribution s p u) :=
  B.besselPotentialToDistribution_ofMemBesselPotential _

/-- Applying a real pseudodifferential operator after lowering the order of the source. -/
@[simp]
theorem besselPotentialRealSectionPseudodifferentialCLM_besselPotentialInclusion (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ r)
    (hrs : r ≤ s) (u : A.besselPotentialSpace s p) :
    A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h
        (A.besselPotentialInclusion hrs u) =
      A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD (h.trans hrs) u :=
  B.besselPotentialToDistribution_injective (by simp)

/-- Lowering the order of the target after applying a real pseudodifferential operator. -/
@[simp]
theorem besselPotentialInclusion_besselPotentialRealSectionPseudodifferentialCLM (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (hrt : r ≤ t) (u : A.besselPotentialSpace s p) :
    B.besselPotentialInclusion hrt
        (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h u) =
      A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD (by linarith) u :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The actions of a real pseudodifferential operator on `H^{s,p}` and on `H^{s,q}`, for `q ≤ p`,
agree on `H^{s,p} ⊆ H^{s,q}`. -/
theorem besselPotentialRealSectionPseudodifferentialCLM_besselPotentialExponentInclusion {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p)
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (u : A.besselPotentialSpace s p) :
    A.besselPotentialRealSectionPseudodifferentialCLM B hq (ne_top_of_le_ne_top hp_top hqp) hD h
        (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      B.besselPotentialExponentInclusion t hq hp_top hqp
        (A.besselPotentialRealSectionPseudodifferentialCLM B (hq.trans_le hqp) hp_top hD h u) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- For a differential operator `D`, the operator on the spaces `H^{s,p}` is
`TauCeti.SquareChartPartition.besselPotentialDifferentialOperatorCLM`. The order bounds of `D` as a
pseudodifferential and as a differential operator are separate parameters. -/
theorem besselPotentialRealSectionPseudodifferentialCLM_eq_besselPotentialDifferentialOperatorCLM
    {k : ℕ} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDk : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ k)
    (h : t + m ≤ s) (hk : t + k ≤ s) :
    A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h =
      A.besselPotentialDifferentialOperatorCLM B hp hp_top hDk hk :=
  ContinuousLinearMap.ext fun u ↦ B.besselPotentialToDistribution_injective <| by
    simp [extendBundleDistributionCLM_realSectionPseudodifferentialCLM_eq_differentialOperatorCLM
      hD hDk]

/-! ### Compactness -/

/-- **Operators of lower order are compact.** Let `1 < p < ∞`. A real pseudodifferential operator of
order `m` is a compact operator `H^{s,p}(V) → H^{t,p}(W)` if `t + m < s`: it factors through the
inclusion `H^{s,p}(V) ⊆ H^{t + m,p}(V)`, which is compact by Rellich's theorem. -/
theorem isCompactOperator_besselPotentialRealSectionPseudodifferentialCLM (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m < s) :
    IsCompactOperator (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le) := by
  have hfac : A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h.le =
      A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD le_rfl ∘L
        A.besselPotentialInclusion h.le :=
    ContinuousLinearMap.ext fun u ↦ by simp
  rw [hfac]
  exact (A.isCompactOperator_besselPotentialInclusion hp hp_top h).clm_comp
    (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD le_rfl)

end SigmaCompact

/-! ### Smooth sections, composition and linearity -/

variable [CompactSpace M]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

/-- On smooth sections, the operator on the spaces `H^{s,p}` is the given operator. -/
@[simp]
theorem besselPotentialRealSectionPseudodifferentialCLM_besselPotentialOfContMDiffSection
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
    A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h
        (A.besselPotentialOfContMDiffSection s hp hp_top u) =
      B.besselPotentialOfContMDiffSection t hp hp_top (D u) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The identity acts on the spaces `H^{s,p}` as the inclusion `H^{s,p}(V) ⊆ H^{t,p}(V)`, whatever
nonnegative order is assigned to it. -/
theorem besselPotentialRealSectionPseudodifferentialCLM_id
    (hid : complexifyLinearMap (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] _) ∈
      sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s) (hts : t ≤ s) :
    A.besselPotentialRealSectionPseudodifferentialCLM A hp hp_top hid h =
      A.besselPotentialInclusion hts :=
  A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun u ↦ by simp

/-- **Composition.** On the spaces `H^{s,p}`, the composite of the operators of `R` and `D` is the
operator of `R ∘ D`. The order `m''` of the composite is a separate parameter, since `R ∘ D` may be
known to have another order than the sum of those of `R` and `D`. -/
theorem besselPotentialRealSectionPseudodifferentialCLM_comp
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
    B.besselPotentialRealSectionPseudodifferentialCLM C hp hp_top hR h₁ ∘L
        A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h₂ =
      A.besselPotentialRealSectionPseudodifferentialCLM C hp hp_top hRD h :=
  A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun u ↦ by simp

section Linearity

variable {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {m' m'' : ℝ}

/-- **Additivity in the operator.** On the spaces `H^{s,p}`, the operator of `D + D'` is the sum of
the operators of `D` and `D'`. The three orders are separate parameters, so that `D'` may be a
perturbation of lower order than `D`. -/
theorem besselPotentialRealSectionPseudodifferentialCLM_add
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D + D') ∈ sectionClassicalPseudodifferentialOperators m'')
    (h : t + m ≤ s) (h' : t + m' ≤ s) (h'' : t + m'' ≤ s) :
    A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hDD' h'' =
      A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h +
        A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD' h' :=
  A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun u ↦ by simp

/-- **Subtraction in the operator.** On the spaces `H^{s,p}`, the operator of `D - D'` is the
difference of the operators of `D` and `D'`. The three orders are separate parameters, since
`D - D'` may have lower order than `D` and `D'`. -/
theorem besselPotentialRealSectionPseudodifferentialCLM_sub
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hDD' : complexifyLinearMap (D - D') ∈ sectionClassicalPseudodifferentialOperators m'')
    (h : t + m ≤ s) (h' : t + m' ≤ s) (h'' : t + m'' ≤ s) :
    A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hDD' h'' =
      A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h -
        A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD' h' :=
  A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun u ↦ by simp

/-- **Homogeneity in the operator.** On the spaces `H^{s,p}`, the operator of `c D` is `c` times the
operator of `D`. The orders of `D` and `c D` are separate parameters. -/
theorem besselPotentialRealSectionPseudodifferentialCLM_smul (c : ℝ)
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hcD : complexifyLinearMap (c • D) ∈ sectionClassicalPseudodifferentialOperators m')
    (h : t + m ≤ s) (h' : t + m' ≤ s) :
    A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hcD h' =
      c • A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h :=
  A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun u ↦ by simp

/-- **Lower-order perturbations are compact.** Let `1 < p < ∞`. If the real pseudodifferential
operators `D` and `D'` differ by an operator of order `m''` and `t + m'' < s`, then their actions
`H^{s,p}(V) → H^{t,p}(W)` differ by a compact operator. The orders of `D` and `D'` only enter
through the existence of these actions. -/
theorem isCompactOperator_besselPotentialRealSectionPseudodifferentialCLM_sub
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hD' : complexifyLinearMap D' ∈ sectionClassicalPseudodifferentialOperators m')
    (hsub : complexifyLinearMap (D' - D) ∈ sectionClassicalPseudodifferentialOperators m'')
    (h : t + m ≤ s) (h' : t + m' ≤ s) (h'' : t + m'' < s) :
    IsCompactOperator (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD' h' -
      A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h) := by
  rw [← A.besselPotentialRealSectionPseudodifferentialCLM_sub B hp hp_top hD' hD hsub h' h h''.le]
  exact A.isCompactOperator_besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hsub h''

end Linearity

end SquareChartPartition

end TauCeti

/-! ### Formal adjoints -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti.SquareChartPartition

-- A smooth Riemannian metric on `M` is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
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
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {m s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Formal adjoints on the spaces `H^{s,p}`.** Let `D` be a real operator whose complexification
is a classical pseudodifferential operator, and let `D'` be a formal adjoint of `D` for the
Riemannian volume. Then `∫ ⟪w, D u⟫ dV = ∫ ⟪D' w, u⟫ dV` for every `u ∈ H^{s,p}(V)` and every smooth
section `w` of `W`, for the extensions of the `L²` pairings to `H^{t,p}(W)` and `H^{s,p}(V)`. -/
theorem besselPotentialMetricPairing_besselPotentialRealSectionPseudodifferentialCLM
    (gV : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
    (hgV : ∀ x (v w : V x), gV.inner x v w = ⟪v, w⟫)
    (gW : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W)
    (hgW : ∀ x (v w : W x), gW.inner x v w = ⟪v, w⟫)
    (hDD' : D.IsFormalAdjoint D' (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m) (h : t + m ≤ s)
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯) (u : A.besselPotentialSpace s p) :
    B.besselPotentialMetricPairing t p gW w
        (A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h u) =
      A.besselPotentialMetricPairing s p gV (D' w) u := by
  suffices B.besselPotentialMetricPairing t p gW w ∘L
      A.besselPotentialRealSectionPseudodifferentialCLM B hp hp_top hD h =
        A.besselPotentialMetricPairing s p gV (D' w) from congr($this u)
  refine A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply,
    besselPotentialRealSectionPseudodifferentialCLM_besselPotentialOfContMDiffSection,
    besselPotentialMetricPairing_besselPotentialOfContMDiffSection, hgV, hgW]
  exact (hDD'.symm.integral_inner_eq (s := w) (t := v) (.inr v.isClosed_tsupport.isCompact)).symm

end TauCeti.SquareChartPartition
