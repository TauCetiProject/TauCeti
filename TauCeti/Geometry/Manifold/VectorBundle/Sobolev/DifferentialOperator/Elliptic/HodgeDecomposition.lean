/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.BesselPotential
public import TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition
import TauCeti.Analysis.Normed.Operator.ClosedRange.Complement
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# The Hodge decomposition of `H^{s,p}` for elliptic complexes

Let `V`, `W` and `U` be real vector bundles over a compact manifold `M`, and let `1 < p < ∞`. A
differential operator `D : Γ(V) → Γ(W)` of order at most `m` acts as a bounded operator
`H^{s+m,p}(V) → H^{s,p}(W)` of Bessel-potential spaces. An elliptic operator has closed range there,
but the differentials of an elliptic complex, such as the exterior derivative, need not be elliptic.
This file shows that they still have closed complemented ranges.

There are two forms of the result. If `D' ∘ D` is elliptic for a formal adjoint `D'` of `D`, then
`H^{s,p}(W) = D H^{r,p}(V) ⊕ ker D'`. More generally, for operators `P : Γ(V) → Γ(W)` and
`Q : Γ(W) → Γ(U)` with `Q ∘ P = 0` and formal adjoints `P'` and `Q'` whose Laplacian
`Δ = P P' + Q' Q` is elliptic, every `H^{s,p}(W)` is the direct sum of the range of `P`, the
finite-dimensional space of smooth harmonic sections, and the range of `Q'`. Hence the cohomology of
the complex is the same for `H^{s,p}` as for smooth sections.

The second form is stated for a Hodge complex `LinearMap.IsHodgeComplex P Q P' Q'`, a purely
algebraic condition on the operators on smooth sections, which holds for formal adjoints
(`TauCeti.IsSectionElliptic.isHodgeComplex`). No metric on the bundles enters the theorems
about Hodge complexes.

The proofs combine two facts. An inclusion between ranges of operators on smooth sections extends to
`H^{s,p}` when the larger range is that of an elliptic operator, because smooth sections are dense
and elliptic operators have closed range. And an algebraic splitting of a Banach space into the
range of a bounded operator and the kernel of another is automatically topological
(`ContinuousLinearMap.isTopCompl_range_ker_of_isCompl`).

## Main definitions

The declarations below are in the namespace `TauCeti.IsSectionElliptic`.

* `besselPotentialCohomologyEquiv`: the cohomology of an elliptic complex
  on smooth sections is its cohomology on `H^{s,p}`.

## Main results

* `ker_besselPotentialDifferentialOperatorCLM_of_comp`: the kernel of `D`
  on `H^{s,p}` is smooth if `D' ∘ D` is elliptic.
* `isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isFormalAdjoint`:
  the splitting `H^{s,p}(W) = D H^{r,p}(V) ⊕ ker D'` for a formal adjoint `D'` with `D' ∘ D`
  elliptic.
* `isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex`:
  the splitting `H^{s,p}(W) = P H^{r,p}(V) ⊕ ker P'` for an elliptic complex.
* `isTopCompl_range_sup_map_ker_inf_ker_range_besselPotentialDifferentialOperatorCLM`:
  the Hodge decomposition of `H^{s,p}(W)`.
* `ker_inf_ker_besselPotentialDifferentialOperatorCLM`: harmonic elements
  of `H^{s,p}(W)` are smooth.
* `finiteDimensional_ker_quotient_range_besselPotentialDifferentialOperatorCLM`:
  the cohomology on `H^{s,p}` is finite-dimensional.
* `isHodgeComplex`: an elliptic complex with formal adjoints is a Hodge
  complex.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, §7.
* R. O. Wells, *Differential Analysis on Complex Manifolds*, Chapter IV, §5.
* M. E. Taylor, *Partial Differential Equations I*, Chapter 5, and *III*, Chapter 13.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti

namespace SquareChartPartition

/-! ### Quotients of subspaces of `H^{s,p}`

The space `H^{s,p}` is a subspace of a product of function spaces, and instance search does not find
the quotient of a subspace of a subspace of a product. The instances below spell it out. -/

section Subquotient

variable {κ : Type*} [Fintype κ] {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  [CompactSpace M] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The quotients of a subspace of `H^{s,p}` by its subspaces. -/
instance instHasQuotientBesselPotentialSubspace (K : Submodule ℝ (B.besselPotentialSpace s p)) :
    HasQuotient K (Submodule ℝ K) :=
  Submodule.hasQuotient (R := ℝ) (M := K)

/-- The additive group structure on a quotient of a subspace of `H^{s,p}`. -/
instance instAddCommGroupBesselPotentialSubquotient
    (K : Submodule ℝ (B.besselPotentialSpace s p)) (T : Submodule ℝ K) : AddCommGroup (K ⧸ T) :=
  Submodule.Quotient.addCommGroup (R := ℝ) (M := K) T

/-- The real vector space structure on a quotient of a subspace of `H^{s,p}`. -/
instance instModuleBesselPotentialSubquotient
    (K : Submodule ℝ (B.besselPotentialSpace s p)) (T : Submodule ℝ K) : Module ℝ (K ⧸ T) :=
  Submodule.Quotient.module (R := ℝ) (M := K) T

end Subquotient

end SquareChartPartition

namespace IsSectionElliptic

/-! ### Kernels and ranges -/

section Regularity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {m m' k : ℕ} {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **Smoothness of the kernel when `D' ∘ D` is elliptic.** Let `1 < p < ∞`. If `D' ∘ D` is elliptic
for some differential operator `D'`, then the solutions of `D u = 0` in any space `H^{s,p}` are the
smooth ones, although `D` need not be elliptic. -/
theorem ker_besselPotentialDifferentialOperatorCLM_of_comp
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ m')
    {hL : D' ∘ₗ D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k}
    (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : t + m ≤ s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h).ker =
      (LinearMap.ker D).map (A.besselPotentialOfContMDiffSection s hp hp_top) := by
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · -- `D' D u = 0` as a distributional section, so `u` is smooth.
    have hT := congrArg (B.besselPotentialToDistribution t p) hu
    rw [SquareChartPartition.besselPotentialToDistribution_besselPotentialDifferentialOperatorCLM,
      map_zero] at hT
    obtain ⟨v, hv, -⟩ := hLe.exists_eq_ofSection_of_differentialOperatorCLM_eq_ofSection (f := 0)
      (T := A.besselPotentialToDistribution s p u) (by
        rw [← BundleDistribution.differentialOperatorCLM_comp hD' hD hL,
          ContinuousLinearMap.comp_apply, hT, map_zero]
        exact BundleDistribution.ofSection_zero.symm)
    obtain rfl : A.besselPotentialOfContMDiffSection s hp hp_top v = u :=
      A.besselPotentialToDistribution_injective (by simp [hv])
    exact ⟨v, B.besselPotentialOfContMDiffSection_injective t hp hp_top (by simpa using hu), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    simp [hv]

/-- **Ranges contained in an elliptic range.** Let `1 < p < ∞`, let `D` be elliptic of order at most
`m` and let `R` be a differential operator of order at most `k` into the same bundle. If the range
of `R` on smooth sections is contained in that of `D`, then `R` maps `H^{q,p}` into the range of
`D : H^{t + m,p} → H^{t,p}`, for `t + k ≤ q`. The range of `D` is closed, and smooth sections are
dense. -/
theorem range_besselPotentialDifferentialOperatorCLM_le_of_range_le
    {hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m}
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : t + m = s) {ι' G' : Type*} [Fintype ι'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [FiniteDimensional ℝ G'] {U : M → Type*} [TopologicalSpace (TotalSpace G' U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle G' U] [VectorBundle ℝ G' U] [ContMDiffVectorBundle ∞ G' U I₀]
    (C : SquareChartPartition ι' I₀ (G' →L[ℝ] ℝ) (fun x ↦ U x →L[ℝ] DensityBundle I₀ M x))
    {R : Cₛ^∞⟮I₀; G', U⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯}
    (hR : R ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G', U⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hRD : LinearMap.range R ≤ LinearMap.range D) {q : ℝ} (hk : t + k ≤ q) :
    (C.besselPotentialDifferentialOperatorCLM B hp hp_top hR hk).range ≤
      (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).range := by
  rintro _ ⟨w, rfl⟩
  refine (C.denseRange_besselPotentialOfContMDiffSection q hp hp_top).induction_on
    (p := fun w ↦ C.besselPotentialDifferentialOperatorCLM B hp hp_top hR hk w ∈
      (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD h.le).range) w
    ((hDe.isClosed_range_besselPotentialDifferentialOperatorCLM A B hp hp_top h).preimage
      (C.besselPotentialDifferentialOperatorCLM B hp hp_top hR hk).continuous) fun f ↦ ?_
  obtain ⟨v, hv⟩ := hRD ⟨f, rfl⟩
  exact ⟨A.besselPotentialOfContMDiffSection s hp hp_top v, by simp [hv]⟩

end Regularity

/-! ### Splittings by operators `D` with `D' ∘ D` elliptic -/

section Splitting

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  {m m' k : ℕ} {r s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The splitting `H^{s,p}(W) = D H^{r,p}(V) ⊕ ker D'`.** Let `1 < p < ∞`, and let
`D : Γ(V) → Γ(W)` and `D' : Γ(W) → Γ(V)` be differential operators such that `D' ∘ D` is elliptic of
order at most `k` and formally self-adjoint. If the range of `D` meets the kernel of `D'` trivially
and the range of `D'` meets the kernel of `D` trivially, on smooth sections, then `H^{s,p}(W)` is
the topological direct sum of the range of `D` on `H^{r,p}(V)` and the kernel of
`D' : H^{s,p}(W) → H^{t,p}(V)`, for `r = t + k`. The disjointness hypotheses hold when `D'` is a
formal adjoint of `D`, see
`isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isFormalAdjoint`. -/
theorem isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_disjoint
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I₀]
    (A : SquareChartPartition ι I₀ (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I₀ M x))
    (B : SquareChartPartition κ I₀ (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I₀ M x))
    {D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯} {D' : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ m')
    {hL : D' ∘ₗ D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hLL : (D' ∘ₗ D).IsFormalAdjoint (D' ∘ₗ D) μ)
    (hDk : Disjoint (LinearMap.range D) (LinearMap.ker D'))
    (hD'k : Disjoint (LinearMap.range D') (LinearMap.ker D)) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + m ≤ r) (ht : t + m' ≤ s) (h : t + k = r) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD hr).range.IsTopCompl
      (B.besselPotentialDifferentialOperatorCLM A hp hp_top hD' ht).ker := by
  have hcomp : (B.besselPotentialDifferentialOperatorCLM A hp hp_top hD' ht).toLinearMap ∘ₗ
      (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD hr).toLinearMap =
        (A.besselPotentialDifferentialOperatorCLM A hp hp_top hL h.le).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap
      (A.besselPotentialDifferentialOperatorCLM_comp B A hp hp_top hD' hD hL ht hr h.le)
  refine ContinuousLinearMap.isTopCompl_range_ker_of_isCompl
    (LinearMap.isCompl_range_ker_of_range_le_range_comp ?_ ?_)
  · -- If `D' D u = 0`, then `u` is smooth, so `D u = 0`.
    rw [Submodule.disjoint_def]
    rintro _ ⟨u, rfl⟩ hu
    have hu' : u ∈ (A.besselPotentialDifferentialOperatorCLM A hp hp_top hL h.le).ker :=
      hcomp ▸ hu
    rw [hLe.ker_besselPotentialDifferentialOperatorCLM A A hp hp_top h.le,
      LinearMap.ker_comp_eq_ker_of_disjoint hDk] at hu'
    obtain ⟨v, hv, rfl⟩ := hu'
    simp [LinearMap.mem_ker.1 hv]
  · -- The inclusion `D' H^{s,p}(W) ⊆ D' D H^{r,p}(V)` holds since it does for smooth sections.
    rw [hcomp]
    exact hLe.range_besselPotentialDifferentialOperatorCLM_le_of_range_le A A hp hp_top h B hD'
      (LinearMap.range_le_range_comp_of_codisjoint
        (isCompl_range_ker_of_isFormalAdjoint hμ hL hLe hLL).codisjoint hDk hD'k) ht

/-- **The splitting `H^{s,p}(W) = D H^{r,p}(V) ⊕ ker D'` for formal adjoints.** Let `1 < p < ∞`, let
`D : Γ(V) → Γ(W)` be a differential operator between bundles with Riemannian metrics over a compact
manifold and `D'` a formal adjoint of `D`, such that `D' ∘ D` is elliptic of order at most `k`. Then
`H^{s,p}(W)` is the topological direct sum of the range of `D` on `H^{r,p}(V)` and the kernel of
`D' : H^{s,p}(W) → H^{t,p}(V)`, for `r = t + k`. The operator `D` itself need not be elliptic. -/
theorem isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isFormalAdjoint
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W]
    [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I₀] [IsContinuousRiemannianBundle G W]
    (A : SquareChartPartition ι I₀ (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I₀ M x))
    (B : SquareChartPartition κ I₀ (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I₀ M x))
    {D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯} {D' : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ m')
    {hL : D' ∘ₗ D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hDD' : D.IsFormalAdjoint D' μ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + m ≤ r)
    (ht : t + m' ≤ s) (h : t + k = r) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hD hr).range.IsTopCompl
      (B.besselPotentialDifferentialOperatorCLM A hp hp_top hD' ht).ker := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  have hDs := tsupport_differentialOperators_section_apply_subset hD
  exact hLe.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_disjoint A B hD hD' hμ
    (hDD'.symm.comp hDD' hDs hDs) hDD'.disjoint_range_ker hDD'.symm.disjoint_range_ker hp hp_top
    hr ht h

end Splitting

/-! ### Elliptic complexes -/

section Complex

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {U : M → Type*} [TopologicalSpace (TotalSpace L U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle L U] [VectorBundle ℝ L U] [ContMDiffVectorBundle ∞ L U 𝓘(ℝ, CoordinateSpace n)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (L →L[ℝ] ℝ)
    (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {a a' b b' k : ℕ} {q q' r s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

section Splitting

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Z}
  {Q' : Z →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {hΔ : P ∘ₗ P' + Q' ∘ₗ Q ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ k}

/-- **The splitting `H^{s,p}(W) = P H^{r,p}(V) ⊕ ker P'` by an elliptic complex.** Let `1 < p < ∞`,
and let `P : Γ(V) → Γ(W)` and `P' : Γ(W) → Γ(V)` be differential operators of orders at most `a` and
`a'` that are part of a Hodge complex whose Laplacian `Δ = P P' + Q' Q` is an elliptic differential
operator of order at most `k`. Then `H^{s,p}(W)` is the topological direct sum of the range of `P`
on `H^{r,p}(V)` and the kernel of `P' : H^{s,p}(W) → H^{t,p}(V)`, for `s + a ≤ r ≤ s + k - a'`.
Neither `Q` nor `Q'` has to be a differential operator, so the theorem also applies at the ends of a
complex, where they vanish. -/
theorem isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ a)
    (hP' : P' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ a')
    (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hH : P.IsHodgeComplex Q P' Q') (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + a ≤ r) (hrk : r + a' ≤ s + k) (ht : t + a' ≤ s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hr).range.IsTopCompl
      (B.besselPotentialDifferentialOperatorCLM A hp hp_top hP' ht).ker := by
  set T := A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hr
  set T' := B.besselPotentialDifferentialOperatorCLM A hp hp_top hP' ht
  -- `H^{s,p}(W) = Δ H^{s + k,p}(W) ⊕ ℋ` for the space `ℋ` of smooth harmonic sections.
  have hc := hΔe.isCompl_range_besselPotentialDifferentialOperatorCLM_map B B hp hp_top
    (rfl : s + k = s + k) hH.isCompl_range_ker_inf_ker
  have hT : T.range ≤ (B.besselPotentialDifferentialOperatorCLM B hp hp_top hΔ le_rfl).range :=
    hΔe.range_besselPotentialDifferentialOperatorCLM_le_of_range_le B B hp hp_top rfl A hP
      hH.range_le_range_comp_add_comp hr
  have hQP (u) : Q (P u) = 0 := LinearMap.congr_fun hH.comp_eq_zero u
  have hPQ (w) : P' (Q' w) = 0 := LinearMap.congr_fun hH.adjoint_comp_eq_zero w
  refine ContinuousLinearMap.isTopCompl_range_ker_of_isCompl ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨u, rfl⟩ hu
    -- `Δ P u = P P' P u = 0` in a space of low enough order, so `P u` is harmonic.
    set σ : ℝ := min (s - k) (t - a)
    have hσs : σ + k ≤ s := le_sub_iff_add_le.1 (min_le_left _ _)
    have hσt : σ + a ≤ t := le_sub_iff_add_le.1 (min_le_right _ _)
    have hΔP : (B.besselPotentialDifferentialOperatorCLM B hp hp_top hΔ hσs).comp T =
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hσt).comp (T'.comp T) :=
      A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun v ↦ by
        simp [T, T', hQP]
    have hmem : T u ∈ (B.besselPotentialDifferentialOperatorCLM B hp hp_top hΔ hσs).ker := by
      have h := DFunLike.congr_fun hΔP u
      simp only [ContinuousLinearMap.comp_apply] at h
      exact h.trans ((congrArg _ hu).trans (map_zero _))
    rw [hΔe.ker_besselPotentialDifferentialOperatorCLM B B hp hp_top hσs, hH.ker_comp_add_comp]
      at hmem
    exact Submodule.disjoint_def.1 hc.disjoint _ (hT ⟨u, rfl⟩) hmem
  · -- `Δ w - P P' w` is killed by `P'`, and so are the harmonic sections.
    rw [codisjoint_iff, eq_top_iff, ← hc.sup_eq_top]
    refine sup_le ?_ (le_sup_of_le_right ?_)
    · rintro _ ⟨w, rfl⟩
      set S := B.besselPotentialDifferentialOperatorCLM A hp hp_top hP' hrk
      have hP'Δ : T'.comp (B.besselPotentialDifferentialOperatorCLM B hp hp_top hΔ le_rfl) =
          T'.comp (T.comp S) :=
        B.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun v ↦ by
          simp [T, T', S, hPQ]
      refine Submodule.mem_sup.2 ⟨T (S w), ⟨_, rfl⟩, _, ?_, add_sub_cancel (T (S w)) _⟩
      have h := DFunLike.congr_fun hP'Δ w
      simp only [ContinuousLinearMap.comp_apply] at h
      exact (map_sub T' _ _).trans (sub_eq_zero.2 h)
    · rintro _ ⟨v, hv, rfl⟩
      simp [T', LinearMap.mem_ker.1 hv.1]

/-- In an elliptic complex, **a harmonic section in the range of `P` on `H^{r,p}(V)` vanishes**. -/
theorem disjoint_range_besselPotentialDifferentialOperatorCLM_map_ker_inf_ker
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ a)
    (hP' : P' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ a')
    (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hH : P.IsHodgeComplex Q P' Q') (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + a ≤ r) (hrk : r + a' ≤ s + k) :
    Disjoint (A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hr).range
      ((LinearMap.ker P' ⊓ LinearMap.ker Q).map
        (B.besselPotentialOfContMDiffSection s hp hp_top)) := by
  have ht : s - a' + a' ≤ s := (sub_add_cancel _ _).le
  refine (hΔe.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex A B
    hP hP' hH hp hp_top hr hrk ht).isCompl.disjoint.mono_right ?_
  rintro _ ⟨v, hv, rfl⟩
  simp [LinearMap.mem_ker.1 hv.1]

end Splitting

variable {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); L, U⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); L, U⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {hΔ : P ∘ₗ P' + Q' ∘ₗ Q ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ k}

/-- **Harmonic elements of `H^{s,p}` are smooth**: if the Laplacian `P P' + Q' Q` is elliptic, then
the elements of `H^{s,p}(W)` killed by `P'` and `Q` are the smooth sections killed by both. -/
theorem ker_inf_ker_besselPotentialDifferentialOperatorCLM
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ a)
    (hP' : P' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ a')
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; L, U⟯ b)
    (hQ' : Q' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; L, U⟯ Cₛ^∞⟮I₀; G, W⟯ b')
    (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (ht : t + a' ≤ s)
    (hq : q + b ≤ s) :
    (B.besselPotentialDifferentialOperatorCLM A hp hp_top hP' ht).ker ⊓
        (B.besselPotentialDifferentialOperatorCLM C hp hp_top hQ hq).ker =
      (LinearMap.ker P' ⊓ LinearMap.ker Q).map (B.besselPotentialOfContMDiffSection s hp hp_top) :=
    by
  refine le_antisymm ?_ ?_
  · rintro u ⟨hu', hu⟩
    -- `Δ u = P P' u + Q' Q u = 0` in a space of low enough order, so `u` is smooth.
    set σ : ℝ := min (s - k) (min (t - a) (q - b'))
    have hσs : σ + k ≤ s := le_sub_iff_add_le.1 (min_le_left _ _)
    have hσt : σ + a ≤ t :=
      le_sub_iff_add_le.1 ((min_le_right _ _).trans (min_le_left _ _))
    have hσq : σ + b' ≤ q :=
      le_sub_iff_add_le.1 ((min_le_right _ _).trans (min_le_right _ _))
    have hΔ' : B.besselPotentialDifferentialOperatorCLM B hp hp_top hΔ hσs =
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hσt).comp
            (B.besselPotentialDifferentialOperatorCLM A hp hp_top hP' ht) +
          (C.besselPotentialDifferentialOperatorCLM B hp hp_top hQ' hσq).comp
            (B.besselPotentialDifferentialOperatorCLM C hp hp_top hQ hq) :=
      B.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun v ↦ by simp
    have hmem : u ∈ (B.besselPotentialDifferentialOperatorCLM B hp hp_top hΔ hσs).ker := by
      have hu₀ := LinearMap.mem_ker.1 hu
      have hu₀' := LinearMap.mem_ker.1 hu'
      rw [ContinuousLinearMap.coe_coe] at hu₀ hu₀'
      simp [hΔ', hu₀, hu₀']
    rw [hΔe.ker_besselPotentialDifferentialOperatorCLM B B hp hp_top hσs] at hmem
    obtain ⟨v, -, rfl⟩ := hmem
    exact ⟨v, ⟨A.besselPotentialOfContMDiffSection_injective t hp hp_top (by simpa using hu'),
      C.besselPotentialOfContMDiffSection_injective q hp hp_top (by simpa using hu)⟩, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    simp [LinearMap.mem_ker.1 hv.1, LinearMap.mem_ker.1 hv.2]

/-- **Closed elements of `H^{s,p}` are exact up to smooth harmonic ones**: in an elliptic complex
the kernel of `Q` on `H^{s,p}(W)` is the sum of the range of `P` on `H^{r,p}(V)` and the space of
smooth harmonic sections. The sum is direct, by
`disjoint_range_besselPotentialDifferentialOperatorCLM_map_ker_inf_ker`. -/
theorem ker_besselPotentialDifferentialOperatorCLM_eq_range_sup
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ a)
    (hP' : P' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ a')
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; L, U⟯ b)
    (hQ' : Q' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; L, U⟯ Cₛ^∞⟮I₀; G, W⟯ b')
    (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hH : P.IsHodgeComplex Q P' Q') (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + a ≤ r) (hrk : r + a' ≤ s + k) (hq : q + b ≤ s) :
    (B.besselPotentialDifferentialOperatorCLM C hp hp_top hQ hq).ker =
      (A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hr).range ⊔
        (LinearMap.ker P' ⊓ LinearMap.ker Q).map
          (B.besselPotentialOfContMDiffSection s hp hp_top) := by
  have ht : s - a' + a' ≤ s := (sub_add_cancel _ _).le
  have hc := (hΔe.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex A B
    hP hP' hH hp hp_top hr hrk ht).isCompl
  have hQP (v) : Q (P v) = 0 := LinearMap.congr_fun hH.comp_eq_zero v
  have hle : (A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hr).range ≤
      (B.besselPotentialDifferentialOperatorCLM C hp hp_top hQ hq).ker := by
    refine LinearMap.range_le_ker_iff.2 (congrArg ContinuousLinearMap.toLinearMap (?_ :
      (B.besselPotentialDifferentialOperatorCLM C hp hp_top hQ hq).comp
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hr) = 0))
    exact A.clm_ext_of_forall_besselPotentialOfContMDiffSection hp hp_top fun v ↦ by simp [hQP]
  -- The modular law, for `range P ≤ ker Q` and `H^{s,p}(W) = range P ⊕ ker P'`.
  rw [← hΔe.ker_inf_ker_besselPotentialDifferentialOperatorCLM A B C hP hP' hQ hQ' hp hp_top ht hq,
    ← sup_inf_assoc_of_le _ hle, hc.sup_eq_top, top_inf_eq]

/-- **The Hodge decomposition of `H^{s,p}`** for an elliptic complex `Γ(V) → Γ(W) → Γ(U)` with
differentials `P` and `Q`: for `1 < p < ∞`,
`H^{s,p}(W) = (P H^{r,p}(V) ⊕ ℋ) ⊕ Q' H^{q',p}(U)`, where `ℋ` is the space of smooth harmonic
sections and the outer sum is a topological direct sum. The inner sum is direct by
`disjoint_range_besselPotentialDifferentialOperatorCLM_map_ker_inf_ker`. -/
theorem isTopCompl_range_sup_map_ker_inf_ker_range_besselPotentialDifferentialOperatorCLM
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ a)
    (hP' : P' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ a')
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; L, U⟯ b)
    (hQ' : Q' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; L, U⟯ Cₛ^∞⟮I₀; G, W⟯ b')
    (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hH : P.IsHodgeComplex Q P' Q') (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + a ≤ r) (hrk : r + a' ≤ s + k) (hq' : s + b' ≤ q')
    (hqk : q' + b ≤ s + k) :
    ((A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hr).range ⊔
        (LinearMap.ker P' ⊓ LinearMap.ker Q).map
          (B.besselPotentialOfContMDiffSection s hp hp_top)).IsTopCompl
      (C.besselPotentialDifferentialOperatorCLM B hp hp_top hQ' hq').range := by
  have hq : s - b + b ≤ s := (sub_add_cancel _ _).le
  have hΔ' : Q' ∘ₗ Q + P ∘ₗ P' ∈
      differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; G, W⟯ k :=
    add_comm (P ∘ₗ P') (Q' ∘ₗ Q) ▸ hΔ
  have hΔe' : IsSectionElliptic ⟨_, hΔ'⟩ := by
    convert hΔe using 2
    exact add_comm _ _
  rw [← hΔe.ker_besselPotentialDifferentialOperatorCLM_eq_range_sup A B C hP hP' hQ hQ' hH hp hp_top
    hr hrk hq]
  exact (hΔe'.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex C B
    hQ' hQ hH.symm hp hp_top hq' hqk hq).symm

/-- **The cohomology of an elliptic complex does not depend on the Sobolev class**: for
`1 < p < ∞` the inclusion of the smooth sections into `H^{s,p}(W)` induces an isomorphism from the
cohomology `ker Q ⧸ range P` of the complex of smooth sections onto the kernel of `Q` on
`H^{s,p}(W)` modulo the range of `P` on `H^{r,p}(V)`. -/
def besselPotentialCohomologyEquiv
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ a)
    (hP' : P' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ a')
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; L, U⟯ b)
    (hQ' : Q' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; L, U⟯ Cₛ^∞⟮I₀; G, W⟯ b')
    (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hH : P.IsHodgeComplex Q P' Q') (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + a ≤ r) (hrk : r + a' ≤ s + k) (hq : q + b ≤ s) :
    (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) ≃ₗ[ℝ]
      ((B.besselPotentialDifferentialOperatorCLM C hp hp_top hQ hq).ker ⧸
        (A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hr).range.comap
          (B.besselPotentialDifferentialOperatorCLM C hp hp_top hQ hq).ker.subtype) :=
  LinearMap.kerQuotientRangeEquivOfMap
    (i₁ := A.besselPotentialOfContMDiffSection r hp hp_top)
    (i₂ := B.besselPotentialOfContMDiffSection s hp hp_top)
    (i₃ := C.besselPotentialOfContMDiffSection q hp hp_top)
    (LinearMap.ext fun v ↦ by simp) (LinearMap.ext fun v ↦ by simp)
    (B.besselPotentialOfContMDiffSection_injective s hp hp_top) hH.ker_eq_range_sup_ker_inf_ker
    (hΔe.ker_besselPotentialDifferentialOperatorCLM_eq_range_sup A B C hP hP' hQ hQ' hH hp hp_top
      hr hrk hq)
    (hΔe.disjoint_range_besselPotentialDifferentialOperatorCLM_map_ker_inf_ker A B hP hP' hH hp
      hp_top hr hrk)

/-- The isomorphism `TauCeti.IsSectionElliptic.besselPotentialCohomologyEquiv` sends the class of
a smooth section to the class of the same section in `H^{s,p}(W)`. -/
@[simp]
theorem besselPotentialCohomologyEquiv_mk
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ a)
    (hP' : P' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ a')
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; L, U⟯ b)
    (hQ' : Q' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; L, U⟯ Cₛ^∞⟮I₀; G, W⟯ b')
    (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hH : P.IsHodgeComplex Q P' Q') (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + a ≤ r) (hrk : r + a' ≤ s + k) (hq : q + b ≤ s)
    (f : LinearMap.ker Q) :
    hΔe.besselPotentialCohomologyEquiv A B C hP hP' hQ hQ' hH hp hp_top hr hrk hq
        (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨B.besselPotentialOfContMDiffSection s hp hp_top f,
        by simp [LinearMap.mem_ker.1 f.property]⟩ :=
  LinearMap.kerQuotientRangeEquivOfMap_mk _ _ _ _ _ _ _ _

/-- **The cohomology of an elliptic complex on `H^{s,p}` is finite-dimensional.** -/
theorem finiteDimensional_ker_quotient_range_besselPotentialDifferentialOperatorCLM
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ a)
    (hP' : P' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; F, V⟯ a')
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; L, U⟯ b)
    (hQ' : Q' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; L, U⟯ Cₛ^∞⟮I₀; G, W⟯ b')
    (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hH : P.IsHodgeComplex Q P' Q') (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + a ≤ r) (hrk : r + a' ≤ s + k) (hq : q + b ≤ s) :
    FiniteDimensional ℝ ((B.besselPotentialDifferentialOperatorCLM C hp hp_top hQ hq).ker ⧸
      (A.besselPotentialDifferentialOperatorCLM B hp hp_top hP hr).range.comap
        (B.besselPotentialDifferentialOperatorCLM C hp hp_top hQ hq).ker.subtype) := by
  have := finiteDimensional_ker hΔ hΔe
  rw [hH.ker_comp_add_comp] at this
  exact ((LinearMap.kerQuotientRangeEquivOfCodisjoint hH.codisjoint_range_ker_inf_ker
    hH.disjoint_range_ker_left hH.disjoint_range_adjoint_ker_right hH.comp_eq_zero).symm.trans
      (hΔe.besselPotentialCohomologyEquiv A B C hP hP' hQ hQ' hH hp hp_top hr hrk
        hq)).finiteDimensional

end Complex

/-! ### Formal adjoints -/

section FormalAdjoint

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ G W]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {U : M → Type*} [TopologicalSpace (TotalSpace L U)] [∀ x, NormedAddCommGroup (U x)]
  [∀ x, InnerProductSpace ℝ (U x)] [FiberBundle L U] [VectorBundle ℝ L U]
  [IsContinuousRiemannianBundle L U]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); L, U⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); L, U⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {k : ℕ}

/-- **Elliptic complexes are Hodge complexes.** Let `P : Γ(V) → Γ(W)` and `Q : Γ(W) → Γ(U)` be
operators with `Q ∘ P = 0` between the smooth sections of bundles with Riemannian metrics over a
compact manifold, with formal adjoints `P'` and `Q'` for a smooth positive density. If the Laplacian
`P P' + Q' Q` is an elliptic differential operator, then `P`, `Q`, `P'` and `Q'` form a Hodge
complex, so the results of this file apply to it. -/
theorem isHodgeComplex (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hΔ : P ∘ₗ P' + Q' ∘ₗ Q ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ k)
    (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hPP' : P.IsFormalAdjoint P' μ)
    (hQQ' : Q.IsFormalAdjoint Q' μ) (hQP : Q ∘ₗ P = 0) : P.IsHodgeComplex Q P' Q' := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := G) (V := W)
  refine ⟨hQP, ?_, hPP'.disjoint_range_ker, hPP'.symm.disjoint_range_ker, hQQ'.disjoint_range_ker,
    hQQ'.symm.disjoint_range_ker,
    (isCompl_range_comp_add_comp_ker_inf_ker hμ hΔ hΔe hPP' hQQ').codisjoint⟩
  -- `P' Q'` is a formal adjoint of `Q P = 0`.
  have h0 : (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); L, U⟯).IsFormalAdjoint (P' ∘ₗ Q') μ := by
    rw [← hQP, LinearMap.isFormalAdjoint_iff]
    intro u w _
    simp only [LinearMap.comp_apply]
    rw [hQQ'.integral_inner_eq (.inr w.isClosed_tsupport.isCompact),
      hPP'.integral_inner_eq (.inl u.isClosed_tsupport.isCompact)]
  exact h0.unique .zero

end FormalAdjoint

end IsSectionElliptic

end TauCeti
