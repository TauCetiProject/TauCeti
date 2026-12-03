/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing.Complement
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich

/-!
# The kernel projection of an elliptic operator between bundles on `W^{k,p}`

Let `M` be a compact manifold modelled on `ℝⁿ`, `ν` a positive continuous density measure on `M`
(`TauCeti.IsPositiveDensityMeasure`), such as a Riemannian volume, and `E` a smooth complex vector
bundle with finite-dimensional model fibre whose fibres carry real inner products forming a smooth
Riemannian metric. Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m` (`TauCeti.IsSectionClassicalElliptic`); its smooth kernel `ker P` is finite-dimensional
(`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker`).

Read through a finite bundle atlas `A` of `E`, the Sobolev space `W^{k,p}(E)` of sections
(`TauCeti.SobolevSection A μ p k`), for every order `k` and `1 ≤ p ≤ ∞`, contains the smooth
sections, and its elements pair with smooth sections `v` through the `L²` pairing
`⟨v, w⟩ = ∫ ⟪v x, s x⟫ dν`, `s` a section representing `w`
(`TauCeti.SobolevSection.integralInnerL`). This file shows that the image of `ker P` in `W^{k,p}(E)`
and the elements `L²`-orthogonal to `ker P` are topological complements
(`TauCeti.IsSectionClassicalElliptic.isTopCompl_map_ker_ofContMDiffSection_comp_ofLE`). So the
`L²`-orthogonal projection onto the smooth kernel extends to a continuous projection of
`W^{k,p}(E)` onto `ker P` (`Submodule.projectionL` of this complement), vanishing exactly on the
elements orthogonal to the kernel. When multiplication by `i` preserves the inner products, so that
`⟪v, u⟫_ℂ = ⟪v, u⟫ - i ⟪v, i u⟫` (`ContMDiffSection.complexInnerSection`) is a Hermitian metric, its
value on a smooth section `u` is the Hermitian-orthogonal projection: the smooth `w ∈ ker P` with
`∫ ⟪v, u - w⟫_ℂ dν = 0` for every `v ∈ ker P`
(`TauCeti.IsSectionClassicalElliptic.exists_projectionL_ofContMDiffSection_ofLE_eq`).

This is the `W^{k,p}` form, for every `1 ≤ p ≤ ∞`, of
`TauCeti.IsSectionClassicalElliptic.isTopCompl_ker_sectionChartSobolevExtension` and
`TauCeti.IsSectionClassicalElliptic.exists_projectionL_toSectionChartSobolevSpace_eq`, which treat
the `L²` Sobolev scale. It is the case `K = ker P` of the complement of any finite-dimensional space
`K` of sections (`TauCeti.SobolevSection.isTopCompl_map_ofContMDiffSection_comp_ofLE`).

## Main results

* `TauCeti.IsSectionClassicalElliptic.isTopCompl_map_ker_ofContMDiffSection_comp_ofLE`: the smooth
  kernel and its `L²`-orthogonal complement are topological complements in `W^{k,p}(E)`.
* `TauCeti.IsSectionClassicalElliptic.exists_projectionL_ofContMDiffSection_ofLE_eq`: on smooth
  sections the resulting kernel projection is the Hermitian-orthogonal projection onto the kernel.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the orthogonal complement of the kernel of an elliptic operator on a compact manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory
open ContMDiffSection (complexInnerSection)
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace TauCeti.IsSectionClassicalElliptic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [IsContinuousRiemannianBundle V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {A : FiniteBundleAtlas (CoordinateSpace n) M V E} {μ : Measure (CoordinateSpace n)}
  [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {ν : Measure M}
  (hν : IsPositiveDensityMeasure 𝓘(ℝ, CoordinateSpace n) ν)

omit [MeasurableSpace M] [BorelSpace M] [IsContinuousRiemannianBundle V E] in
/-- The smooth kernel of an elliptic operator over a compact manifold is finite-dimensional as a
real space. -/
private theorem finiteDimensional_restrictScalars_ker [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    FiniteDimensional ℝ ((LinearMap.ker P).restrictScalars ℝ) := by
  have := hPe.finiteDimensional_ker hP
  have : IsScalarTower ℝ ℂ (LinearMap.ker P) := Submodule.isScalarTower _
  have : FiniteDimensional ℝ (LinearMap.ker P) := Module.Finite.trans ℂ _
  exact Module.Finite.equiv
    ((Submodule.restrictScalarsEquiv ℝ ℂ _ (LinearMap.ker P)).restrictScalars ℝ).symm

/-- **The kernel of an elliptic operator between bundles and its orthogonal complement in
`W^{k,p}`.** On a compact manifold with a positive continuous density measure `ν`, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`. For every
order `k` and `1 ≤ p ≤ ∞`, the image of the smooth kernel `ker P` in `W^{k,p}(E)` and the elements
`w` with `∫ ⟪v x, s x⟫ dν = 0` for every `v ∈ ker P`, where `s` represents `w`, are topological
complements in `W^{k,p}(E)`. -/
theorem isTopCompl_map_ker_ofContMDiffSection_comp_ofLE
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (((LinearMap.ker P).restrictScalars ℝ).map ((SobolevSection.ofContMDiffSection A μ p k).comp
        (ContMDiffSection.ofLE ENat.LEInfty.out))).IsTopCompl
      (⨅ v : (LinearMap.ker P).restrictScalars ℝ,
        (SobolevSection.integralInnerL A μ p k hν
          (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)).ker) := by
  have := A.compactSpace
  have := finiteDimensional_restrictScalars_ker hP hPe
  exact SobolevSection.isTopCompl_map_ofContMDiffSection_comp_ofLE hν _ _

/-- **The kernel projection on `W^{k,p}` is the orthogonal projection onto the smooth kernel.** On a
compact manifold with a positive continuous density measure `ν`, let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m`, with `E` carrying a Hermitian metric
whose real part is smooth. For every order `k` and `1 ≤ p ≤ ∞`, the projection of `W^{k,p}(E)` onto
the smooth kernel `ker P` along its `L²`-orthogonal complement sends every smooth section `u` to the
smooth `w ∈ ker P` with `∫ ⟪v, u - w⟫_ℂ dν = 0` for every `v ∈ ker P`. -/
theorem exists_projectionL_ofContMDiffSection_ofLE_eq
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ w ∈ LinearMap.ker P, (∀ v ∈ LinearMap.ker P, ∫ x, complexInnerSection v (u - w) x ∂ν = 0) ∧
      (((LinearMap.ker P).restrictScalars ℝ).map ((SobolevSection.ofContMDiffSection A μ p k).comp
          (ContMDiffSection.ofLE ENat.LEInfty.out))).projectionL _
          (isTopCompl_map_ker_ofContMDiffSection_comp_ofLE hν hP hPe)
          (SobolevSection.ofContMDiffSection A μ p k (ContMDiffSection.ofLE ENat.LEInfty.out u)) =
        SobolevSection.ofContMDiffSection A μ p k (ContMDiffSection.ofLE ENat.LEInfty.out w) := by
  have := A.compactSpace
  have := finiteDimensional_restrictScalars_ker hP hPe
  have := hν.isLocallyFiniteMeasure
  obtain ⟨w, hw, horth, hproj⟩ := SobolevSection.exists_projectionL_ofContMDiffSection_ofLE_eq hν
    ENat.LEInfty.out ((LinearMap.ker P).restrictScalars ℝ) u (A := A) (μ := μ) (p := p) (k := k)
  refine ⟨w, hw, ?_, hproj⟩
  -- Real orthogonality to the complex space `ker P` is Hermitian orthogonality.
  refine (ContMDiffSection.forall_integral_complexInnerSection_eq_zero_iff hE _
    (u - w).isClosed_tsupport.isCompact).2 fun v hv ↦ ?_
  simpa using horth v hv

end TauCeti.IsSectionClassicalElliptic
