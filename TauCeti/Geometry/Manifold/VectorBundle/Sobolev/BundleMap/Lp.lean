/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Smooth bundle maps acting on the bundle Bessel-potential spaces

Let `1 < p < ∞`, and let `Φ x : V x → W x` be a smooth section of the hom bundle `Hom(V, W)`
between smooth real vector bundles over a boundaryless manifold. It acts on the distributional
sections of `V` (`TauCeti.BundleDistribution.mapCLM`), and this file shows that it maps the
Bessel-potential space `H^{s,p}(V)` continuously into `H^{s,p}(W)` for every real `s`
(`TauCeti.SquareChartPartition.besselPotentialMapCLM`). Here `H^{s,p}` is the space
`TauCeti.SquareChartPartition.besselPotentialSpace` of a square chart partition of the dual
density bundle, which does not depend on the partition up to isomorphism. For `p = 2` this is the
action on the Hilbert spaces `H^s` (`TauCeti.SquareChartPartition.sobolevMapCLM`). The integer-order
action on the finite-atlas Sobolev spaces `W^{k,p}` is `TauCeti.SobolevSection.bundleMapL`, in
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Basic`.

This is the case of dual density tests of a more general statement. A smooth bundle map `ϕ` from
`V₁` to `V₂` acts on bundle tests (`TauCeti.BundleTest.mapCLM`), and its transpose `T ↦ T ∘ ϕ`
sends functionals on the tests of `V₂` to functionals on the tests of `V₁`. It maps the
Bessel-potential space `H^{s,p}` of a square chart partition of `V₂` continuously into that of a
square chart partition of `V₁` (`TauCeti.SquareChartPartition.besselPotentialMapDual`), and if
`ϕ` is a smooth bundle isomorphism this is an isomorphism of Banach spaces
(`TauCeti.SquareChartPartition.besselPotentialMapDualEquiv`). The action of `Φ` on distributional
sections is the transpose of precomposition `τ ↦ τ ∘ Φ` of dual density tests
(`TauCeti.BundleDistribution.mapCLM_eq_localOperatorDualCLM`).

The argument is local. The transpose `T ∘ ϕ` is `H^{s,p}` near every point where `T` is
(`TauCeti.BundleTest.IsLocallyMemSobolevAt.localOperatorDualCLM_mapLinearMap`, in
`TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.BundleMap`): in a chart and two
frames its components are finite sums of smooth multiples of the components of `T`
(`TauCeti.BundleTest.IsLocallyAt.localOperatorDualCLM_mapLinearMap`). Being `H^{s,p}` with
respect to a square chart partition is being `H^{s,p}` near every point
(`TauCeti.SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt`), so the
transpose preserves it for any two partitions
(`TauCeti.SquareChartPartition.MemBesselPotential.localOperatorDualCLM_mapLinearMap`).

Continuity needs no Sobolev estimate. The induced linear map between the two Banach spaces has a
closed graph, since the functional represented by an element depends continuously on it, test by
test (`TauCeti.SquareChartPartition.continuous_besselPotentialToDistribution_apply`), so the closed
graph theorem applies (`LinearMap.continuous_of_injective_comp_eq`), as for the identification of
the spaces of two partitions (`TauCeti.SquareChartPartition.besselPotentialSpaceCongr`).

## Main declarations

* `TauCeti.SquareChartPartition.MemBesselPotential.localOperatorDualCLM_mapLinearMap` and
  `TauCeti.SquareChartPartition.memBesselPotential_localOperatorDualCLM_mapLinearMap_iff`:
  transposes by smooth bundle maps preserve `H^{s,p}` with respect to square chart partitions, and
  do not change it for bundle maps with a smooth right inverse.
* `TauCeti.SquareChartPartition.besselPotentialMapDual`: the transpose of a smooth bundle map as a
  continuous linear map between Bessel-potential spaces, and
  `TauCeti.SquareChartPartition.besselPotentialMapDualEquiv`, the isomorphism induced by a smooth
  bundle isomorphism.
* `TauCeti.SquareChartPartition.MemBesselPotential.mapCLM`: a smooth section of `Hom(V, W)` maps
  `H^{s,p}` distributional sections of `V` to `H^{s,p}` distributional sections of `W`.
* `TauCeti.SquareChartPartition.besselPotentialMapCLM`: its action `H^{s,p}(V) →L[ℝ] H^{s,p}(W)`,
  with `TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialMapCLM`.
* `TauCeti.SquareChartPartition.sobolevMapCLM`: its action `H^s(V) →L[ℝ] H^s(W)` on the Hilbert
  spaces, with `TauCeti.SquareChartPartition.toDistribution_sobolevMapCLM` and, on smooth
  sections, `TauCeti.SquareChartPartition.sobolevMapCLM_ofContMDiffSection` and, for a bundled
  section of `Hom(V, W)`, `TauCeti.SquareChartPartition.sobolevMapCLM_contMDiff_ofContMDiffSection`.

## References

* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles, and their multiplication by
  smooth bundle maps).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold CompactConvergenceCLM ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Transposes of bundle maps on tests -/

section Transpose

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {ι κ : Type*} [Fintype ι] [Fintype κ] (A : SquareChartPartition ι I F₂ V₂)
  (B : SquareChartPartition κ I F₁ V₁)
  {ϕ : ∀ x, V₁ x →ₗ[ℝ] V₂ x}
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) ∞
    (fun p : TotalSpace F₁ V₁ ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace F₂ V₂)))
  {ψ : ∀ x, V₂ x →ₗ[ℝ] V₁ x}
  (hψ : ContMDiff (I.prod 𝓘(ℝ, F₂)) (I.prod 𝓘(ℝ, F₁)) ∞
    (fun p : TotalSpace F₂ V₂ ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F₁ V₁)))
  (hϕψ : ∀ x v, ϕ x (ψ x v) = v)
  {T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ}

namespace SquareChartPartition

open BundleTest

variable {A} in
include hϕ in
/-- Let `1 < p < ∞`. If a functional `T` on the bundle tests of `V₂` is `H^{s,p}` with respect to a
square chart partition of `V₂`, its transpose `T ∘ ϕ` by a smooth bundle map `ϕ` is `H^{s,p}` with
respect to every square chart partition `B` of `V₁`. -/
theorem MemBesselPotential.localOperatorDualCLM_mapLinearMap (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hT : A.MemBesselPotential s p T) :
    B.MemBesselPotential s p (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) :=
  (B.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top).2 fun x ↦
    ((A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top).1 hT x
      ).localOperatorDualCLM_mapLinearMap hϕ hp hp_top

include hψ hϕψ in
/-- Let `1 < p < ∞`. If the smooth bundle map `ϕ` has a smooth fibrewise right inverse, the
transpose `T ∘ ϕ` is `H^{s,p}` with respect to a square chart partition `B` of `V₁` exactly when
`T` is `H^{s,p}` with respect to a square chart partition `A` of `V₂`. -/
theorem memBesselPotential_localOperatorDualCLM_mapLinearMap_iff (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    B.MemBesselPotential s p (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) ↔
      A.MemBesselPotential s p T := by
  simp only [B.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top,
    A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top,
    BundleTest.isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ hp hp_top]

/-- The transpose by `ϕ` on the Bessel-potential spaces, as a linear map. -/
private def besselPotentialMapDualLinearMap (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →ₗ[ℝ] B.besselPotentialSpace s p :=
  (B.besselPotentialSpaceEquiv s p).symm.toLinearMap ∘ₗ
    ((localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ)).toLinearMap.restrict
      fun _ hT ↦ (B.mem_memBesselPotentialSubmodule s p).2 <|
        ((A.mem_memBesselPotentialSubmodule s p).1 hT).localOperatorDualCLM_mapLinearMap B hϕ hp
          hp_top) ∘ₗ
    (A.besselPotentialSpaceEquiv s p).toLinearMap

private theorem besselPotentialToDistribution_besselPotentialMapDualLinearMap (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution s p (A.besselPotentialMapDualLinearMap B hϕ s hp hp_top u) =
      localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ)
          (A.besselPotentialToDistribution s p u) := by
  simp [besselPotentialMapDualLinearMap]

/-- **The transpose of a smooth bundle map on the Bessel-potential spaces.** Let `1 < p < ∞`. A
smooth bundle map `ϕ` from `V₁` to `V₂` acts on bundle tests, and its transpose `T ↦ T ∘ ϕ` sends
functionals on the tests of `V₂` to functionals on the tests of `V₁`. It is a continuous linear map
`H^{s,p} → H^{s,p}` from the Bessel-potential space of a square chart partition `A` of `V₂` to that
of a square chart partition `B` of `V₁`: an element goes to the element representing the transpose
of the functional it represents
(`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialMapDual`). -/
def besselPotentialMapDual (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →L[ℝ] B.besselPotentialSpace s p :=
  ⟨A.besselPotentialMapDualLinearMap B hϕ s hp hp_top,
    (A.besselPotentialMapDualLinearMap B hϕ s hp hp_top).continuous_of_injective_comp_eq
      (f := fun u φ ↦ A.besselPotentialToDistribution s p u (BundleTest.mapCLM ϕ hϕ φ))
      (continuous_pi fun φ ↦ A.continuous_besselPotentialToDistribution_apply s p _)
      (continuous_pi (B.continuous_besselPotentialToDistribution_apply s p))
      (DFunLike.coe_injective.comp B.besselPotentialToDistribution_injective) fun u ↦ funext
        fun φ ↦ by
          rw [besselPotentialToDistribution_besselPotentialMapDualLinearMap,
            localOperatorDualCLM_apply, BundleTest.mapCLM_eq_localOperatorCLM]⟩

/-- The transpose by `ϕ` on the Bessel-potential spaces represents the transpose of functionals. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialMapDual (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution s p (A.besselPotentialMapDual B hϕ s hp hp_top u) =
      localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ)
          (A.besselPotentialToDistribution s p u) :=
  A.besselPotentialToDistribution_besselPotentialMapDualLinearMap B hϕ hp hp_top u

/-- The transpose by `ϕ` sends the tuple of localizations of a functional `T` which is `H^{s,p}`
with respect to `A` to the tuple of localizations of `T ∘ ϕ` with respect to `B`. -/
@[simp]
theorem besselPotentialMapDual_ofMemBesselPotential (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hT : A.MemBesselPotential s p T) :
    A.besselPotentialMapDual B hϕ s hp hp_top (A.ofMemBesselPotential hT) =
      B.ofMemBesselPotential (hT.localOperatorDualCLM_mapLinearMap B hϕ hp hp_top) :=
  B.besselPotentialToDistribution_injective (by simp)

include hϕψ in
/-- **The transpose of a smooth bundle isomorphism on the Bessel-potential spaces.** Let
`1 < p < ∞`, and let `ψ` be a smooth fibrewise inverse of the smooth bundle map `ϕ` from `V₁` to
`V₂`. The transpose by `ϕ` is an isomorphism of Banach spaces from the Bessel-potential space
`H^{s,p}` of a square chart partition `A` of `V₂` to that of a square chart partition `B` of `V₁`
(`TauCeti.SquareChartPartition.besselPotentialMapDualEquiv_apply`), with inverse the transpose
by `ψ` (`TauCeti.SquareChartPartition.besselPotentialMapDualEquiv_symm_apply`). -/
def besselPotentialMapDualEquiv (hψϕ : ∀ x v, ψ x (ϕ x v) = v) (s : ℝ) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p ≃L[ℝ] B.besselPotentialSpace s p where
  toLinearMap := (A.besselPotentialMapDual B hϕ s hp hp_top).toLinearMap
  invFun := B.besselPotentialMapDual A hψ s hp hp_top
  left_inv u := A.besselPotentialToDistribution_injective <| by
    simp [localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap hϕ hψ hϕψ]
  right_inv u := B.besselPotentialToDistribution_injective <| by
    simp [localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap hψ hϕ hψϕ]
  continuous_toFun := (A.besselPotentialMapDual B hϕ s hp hp_top).continuous
  continuous_invFun := (B.besselPotentialMapDual A hψ s hp hp_top).continuous

@[simp]
theorem besselPotentialMapDualEquiv_apply (hψϕ : ∀ x v, ψ x (ϕ x v) = v) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    A.besselPotentialMapDualEquiv B hϕ hψ hϕψ hψϕ s hp hp_top u =
      A.besselPotentialMapDual B hϕ s hp hp_top u :=
  (rfl)

@[simp]
theorem besselPotentialMapDualEquiv_symm_apply (hψϕ : ∀ x v, ψ x (ϕ x v) = v) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : B.besselPotentialSpace s p) :
    (A.besselPotentialMapDualEquiv B hϕ hψ hϕψ hψϕ s hp hp_top).symm u =
      B.besselPotentialMapDual A hψ s hp hp_top u :=
  (rfl)

end SquareChartPartition

end Transpose

/-! ### Bundle maps on distributional sections -/

namespace SquareChartPartition

open BundleTest

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  (A : SquareChartPartition ι I (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x))
  (B : SquareChartPartition κ I (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x))
  {Φ : ∀ x, V x →L[ℝ] W x}
  (hΦ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (Φ x)))

variable {A} in
include hΦ in
/-- **Smooth bundle maps preserve `H^{s,p}`.** Let `1 < p < ∞`. A smooth section `Φ` of the hom
bundle `Hom(V, W)` sends a distributional section of `V` which is `H^{s,p}` with respect to a
square chart partition `A` of the dual density bundle of `V` to a distributional section of `W`
which is `H^{s,p}` with respect to every square chart partition `B` of the dual density bundle of
`W`. -/
theorem MemBesselPotential.mapCLM (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {T : BundleDistribution I M F V} (hT : A.MemBesselPotential s p T) :
    B.MemBesselPotential s p (BundleDistribution.mapCLM hΦ T) := by
  rw [BundleDistribution.mapCLM_eq_localOperatorDualCLM]
  exact hT.localOperatorDualCLM_mapLinearMap B (contMDiff_precompLinearMap hΦ) hp hp_top

/-- **A smooth bundle map acting on the Bessel-potential spaces.** Let `1 < p < ∞`. A smooth
section `Φ` of the hom bundle `Hom(V, W)` acts on distributional sections
(`TauCeti.BundleDistribution.mapCLM`) as a continuous linear map `H^{s,p}(V) → H^{s,p}(W)`
between the Bessel-potential spaces of square chart partitions `A` and `B` of the dual density
bundles of `V` and `W`: an element of `H^{s,p}(V)` goes to the element of `H^{s,p}(W)` representing
the image of the distributional section it represents
(`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialMapCLM`). It is the
transpose of precomposition of dual density tests with `Φ`
(`TauCeti.SquareChartPartition.besselPotentialMapDual`). -/
def besselPotentialMapCLM (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →L[ℝ] B.besselPotentialSpace s p :=
  A.besselPotentialMapDual B (contMDiff_precompLinearMap hΦ) s hp hp_top

/-- The action of `Φ` on the Bessel-potential spaces represents the action of `Φ` on
distributional sections. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialMapCLM (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution s p (A.besselPotentialMapCLM B hΦ s hp hp_top u) =
      BundleDistribution.mapCLM hΦ (A.besselPotentialToDistribution s p u) := by
  rw [besselPotentialMapCLM, besselPotentialToDistribution_besselPotentialMapDual,
    BundleDistribution.mapCLM_eq_localOperatorDualCLM]

/-- The action of `Φ` sends the tuple of localizations of an `H^{s,p}` distributional section `T`
of `V` to the tuple of localizations of `Φ T`. -/
@[simp]
theorem besselPotentialMapCLM_ofMemBesselPotential (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {T : BundleDistribution I M F V} (hT : A.MemBesselPotential s p T) :
    A.besselPotentialMapCLM B hΦ s hp hp_top (A.ofMemBesselPotential hT) =
      B.ofMemBesselPotential (hT.mapCLM B hΦ hp hp_top) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- **A smooth bundle map acting on the Hilbert spaces `H^s`.** A smooth section `Φ` of the hom
bundle `Hom(V, W)` acts on distributional sections (`TauCeti.BundleDistribution.mapCLM`) as a
continuous linear map `H^s(V) → H^s(W)` between the Sobolev spaces of square chart partitions `A`
and `B` of the dual density bundles of `V` and `W`. It is the case `p = 2` of
`TauCeti.SquareChartPartition.besselPotentialMapCLM`, read through the isomorphisms
`H^{s,2} ≃ H^s` (`TauCeti.SquareChartPartition.besselPotentialSpaceTwoEquivSobolevSpace`). -/
def sobolevMapCLM (s : ℝ) : A.sobolevSpace s →L[ℝ] B.sobolevSpace s :=
  (B.besselPotentialSpaceTwoEquivSobolevSpace s).toContinuousLinearMap ∘L
    A.besselPotentialMapCLM B hΦ s ENNReal.one_lt_two ENNReal.ofNat_ne_top ∘L
      (A.besselPotentialSpaceTwoEquivSobolevSpace s).symm.toContinuousLinearMap

/-- The action of `Φ` on the Sobolev spaces `H^s` represents the action of `Φ` on distributional
sections. -/
@[simp]
theorem toDistribution_sobolevMapCLM (u : A.sobolevSpace s) :
    B.toDistribution s (A.sobolevMapCLM B hΦ s u) =
      BundleDistribution.mapCLM hΦ (A.toDistribution s u) := by
  simp [sobolevMapCLM]

/-- On smooth sections, the action of `Φ` on the Sobolev spaces `H^s` is `Φ` applied pointwise. -/
@[simp]
theorem sobolevMapCLM_ofContMDiffSection [SigmaCompactSpace M] (σ : Cₛ^∞⟮I; F, V⟯) :
    A.sobolevMapCLM B hΦ s (A.ofContMDiffSection s σ) =
      B.ofContMDiffSection s (ContMDiffSection.clmApply ⟨Φ, hΦ⟩ σ) := by
  refine B.toDistribution_injective s ?_
  rw [toDistribution_sobolevMapCLM, toDistribution_ofContMDiffSection,
    BundleDistribution.mapCLM_ofSection _ (σ.contMDiff.continuous.locallyIntegrableSection I),
    toDistribution_ofContMDiffSection]
  congr 1
  ext x
  simp

/-- On smooth sections, the action on `H^s` of a bundled smooth section `τ` of `Hom(V, W)` is
`τ.clmApply`. This is `TauCeti.SquareChartPartition.sobolevMapCLM_ofContMDiffSection` with the
section rebuilt from the function `⇑τ` replaced by `τ` itself. -/
theorem sobolevMapCLM_contMDiff_ofContMDiffSection [SigmaCompactSpace M]
    (τ : Cₛ^∞⟮I; F →L[ℝ] G, fun x ↦ V x →L[ℝ] W x⟯) (σ : Cₛ^∞⟮I; F, V⟯) :
    A.sobolevMapCLM B τ.contMDiff s (A.ofContMDiffSection s σ) =
      B.ofContMDiffSection s (τ.clmApply σ) :=
  -- `⟨⇑τ, τ.contMDiff⟩` is `τ` by structure eta.
  A.sobolevMapCLM_ofContMDiffSection B τ.contMDiff σ

end SquareChartPartition

end TauCeti
