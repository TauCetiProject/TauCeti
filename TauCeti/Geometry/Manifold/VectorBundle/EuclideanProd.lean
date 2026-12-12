/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange

/-!
# Smooth vector bundles over a product read in Euclidean charts

Let `M` and `N` be manifolds modelled on `𝕜ⁿ` and `𝕜ᵐ`. Mathlib charts `M × N` on the product
model `𝕜ⁿ × 𝕜ᵐ`, while `TauCeti.prodEuclideanChartedSpace` charts it on the single Euclidean space
`𝕜ⁿ⁺ᵐ`, as theories stated for manifolds modelled on `ℝᵈ` require; for instance the classical
pseudodifferential operators between bundles over a manifold charted on `ℝᵈ`
(`TauCeti.sectionClassicalPseudodifferentialOperators`). This file shows that the smooth structure
of a vector bundle over `M × N` does not depend on which of the two atlases is used:

* a `C^r` vector bundle over `M × N` for the product model is a `C^r` vector bundle for the
  Euclidean charts (`ContMDiffVectorBundle.prodEuclideanChartedSpace`);
* a section of a fibre bundle over `M × N` is `C^r` for the Euclidean charts exactly when it is
  `C^r` for the product model (`TauCeti.contMDiff_section_prodEuclideanChartedSpace_iff`);
* a `C^r` Riemannian bundle over `M × N` for the product model is a `C^r` Riemannian bundle for
  the Euclidean charts (`IsContMDiffRiemannianBundle.prodEuclideanChartedSpace`).

In particular the complex external tensor product `V ⊠ W` of `C^r` complex vector bundles over
real manifolds `M` and `N`, modelled on `ℝⁿ` and `ℝᵐ`, is a `C^r` vector bundle over `M × N` for
the Euclidean charts
(`ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace`).
This is the bundle on which the external product of two elliptic operators acts.

All of these are the general change of model along a diffeomorphism of models
(`ContMDiffVectorBundle.chartedSpaceComp`, `Diffeomorph.contMDiff_section_chartedSpaceComp_iff`,
`IsContMDiffRiemannianBundle.chartedSpaceComp`), applied to
`TauCeti.finAddEquivProdSymmDiffeomorph`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators on `V ⊠ W` over `M × N`).
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {r : ℕ∞ω} {M N : Type*} [TopologicalSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]

section VectorBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M × N → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- A `C^r` vector bundle over `M × N` for the product model `𝕜ⁿ × 𝕜ᵐ` is a `C^r` vector bundle for
the Euclidean charts `TauCeti.prodEuclideanChartedSpace` on `𝕜ⁿ⁺ᵐ`. -/
theorem ContMDiffVectorBundle.prodEuclideanChartedSpace
    [ContMDiffVectorBundle r F V
      (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)))] :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiffVectorBundle r F V 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) := by
  rw [prodEuclideanChartedSpace_eq_chartedSpaceComp r]
  exact ContMDiffVectorBundle.chartedSpaceComp (finAddEquivProdSymmDiffeomorph r)

end VectorBundle

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M × N → Type*}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  {s : ∀ x, V x}

/-- A section of a fibre bundle over `M × N` is `C^r` at a point for the Euclidean charts
`TauCeti.prodEuclideanChartedSpace` exactly when it is `C^r` there for the product model. -/
theorem contMDiffAt_section_prodEuclideanChartedSpace_iff {x₀ : M × N} :
    (letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
     ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
       (𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))).prod 𝓘(𝕜, F)) r
       (fun x ↦ TotalSpace.mk' F x (s x)) x₀) ↔
      ContMDiffAt (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)))
        ((𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))).prod 𝓘(𝕜, F)) r
        (fun x ↦ TotalSpace.mk' F x (s x)) x₀ := by
  rw [prodEuclideanChartedSpace_eq_chartedSpaceComp r]
  exact (finAddEquivProdSymmDiffeomorph r).contMDiffAt_section_chartedSpaceComp_iff

/-- A section of a fibre bundle over `M × N` is `C^r` for the Euclidean charts
`TauCeti.prodEuclideanChartedSpace` exactly when it is `C^r` for the product model. -/
theorem contMDiff_section_prodEuclideanChartedSpace_iff :
    (letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
     ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
       (𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))).prod 𝓘(𝕜, F)) r
       (fun x ↦ TotalSpace.mk' F x (s x))) ↔
      ContMDiff (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)))
        ((𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))).prod 𝓘(𝕜, F)) r
        (fun x ↦ TotalSpace.mk' F x (s x)) :=
  forall_congr' fun _ ↦ contMDiffAt_section_prodEuclideanChartedSpace_iff

end TauCeti

section Riemannian

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {U : M × N → Type*}
  [TopologicalSpace (TotalSpace G U)] [∀ x, NormedAddCommGroup (U x)]
  [∀ x, InnerProductSpace ℝ (U x)] [FiberBundle G U] [VectorBundle ℝ G U]

/-- A `C^r` Riemannian bundle over `M × N` for the product model `ℝⁿ × ℝᵐ` is a `C^r` Riemannian
bundle for the Euclidean charts `TauCeti.prodEuclideanChartedSpace` on `ℝⁿ⁺ᵐ`. -/
theorem IsContMDiffRiemannianBundle.prodEuclideanChartedSpace
    [IsContMDiffRiemannianBundle
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) r G U] :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) r G U := by
  rw [prodEuclideanChartedSpace_eq_chartedSpaceComp r]
  exact IsContMDiffRiemannianBundle.chartedSpaceComp (finAddEquivProdSymmDiffeomorph r)

end Riemannian

section ExternalTensor

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℂ G W]

/-- **The complex external tensor product over a product read in Euclidean charts.** For
finite-rank complex vector bundles `V` over `M` and `W` over `N`, modelled on `ℝⁿ` and `ℝᵐ`, whose
underlying real bundles are `C^r`, the complex external tensor product `V ⊠ W`, with its real
structure obtained by restricting scalars, is a `C^r` vector bundle over `M × N` for the Euclidean
charts `TauCeti.prodEuclideanChartedSpace` on `ℝⁿ⁺ᵐ`. -/
theorem ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle r F V 𝓘(ℝ, EuclideanSpace ℝ (Fin n))]
    [ContMDiffVectorBundle r G W 𝓘(ℝ, EuclideanSpace ℝ (Fin m))]
    [∀ p, Module ℝ (ExternalTensor ℂ V W p)] [∀ p, IsScalarTower ℝ ℂ (ExternalTensor ℂ V W p)] :
    let : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiffVectorBundle r (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) := by
  intro _
  have : ContMDiffVectorBundle r (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars
  exact ContMDiffVectorBundle.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m)

end ExternalTensor
