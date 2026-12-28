/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum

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
  `C^r` for the product model (`TauCeti.contMDiff_section_prodEuclideanChartedSpace_iff`), so a
  `C^r` section for the product model is one for the Euclidean charts
  (`ContMDiffSection.prodEuclideanChartedSpace`);
* a `C^r` Riemannian bundle over `M × N` for the product model is a `C^r` Riemannian bundle for
  the Euclidean charts (`IsContMDiffRiemannianBundle.prodEuclideanChartedSpace`).

In particular the complex external tensor product `V ⊠ W` of `C^r` complex vector bundles over
real manifolds `M` and `N`, modelled on `ℝⁿ` and `ℝᵐ`, is a `C^r` vector bundle over `M × N` for
the Euclidean charts
(`ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace`), and if the
Hermitian metrics of `V` and `W` are `C^r`, so is the tensor product Hermitian metric of `V ⊠ W`
for the Euclidean charts
(`IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace`). The same
holds for the orthogonal sum `V₁ ⊠ W₁ ⊕ V₂ ⊠ W₂` of two such products
(`IsContMDiffRiemannianBundle.hermitianSum_externalTensor_rclikeToReal_prodEuclideanChartedSpace`).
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

namespace ContMDiffSection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M × N → Type*}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

/-- A `C^r` section of a fibre bundle over `M × N` for the product model `𝕜ⁿ × 𝕜ᵐ`, read as a `C^r`
section for the Euclidean charts `TauCeti.prodEuclideanChartedSpace` on `𝕜ⁿ⁺ᵐ`
(`TauCeti.contMDiff_section_prodEuclideanChartedSpace_iff`). -/
def prodEuclideanChartedSpace
    (σ : Cₛ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)); F, V⟯) :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    Cₛ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))); F, V⟯ :=
  letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  ⟨σ, contMDiff_section_prodEuclideanChartedSpace_iff.2 σ.contMDiff⟩

/-- A section read in the Euclidean charts has the same values. -/
@[simp]
theorem prodEuclideanChartedSpace_apply
    (σ : Cₛ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)); F, V⟯)
    (p : M × N) :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    σ.prodEuclideanChartedSpace p = σ p :=
  (rfl)

end ContMDiffSection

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

section ExternalTensorRiemannian

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, FiniteDimensional ℂ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle r F V 𝓘(ℝ, EuclideanSpace ℝ (Fin n))]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℂ (W y)]
  [∀ y, FiniteDimensional ℂ (W y)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle r G W 𝓘(ℝ, EuclideanSpace ℝ (Fin m))]

/-- **The Hermitian metric of a complex external tensor product in Euclidean charts.** If the
Hermitian metrics of complex bundles `V` over `M` and `W` over `N`, modelled on `ℝⁿ` and `ℝᵐ`, are
`C^r`, in the sense that their real parts are `C^r` Riemannian metrics, then so is the tensor
product metric of the complex external tensor product `V ⊠ W` over `M × N`, with its real
structure obtained by restricting scalars, for the Euclidean charts
`TauCeti.prodEuclideanChartedSpace` on `ℝⁿ⁺ᵐ`. -/
theorem IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace
    (hV : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r F V)
    (hW : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (W y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) r G W) :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ V W p)
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) r (ProjectiveTensor ℂ F G)
      (ExternalTensor ℂ V W) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ V W p)
  have := ExternalTensor.isContMDiffRiemannianBundle_rclikeToReal hV hW
  exact IsContMDiffRiemannianBundle.prodEuclideanChartedSpace

end ExternalTensorRiemannian

section HermitianSumExternalTensor

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {V₁ : M → Type*} [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace ℂ (V₁ x)]
  [∀ x, FiniteDimensional ℂ (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁] [VectorBundle ℂ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin n))]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {V₂ : M → Type*} [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, InnerProductSpace ℂ (V₂ x)]
  [∀ x, FiniteDimensional ℂ (V₂ x)] [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [VectorBundle ℂ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin n))]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {W₁ : N → Type*} [∀ y, NormedAddCommGroup (W₁ y)] [∀ y, InnerProductSpace ℂ (W₁ y)]
  [∀ y, FiniteDimensional ℂ (W₁ y)] [TopologicalSpace (TotalSpace G₁ W₁)] [FiberBundle G₁ W₁]
  [VectorBundle ℝ G₁ W₁] [VectorBundle ℂ G₁ W₁]
  [ContMDiffVectorBundle ∞ G₁ W₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin m))]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  {W₂ : N → Type*} [∀ y, NormedAddCommGroup (W₂ y)] [∀ y, InnerProductSpace ℂ (W₂ y)]
  [∀ y, FiniteDimensional ℂ (W₂ y)] [TopologicalSpace (TotalSpace G₂ W₂)] [FiberBundle G₂ W₂]
  [VectorBundle ℝ G₂ W₂] [VectorBundle ℂ G₂ W₂]
  [ContMDiffVectorBundle ∞ G₂ W₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin m))]
  -- The real vector-bundle structure of the orthogonal sum, in which its metric is read.
  [VectorBundle ℝ (ProjectiveTensor ℂ F₁ G₁ × ProjectiveTensor ℂ F₂ G₂)
    (HermitianSum ℂ (ExternalTensor ℂ V₁ W₁) (ExternalTensor ℂ V₂ W₂))]

namespace IsContMDiffRiemannianBundle

/-- **The Hermitian metric of an orthogonal sum of external tensor products in Euclidean charts.**
If the Hermitian metrics of complex bundles `V₁`, `V₂` over `M` and `W₁`, `W₂` over `N`, modelled
on `ℝⁿ` and `ℝᵐ`, are smooth, in the sense that their real parts are smooth Riemannian metrics,
then so is the metric of the orthogonal sum `V₁ ⊠ W₁ ⊕ V₂ ⊠ W₂` over `M × N`, for the Euclidean
charts `TauCeti.prodEuclideanChartedSpace` on `ℝⁿ⁺ᵐ`. -/
theorem hermitianSum_externalTensor_rclikeToReal_prodEuclideanChartedSpace
    (hV₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ F₁ V₁)
    (hV₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ F₂ V₂)
    (hW₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (W₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ G₁ W₁)
    (hW₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (W₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ G₂ W₂) :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    letI := fun p ↦ InnerProductSpace.rclikeToReal ℂ
      (HermitianSum ℂ (ExternalTensor ℂ V₁ W₁) (ExternalTensor ℂ V₂ W₂) p)
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) ∞
      (ProjectiveTensor ℂ F₁ G₁ × ProjectiveTensor ℂ F₂ G₂)
      (HermitianSum ℂ (ExternalTensor ℂ V₁ W₁) (ExternalTensor ℂ V₂ W₂)) := by
  let := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N) ∞
  -- The real smooth structures of the two external tensor products, by restricting scalars.
  let : ∀ p, Module ℝ (ExternalTensor ℂ V₁ W₁ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ F₁ G₁) (ExternalTensor ℂ V₁ W₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : ∀ p, Module ℝ (ExternalTensor ℂ V₂ W₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ F₂ G₂) (ExternalTensor ℂ V₂ W₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F₁ G₁) (ExternalTensor ℂ V₁ W₁)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F₂ G₂) (ExternalTensor ℂ V₂ W₂)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  exact HermitianSum.isContMDiffRiemannianBundle
    (hV₁.externalTensor_rclikeToReal_prodEuclideanChartedSpace hW₁)
    (hV₂.externalTensor_rclikeToReal_prodEuclideanChartedSpace hW₂)

end IsContMDiffRiemannianBundle

end HermitianSumExternalTensor
