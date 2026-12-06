/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.DoubleDual.Line
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Transpose

/-!
# The Schwartz kernel of a density transpose

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, with density lines `|Λ|_M` and `|Λ|_N`, and let `V → M` and `W → N` be finite-rank smooth
real vector bundles. A continuous linear map `A : Γ_c(W) → Γ_c(V)` between bundle tests has a
Schwartz kernel `K_A` on the tests of `Hom(V, |Λ|_M) ⊠ W` over `M × N`, with
`K_A (φ ⊠ t) = ∫ φ (A t)` (`ContinuousLinearMap.sectionSchwartzKernel`). A **density transpose**
of `A` is a continuous linear map `B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` between the
dual-density tests with

`∫ φ (A t) = ∫ (B φ) (t)`

for every dual-density test `φ` of `V` and every test `t` of `W`. It is the operator through which
`A` acts on distributional sections. Its kernel `K_B` lives on the tests of
`Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` over `N × M`.

**Transposing an operator swaps the two variables of its kernel, with dual and density
coefficients** (`ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel`): read
through evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)` on the first factor, `K_B` is the transposed
kernel `K_Aᵗ` on the tests of `W ⊠ Hom(V, |Λ|_M)` (`TauCeti.BundleTest.transposeKernel`), with
`K_Aᵗ (t ⊠ φ) = K_A (φ ⊠ t)`. Since the identification is an isomorphism, this determines each
kernel from the other. Indeed, on a product test
`ψ ⊠ φ`, with `ψ` a test of `Hom(Hom(W, |Λ|_N), |Λ|_N)` corresponding to the test `t` of `W`,
`K_B (ψ ⊠ φ) = ∫ ψ (B φ) = ∫ (B φ) (t) = ∫ φ (A t) = K_A (φ ⊠ t)`, and product tests determine
kernels.

A density transpose is unique when it exists, since a dual-density test is determined by its
pairings with the bundle tests (`TauCeti.BundleTest.ofSectionApplyCLM_injective`). The density
transpose `ContinuousLinearMap.densityTranspose` picks it, and is `0` if there is none
(`ContinuousLinearMap.integralDensity_densityTranspose_apply`,
`ContinuousLinearMap.eq_densityTranspose_of_forall_integralDensity_eq`).

The identification of kernel tests is the transport of bundle tests along the first factor of the
external tensor product (`TauCeti.BundleTest.externalTensorRTensorCLE`) for the inverse of
evaluation `TauCeti.bundleLineDoubleDualEquiv`, which reads as the inverse of
`NormedSpace.inclusionInDoubleDual` in frames. This is
`TauCeti.BundleTest.doubleDualExternalTensorEquiv`; on external tensor products it is
`TauCeti.DualDensityTest.doubleDualEquiv` on the first factor.

## Main declarations

* `TauCeti.BundleTest.doubleDualExternalTensorEquiv`: the tests of
  `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ X` and of `W ⊠ X` are isomorphic topological vector spaces.
* `ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel`: the kernel of a density
  transpose is the transposed kernel.
* `ContinuousLinearMap.densityTranspose`: the density transpose of a continuous linear map between
  bundle tests, when there is one.
* `ContinuousLinearMap.integralDensity_densityTranspose_apply`: its defining identity.
* `ContinuousLinearMap.eq_densityTranspose_of_forall_integralDensity_eq`: the identity determines
  the density transpose.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose) and §6.3 (kernels of operators between
  sections of vector bundles, with values in densities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

namespace BundleTest

section DensityTranspose

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {X : M → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℝ (X x)] [∀ x, TopologicalSpace (X x)]
  [TopologicalSpace (TotalSpace G X)] [FiberBundle G X] [VectorBundle ℝ G X]
  [ContMDiffVectorBundle ∞ G X I]

variable (I J F' W X) in
/-- **Kernel tests of a dual-density operator.** The bundle tests of
`Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ X` and of `W ⊠ X` over `N × M` are isomorphic topological vector
spaces, through the inverse of evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)`
(`TauCeti.bundleLineDoubleDualEquiv`) on the first factor
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv_apply`). On external tensor products it is
`TauCeti.DualDensityTest.doubleDualEquiv` on the first factor
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv_externalTensor`).

Its type is left to elaboration: instance search does not find the bundle structure of the external
tensor product `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ X`, which the generic transport
`TauCeti.BundleTest.externalTensorRTensorCLE` supplies. -/
def doubleDualExternalTensorEquiv :=
  externalTensorRTensorCLE (I := J) (J := I) (F := (F' →L[ℝ] ℝ) →L[ℝ] ℝ) (F' := F')
    (V := fun y ↦ (W y →L[ℝ] DensityBundle J N y) →L[ℝ] DensityBundle J N y) (V' := W)
    (G := G) X
    (fun y ↦ (bundleLineDoubleDualEquiv (F := F') W (DensityBundle J N) y).symm.toLinearEquiv)
    (fun a ↦ ⟨fun _ ↦ ((inclusionInDoubleDualEquiv ℝ F').symm : _ →L[ℝ] F'), contMDiffOn_const,
      fun y hy u ↦ by
        have hD := hy.1
        rw [hom_trivializationAt_baseSet, hom_trivializationAt_baseSet] at hD
        have h := (trivializationAt F' W a).bundleLineDoubleDualEquiv_symm_inFrame
          (trivializationAt ℝ (DensityBundle J N) a) ⟨hy.2, hD.2⟩ u
        rw [← inclusionInDoubleDualEquiv_apply] at h
        exact (ContinuousLinearEquiv.eq_symm_apply _).2 h⟩)
    (fun a ↦ ⟨fun _ ↦ NormedSpace.inclusionInDoubleDual ℝ F', contMDiffOn_const,
      fun y hy w ↦ by
        have hD := hy.2
        rw [hom_trivializationAt_baseSet, hom_trivializationAt_baseSet] at hD
        exact (trivializationAt F' W a).bundleLineDoubleDualEquiv_inFrame
          (trivializationAt ℝ (DensityBundle J N) a) ⟨hy.1, hD.2⟩ w⟩)

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- The identification of kernel tests applies the inverse of evaluation
`W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)` to the first factor of the values of a test. -/
@[simp]
theorem doubleDualExternalTensorEquiv_apply (p : N × M) :
    ∀ Φ, doubleDualExternalTensorEquiv I J F' W X (G := G) Φ p =
      ExternalTensor.rTensor X (fun y ↦
        (bundleLineDoubleDualEquiv (F := F') W (DensityBundle J N) y).symm.toLinearEquiv) p
          (Φ p) :=
  fun _ ↦ externalTensorRTensorCLE_apply ..

variable [∀ x, IsTopologicalAddGroup (X x)] [∀ x, ContinuousSMul ℝ (X x)]

/-- On an external tensor product `ψ ⊠ t`, the identification of kernel tests is
`TauCeti.DualDensityTest.doubleDualEquiv` on the first factor. -/
@[simp]
theorem doubleDualExternalTensorEquiv_externalTensor
    (ψ : DualDensityTest J N (F' →L[ℝ] ℝ) fun y ↦ W y →L[ℝ] DensityBundle J N y)
    (t : BundleTest I G X) :
    doubleDualExternalTensorEquiv I J F' W X (ψ.externalTensor t) =
      (DualDensityTest.doubleDualEquiv ψ).externalTensor t := by
  refine BundleTest.ext fun p ↦ ?_
  rw [doubleDualExternalTensorEquiv_apply, externalTensor_apply (DualDensityTest.doubleDualEquiv ψ),
    DualDensityTest.doubleDualEquiv_apply]
  -- The values of `ψ ⊠ t` are `ψ p.1 ⊗ t p.2`, for the fibre instances of the double dual.
  refine (congrArg (ExternalTensor.rTensor X _ p) (externalTensor_apply ψ t p)).trans ?_
  rw [ExternalTensor.rTensor_tmul, ContinuousLinearEquiv.coe_toLinearEquiv]

end

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

open Classical in
/-- The **density transpose** `Aᵗ` of a continuous linear map `A : Γ_c(W) → Γ_c(V)` between bundle
tests: the continuous linear map between the dual-density tests with `∫ (Aᵗ φ) (t) = ∫ φ (A t)`
for every dual-density test `φ` of `V` and every test `t` of `W`, when there is one
(`ContinuousLinearMap.integralDensity_densityTranspose_apply`). It is unique when it exists
(`ContinuousLinearMap.eq_densityTranspose_of_forall_integralDensity_eq`); the definition picks it,
and is `0` if there is none. This mirrors `LinearMap.densityTranspose`, the density transpose of
an operator on all smooth sections. -/
def _root_.ContinuousLinearMap.densityTranspose (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W :=
  if h : ∃ B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W, ∀ φ t,
      integralDensity (fun y ↦ B φ y (t y)) = integralDensity fun x ↦ φ x (A t x) then
    h.choose
  else 0

omit [FiniteDimensional ℝ F'] [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [FiniteDimensional ℝ F] in
/-- **The defining identity of the density transpose**: if `A` has a density transpose, then
`∫ (Aᵗ φ) (t) = ∫ φ (A t)` for every dual-density test `φ` of `V` and every test `t` of `W`. -/
theorem _root_.ContinuousLinearMap.integralDensity_densityTranspose_apply
    {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
    (hA : ∃ B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W, ∀ φ t,
      integralDensity (fun y ↦ B φ y (t y)) = integralDensity fun x ↦ φ x (A t x))
    (φ : DualDensityTest I M F V) (t : BundleTest J F' W) :
    integralDensity (fun y ↦ A.densityTranspose φ y (t y)) =
      integralDensity fun x ↦ φ x (A t x) := by
  rw [ContinuousLinearMap.densityTranspose]
  split_ifs with h
  · exact h.choose_spec φ t
  · exact absurd hA h

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]

/-- **The kernel of a density transpose is the transposed kernel.** Let
`A : Γ_c(W) → Γ_c(V)` be a continuous linear map between bundle tests over `N` and `M`, and
`B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` a density transpose of it, `∫ φ (A t) = ∫ (B φ) (t)`
for all dual-density tests `φ` of `V` and tests `t` of `W`. The Schwartz kernel of `B` lives on
the tests of `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` over `N × M`. Read on the tests of
`W ⊠ Hom(V, |Λ|_M)` through evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)`
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv`), it is the transposed kernel of `A`: the
kernel of `A` with its two variables swapped (`TauCeti.BundleTest.transposeKernel`). -/
theorem _root_.ContinuousLinearMap.sectionSchwartzKernel_apply_eq_transposeKernel
    (A : BundleTest J F' W →L[ℝ] BundleTest I F V)
    (B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W)
    (hAB : ∀ φ t, integralDensity (fun x ↦ φ x (A t x)) = integralDensity fun y ↦ B φ y (t y)) :
    ∀ Φ, B.sectionSchwartzKernel Φ = transposeKernel A.sectionSchwartzKernel
      (doubleDualExternalTensorEquiv I J F' W (fun x ↦ V x →L[ℝ] DensityBundle I M x) Φ) := by
  refine apply_eq_apply_externalTensorRTensorCLE _ _ _ fun ψ φ ↦ ?_
  rw [transposeKernel_externalTensor,
    ContinuousLinearMap.sectionSchwartzKernel_externalTensor_eq_integralDensity,
    ContinuousLinearMap.sectionSchwartzKernel_externalTensor_eq_integralDensity, hAB]
  congr 1
  funext y
  rw [mapCLM_apply]
  -- `ψ y` evaluates a density-valued functional `ℓ` at the vector `ev⁻¹ (ψ y)` of `W y`.
  exact (apply_bundleLineDoubleDualEquiv_symm (F := F') W (DensityBundle J N) y (ψ y) (B φ y)).symm

end DensityTranspose

section Uniqueness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Uniqueness of the density transpose**: a continuous linear map `B` between the dual-density
tests with `∫ (B φ) (t) = ∫ φ (A t)` for every dual-density test `φ` of `V` and every test `t` of
`W` is the density transpose of `A`, since a dual-density test is determined by its pairings with
the bundle tests (`TauCeti.BundleTest.ofSectionApplyCLM_injective`). -/
theorem _root_.ContinuousLinearMap.eq_densityTranspose_of_forall_integralDensity_eq
    {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
    {B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}
    (hB : ∀ φ t, integralDensity (fun y ↦ B φ y (t y)) = integralDensity fun x ↦ φ x (A t x)) :
    B = A.densityTranspose := by
  have hA := ContinuousLinearMap.integralDensity_densityTranspose_apply ⟨B, hB⟩
  refine ContinuousLinearMap.ext fun φ ↦ ofSectionApplyCLM_injective
    (ContinuousLinearMap.ext fun t ↦ ?_)
  rw [ofSectionApplyCLM_apply, ofSectionApplyCLM_apply,
    BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection _),
    BundleDistribution.ofSection_apply (t.contMDiff.continuous.locallyIntegrableSection _),
    hB, hA]

end Uniqueness

end BundleTest

end TauCeti
