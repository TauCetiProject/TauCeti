/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# From real to complex tensor products of complex vector bundles

Let `E₁` and `E₂` be complex vector bundles of finite rank over a real manifold `B`. Their fibres
have a real tensor product `E₁ x ⊗[ℝ] E₂ x` and a complex one `E₁ x ⊗[ℂ] E₂ x`, and the complex one
is the quotient of the real one by the relations `(i v) ⊗ w = v ⊗ (i w)`. This file provides the
quotient map

`q : E₁ x ⊗[ℝ] E₂ x → E₁ x ⊗[ℂ] E₂ x`, `v ⊗ w ↦ v ⊗ w`

(`TauCeti.tensorToComplexCLM`, the map `TensorProduct.mapOfCompatibleSMul` with its continuity), and
shows that it is a smooth bundle map
(`TauCeti.contMDiff_tensorToComplexCLM`), also for the external tensor products of bundles over two
manifolds (`TauCeti.contMDiff_externalTensorToComplexCLM`). It turns constructions valued in real
tensor products, such as the products of distributional sections, into constructions valued in
complex ones.

The real vector space structure of `E₁ x ⊗[ℂ] E₂ x` is the one of `TensorProduct.leftModule`, by
real scalars acting on the first factor. For it, the complex tensor product bundle is a real vector
bundle, `C^n` when `E₁` and `E₂` are
(`TauCeti.instContMDiffVectorBundleProjectiveTensorComplex`, an instance form of
`ContMDiffVectorBundle.tensorProduct_restrictScalars`).

## Main declarations

* `TauCeti.tensorToComplexCLM`: the quotient map `A ⊗[ℝ] B → A ⊗[ℂ] B` of complex vector spaces.
* `TauCeti.contMDiff_tensorToComplexCLM`, `TauCeti.contMDiff_externalTensorToComplexCLM`: it is a
  smooth bundle map between the tensor product bundles, and between the external ones.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

section Fibre

variable (A B : Type*) [AddCommGroup A] [Module ℝ A] [Module ℂ A] [IsScalarTower ℝ ℂ A]
  [AddCommGroup B] [Module ℝ B] [Module ℂ B] [IsScalarTower ℝ ℂ B]
  [TopologicalSpace (A ⊗[ℝ] B)] [IsModuleTopology ℝ (A ⊗[ℝ] B)]
  [TopologicalSpace (A ⊗[ℂ] B)] [IsModuleTopology ℂ (A ⊗[ℂ] B)]

/-- The quotient map `v ⊗ w ↦ v ⊗ w` from the real to the complex tensor product of two complex
vector spaces, as a continuous real-linear map for the module topologies. -/
def tensorToComplexCLM : A ⊗[ℝ] B →L[ℝ] A ⊗[ℂ] B :=
  ⟨TensorProduct.mapOfCompatibleSMul ℂ ℝ ℝ A B, IsModuleTopology.continuous_of_linearMap _⟩

variable {A B}

/-- The quotient map sends the pure tensor `a ⊗ b` over `ℝ` to `a ⊗ b` over `ℂ`. -/
@[simp]
theorem tensorToComplexCLM_tmul (a : A) (b : B) :
    tensorToComplexCLM A B (a ⊗ₜ b) = a ⊗ₜ[ℂ] b :=
  TensorProduct.mapOfCompatibleSMul_tmul ..

end Fibre

section Bundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)] [∀ x, Module ℂ (E₂ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℂ] E₂ x)] [∀ x, IsModuleTopology ℂ (E₁ x ⊗[ℂ] E₂ x)]

/-- The complex tensor product of two complex vector bundles is a real vector bundle. -/
instance instVectorBundleProjectiveTensorComplex :
    VectorBundle ℝ (ProjectiveTensor ℂ F₁ F₂) (fun x ↦ E₁ x ⊗[ℂ] E₂ x) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

variable [VectorBundle ℝ F₁ E₁] [VectorBundle ℝ F₂ E₂]

/-- The complex tensor product of two `C^n` complex vector bundles over a real manifold is a `C^n`
real vector bundle. -/
instance instContMDiffVectorBundleProjectiveTensorComplex [ContMDiffVectorBundle n F₁ E₁ IB]
    [ContMDiffVectorBundle n F₂ E₂ IB] :
    ContMDiffVectorBundle n (ProjectiveTensor ℂ F₁ F₂) (fun x ↦ E₁ x ⊗[ℂ] E₂ x) IB :=
  ContMDiffVectorBundle.tensorProduct_restrictScalars

variable [FiniteDimensional ℝ EB] [T2Space B] [IsManifold IB ∞ B]
  [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul ℝ (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul ℝ (E₂ x)]
  [ContMDiffVectorBundle ∞ F₁ E₁ IB] [ContMDiffVectorBundle ∞ F₂ E₂ IB]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℝ] E₂ x)] [∀ x, IsModuleTopology ℝ (E₁ x ⊗[ℝ] E₂ x)]

/-- **The quotient map from the real to the complex tensor product is a smooth bundle map** between
the tensor products of two smooth complex vector bundles over a real manifold. -/
theorem contMDiff_tensorToComplexCLM :
    ContMDiff IB (IB.prod 𝓘(ℝ, ProjectiveTensor ℝ F₁ F₂ →L[ℝ] ProjectiveTensor ℂ F₁ F₂)) ∞
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℝ F₁ F₂ →L[ℝ] ProjectiveTensor ℂ F₁ F₂)
        (E := fun x ↦ E₁ x ⊗[ℝ] E₂ x →L[ℝ] E₁ x ⊗[ℂ] E₂ x) x
        (tensorToComplexCLM (E₁ x) (E₂ x))) := by
  -- The quotient map is the lift of the bilinear map `Φ : (v, w) ↦ v ⊗ w`, which is smooth since
  -- it sends pairs of smooth sections to smooth sections.
  let Φ (x : B) : E₁ x →L[ℝ] E₂ x →L[ℝ] E₁ x ⊗[ℂ] E₂ x :=
    ((tensorToComplexCLM (E₁ x) (E₂ x)).postcomp (E₂ x)).comp (bundleTmul F₁ F₂ x)
  have hΦ (x : B) (v : E₁ x) (w : E₂ x) : Φ x v w = v ⊗ₜ[ℂ] w := by simp [Φ]
  have hq (x : B) : tensorToComplexCLM (E₁ x) (E₂ x) = bundleTensorLift Φ x :=
    ContinuousLinearMap.coe_injective <| TensorProduct.ext' fun v w ↦ by simp [hΦ]
  simp only [hq]
  refine (contMDiff_bundleTensorLift_iff Φ).2 <| (Manifold.contMDiff_hom_iff _).2 fun s hs ↦
    (Manifold.contMDiff_hom_iff _).2 fun t ht ↦ ?_
  simp only [hΦ]
  exact hs.tmul_section_complex ht

end Bundle

section ExternalTensor

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)]

variable (V W) in
/-- The quotient map `v ⊗ w ↦ v ⊗ w` from the real to the complex external tensor product of two
complex vector bundles `V` over `M` and `W` over `N`, at `(x, y)` the map
`V x ⊗[ℝ] W y → V x ⊗[ℂ] W y`. -/
def externalTensorToComplexCLM (p : M × N) :
    ExternalTensor ℝ V W p →L[ℝ] ExternalTensor ℂ V W p :=
  tensorToComplexCLM (((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p)

/-- The quotient map sends the pure tensor `v ⊗ w` over `ℝ` to `v ⊗ w` over `ℂ`. -/
@[simp]
theorem externalTensorToComplexCLM_tmul (p : M × N) (v : V p.1) (w : W p.2) :
    externalTensorToComplexCLM V W p (v ⊗ₜ w : ExternalTensor ℝ V W p) =
      (v ⊗ₜ[ℂ] w : ExternalTensor ℂ V W p) :=
  tensorToComplexCLM_tmul (A := ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (B := ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p) v w

/-- The quotient map is complex-linear in the first factor of a pure tensor. -/
theorem externalTensorToComplexCLM_smul_tmul (p : M × N) (c : ℂ) (v : V p.1) (w : W p.2) :
    externalTensorToComplexCLM V W p ((c • v) ⊗ₜ w : ExternalTensor ℝ V W p) =
      c • externalTensorToComplexCLM V W p (v ⊗ₜ w : ExternalTensor ℝ V W p) := by
  rw [externalTensorToComplexCLM_tmul, externalTensorToComplexCLM_tmul, ExternalTensor.smul_tmul']

/-- The quotient map is complex-linear in the second factor of a pure tensor. -/
theorem externalTensorToComplexCLM_tmul_smul (p : M × N) (c : ℂ) (v : V p.1) (w : W p.2) :
    externalTensorToComplexCLM V W p (v ⊗ₜ (c • w) : ExternalTensor ℝ V W p) =
      c • externalTensorToComplexCLM V W p (v ⊗ₜ w : ExternalTensor ℝ V W p) := by
  rw [externalTensorToComplexCLM_tmul, externalTensorToComplexCLM_tmul, ExternalTensor.tmul_smul]

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  [∀ y, TopologicalSpace (W y)] [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [VectorBundle ℂ F' W] [ContMDiffVectorBundle ∞ F' W J]

/-- **The quotient map from the real to the complex external tensor product is a smooth bundle
map**, for the Euclidean product model of `M × N`. -/
theorem contMDiff_externalTensorToComplexCLM :
    ContMDiff (I.prodWithLp J) ((I.prodWithLp J).prod
        𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℂ F F')) ∞
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℂ F F')
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] ExternalTensor ℂ V W p) p
        (externalTensorToComplexCLM V W p)) :=
  contMDiff_tensorToComplexCLM (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)

end ExternalTensor

end TauCeti
