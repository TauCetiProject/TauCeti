/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.RealToComplex

/-!
# From real to complex external tensor products of complex vector bundles

Let `V` over `M` and `W` over `N` be complex vector bundles of finite rank over real manifolds. The
fibre of their real external tensor product over `(x, y)` is `V x ⊗[ℝ] W y` and that of their
complex one is `V x ⊗[ℂ] W y`. This file provides the quotient map

`q : V x ⊗[ℝ] W y → V x ⊗[ℂ] W y`, `v ⊗ w ↦ v ⊗ w`

between them (`TauCeti.externalTensorToComplexCLM`), which is `TauCeti.tensorToComplexCLM` for the
pullbacks of `V` and `W` to `M × N`, and shows that it is complex-linear in each factor of a pure
tensor and a `C^n` bundle map for every `n` and every model of `M × N`
(`TauCeti.contMDiff_externalTensorToComplexCLM`). Its right inverse
`v ⊗ w ↦ (v ⊗ w - (i v) ⊗ (i w)) / 2` (`TauCeti.externalTensorOfComplex`) is also a `C^n` bundle map
(`TauCeti.contMDiff_externalTensorOfComplex`).

## Main declarations

* `TauCeti.externalTensorToComplexCLM`: the quotient map from the real to the complex external
  tensor product.
* `TauCeti.contMDiff_externalTensorToComplexCLM`: it is a `C^n` bundle map.
* `TauCeti.externalTensorOfComplex`: its right inverse, from the complex to the real external tensor
  product.
* `TauCeti.contMDiff_externalTensorOfComplex`: the right inverse is a `C^n` bundle map.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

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

variable (V W) in
/-- The map `v ⊗ w ↦ (v ⊗ w - (i v) ⊗ (i w)) / 2` from the complex to the real external tensor
product of two complex vector bundles, at `(x, y)` the map `TauCeti.tensorOfComplex` from
`V x ⊗[ℂ] W y` to `V x ⊗[ℝ] W y`. It is a right inverse of the quotient map
(`TauCeti.externalTensorToComplexCLM_externalTensorOfComplex`). -/
def externalTensorOfComplex (p : M × N) :
    ExternalTensor ℂ V W p →ₗ[ℝ] ExternalTensor ℝ V W p :=
  (tensorOfComplex (V p.1) (W p.2)).restrictScalars ℝ

/-- The map `externalTensorOfComplex` sends `v ⊗ w` to `(v ⊗ w - (i v) ⊗ (i w)) / 2`. -/
theorem externalTensorOfComplex_tmul (p : M × N) (v : V p.1) (w : W p.2) :
    externalTensorOfComplex V W p (v ⊗ₜ[ℂ] w : ExternalTensor ℂ V W p) =
      (2⁻¹ : ℝ) • ((v ⊗ₜ w : ExternalTensor ℝ V W p) -
        ((Complex.I • v) ⊗ₜ (Complex.I • w) : ExternalTensor ℝ V W p)) :=
  tensorOfComplex_tmul v w

/-- The map `externalTensorOfComplex` is a right inverse of the quotient map from the real to the
complex external tensor product. -/
@[simp]
theorem externalTensorToComplexCLM_externalTensorOfComplex (p : M × N)
    (z : ExternalTensor ℂ V W p) :
    externalTensorToComplexCLM V W p (externalTensorOfComplex V W p z) = z :=
  tensorToComplexCLM_tensorOfComplex (A := ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (B := ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p) z

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H (M × N)] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W]
  [VectorBundle ℝ F' W] [VectorBundle ℂ F' W]

/-- **The quotient map from the real to the complex external tensor product is a `C^n` bundle
map**, for every `n` and every model of `M × N`, such as the product model or its Euclidean
variant. -/
theorem contMDiff_externalTensorToComplexCLM :
    ContMDiff I (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℂ F F')) n
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℂ F F')
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] ExternalTensor ℂ V W p) p
        (externalTensorToComplexCLM V W p)) :=
  contMDiff_tensorToComplexCLM (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)

/-- **The right inverse of the quotient map from the real to the complex external tensor product is
a `C^n` bundle map**, for every `n` and every model of `M × N`. -/
theorem contMDiff_externalTensorOfComplex :
    ContMDiff (I.prod 𝓘(ℝ, ProjectiveTensor ℂ F F')) (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F')) n
      (fun p : TotalSpace (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) ↦
        TotalSpace.mk' (ProjectiveTensor ℝ F F') (E := ExternalTensor ℝ V W) p.proj
          (externalTensorOfComplex V W p.proj p.snd)) :=
  contMDiff_tensorOfComplex (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)

end TauCeti
