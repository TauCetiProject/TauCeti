/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.RealToComplex
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# From real to complex external tensor products of complex vector bundles

Let `V` over `M` and `W` over `N` be complex vector bundles of finite rank over real manifolds. The
fibre of their real external tensor product over `(x, y)` is `V x ⊗[ℝ] W y` and that of their
complex one is `V x ⊗[ℂ] W y`. This file provides the quotient map

`q : V x ⊗[ℝ] W y → V x ⊗[ℂ] W y`, `v ⊗ w ↦ v ⊗ w`

between them (`TauCeti.externalTensorToComplexCLM`), which is `TauCeti.tensorToComplexCLM` for the
pullbacks of `V` and `W` to `M × N`, and shows that it is complex-linear in each factor of a pure
tensor and a `C^n` bundle map for every `n`, for the Euclidean product model of `M × N`
(`TauCeti.contMDiff_externalTensorToComplexCLM`).

## Main declarations

* `TauCeti.externalTensorToComplexCLM`: the quotient map from the real to the complex external
  tensor product.
* `TauCeti.contMDiff_externalTensorToComplexCLM`: it is a `C^n` bundle map.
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

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' N] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W]
  [VectorBundle ℝ F' W] [VectorBundle ℂ F' W]

/-- **The quotient map from the real to the complex external tensor product is a `C^n` bundle
map**, for the Euclidean product model of `M × N` and every `n`. -/
theorem contMDiff_externalTensorToComplexCLM :
    ContMDiff (I.prodWithLp J) ((I.prodWithLp J).prod
        𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℂ F F')) n
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℂ F F')
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] ExternalTensor ℂ V W p) p
        (externalTensorToComplexCLM V W p)) :=
  contMDiff_tensorToComplexCLM (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)

end TauCeti
