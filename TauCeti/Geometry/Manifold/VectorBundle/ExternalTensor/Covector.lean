/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom

/-!
# External tensor products of covector fields

Let `V` over `M` and `W` over `N` be real vector bundles of finite rank. Covector fields `α` of `V`
and `β` of `W`, that is sections of `V* = Hom(V, ℝ)` and `W*`, give the covector field `α ⊠ β` of
the external tensor product bundle `V ⊠ W` over `M × N` (`TauCeti.ExternalTensor`), sending
`v ⊗ w ∈ V x ⊗ W y` to `α x v * β y w` (`TauCeti.externalTensorCovector`,
`TauCeti.externalTensorCovector_tmul`). At each point it is the map of
`TauCeti.ExternalTensor.liftMul` (`TauCeti.externalTensorCovector_eq_liftMul`). It is the tensor
product of covector fields `TauCeti.bundleTensorCovector` of the pullbacks of `V` and `W` to
`M × N`, so it is smooth when `α` and `β` are, for the Euclidean product model `I.prodWithLp J` of
`M × N` (`TauCeti.contMDiff_externalTensorCovector`).

## Main declarations

* `TauCeti.externalTensorCovector`: the covector field `α ⊠ β` of `V ⊠ W`.
* `TauCeti.contMDiff_externalTensorCovector`: `α ⊠ β` is smooth when `α` and `β` are.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]

/-- The **external tensor product of covector fields** `α` of `V` and `β` of `W`: the covector
field of `V ⊠ W` sending `v ⊗ w ∈ V x ⊗ W y` to `α x v * β y w`. -/
def externalTensorCovector (α : ∀ x, V x →L[ℝ] Trivial M ℝ x)
    (β : ∀ y, W y →L[ℝ] Trivial N ℝ y) (p : M × N) :
    ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p :=
  bundleTensorCovector (V := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (W := (ContinuousMap.snd : C(M × N, N)) *ᵖ W) (fun p ↦ α p.1) (fun p ↦ β p.2) p

/-- `α ⊠ β` sends the pure tensor `v ⊗ w ∈ V x ⊗ W y` to `α x v * β y w`. -/
@[simp]
theorem externalTensorCovector_tmul (α : ∀ x, V x →L[ℝ] Trivial M ℝ x)
    (β : ∀ y, W y →L[ℝ] Trivial N ℝ y) (p : M × N) (v : V p.1) (w : W p.2) :
    externalTensorCovector α β p (v ⊗ₜ w : ExternalTensor ℝ V W p) = α p.1 v * β p.2 w :=
  bundleTensorCovector_tmul (V := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (W := (ContinuousMap.snd : C(M × N, N)) *ᵖ W) _ _ p v w

/-- At each point, the external tensor product of covector fields is the map
`v ⊗ w ↦ α x v * β y w` of `TauCeti.ExternalTensor.liftMul`. -/
theorem externalTensorCovector_eq_liftMul (α : ∀ x, V x →L[ℝ] Trivial M ℝ x)
    (β : ∀ y, W y →L[ℝ] Trivial N ℝ y) (p : M × N) :
    externalTensorCovector α β p = ExternalTensor.liftMul (A := ℝ) (α p.1) (β p.2) := by
  -- Both sides take the value `α v * β w` on pure tensors `v ⊗ w` of `V p.1 ⊗ W p.2`.
  have key (v : V p.1) (w : W p.2) :
      externalTensorCovector α β p (v ⊗ₜ[ℝ] w : ExternalTensor ℝ V W p) =
        ExternalTensor.liftMul (A := ℝ) (α p.1) (β p.2) (v ⊗ₜ[ℝ] w) := by
    rw [externalTensorCovector_tmul, ExternalTensor.liftMul_tmul]
  exact ContinuousLinearMap.coe_injective <| TensorProduct.ext' key

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' W J]

/-- The external tensor product of smooth covector fields is a smooth covector field of `V ⊠ W`,
for the Euclidean product model of `M × N`. -/
theorem contMDiff_externalTensorCovector {α : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    {β : ∀ y, W y →L[ℝ] Trivial N ℝ y}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
    (hβ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (β y))) :
    ContMDiff (I.prodWithLp J) ((I.prodWithLp J).prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p) p
        (externalTensorCovector α β p)) :=
  contMDiff_bundleTensorCovector (V := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (W := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)
    (Bundle.Pullback.contMDiff_dual_comp (fstWithLp I M J N) hα)
    (Bundle.Pullback.contMDiff_dual_comp (sndWithLp I M J N) hβ)

end TauCeti
