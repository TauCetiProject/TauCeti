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
# External tensor products of bundle maps

Let `V`, `V'` over `M` and `W`, `W'` over `N` be real vector bundles of finite rank. Bundle maps
`A : V → V'` and `B : W → W'` give the bundle map `A ⊠ B` between the external tensor product
bundles `V ⊠ W` and `V' ⊠ W'` over `M × N` (`TauCeti.ExternalTensor`), which over `(x, y)` is the
tensor product `TauCeti.ExternalTensor.mapL (A x) (B y)`, sending `v ⊗ w` to `A x v ⊗ B y w`. It is
the tensor product `TauCeti.bundleTensorMap` of the pullbacks of `A` and `B` to `M × N`, so it is
smooth when `A` and `B` are, for the Euclidean product model `I.prodWithLp J` of `M × N`
(`TauCeti.ExternalTensor.contMDiff_mapL`).

## Main declarations

* `TauCeti.ExternalTensor.contMDiff_mapL`: `A ⊠ B` is smooth when `A` and `B` are.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {V V' : M → Type*} {W W' : N → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, AddCommGroup (W' y)] [∀ y, Module ℝ (W' y)] [∀ y, TopologicalSpace (W' y)]

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  {F G F' G' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [TopologicalSpace (TotalSpace G V')] [FiberBundle G V'] [VectorBundle ℝ G V']
  [ContMDiffVectorBundle ∞ G V' I]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  [TopologicalSpace (TotalSpace G' W')] [FiberBundle G' W'] [VectorBundle ℝ G' W']
  [ContMDiffVectorBundle ∞ G' W' J]
  [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]
  [∀ y, IsTopologicalAddGroup (W' y)] [∀ y, ContinuousSMul ℝ (W' y)]

/-- The external tensor product `A ⊠ B` of smooth bundle maps, which over `(x, y)` is
`TauCeti.ExternalTensor.mapL (A x) (B y)`, is a smooth bundle map from `V ⊠ W` to `V' ⊠ W'`, for
the Euclidean product model of `M × N`. -/
theorem ExternalTensor.contMDiff_mapL {A : ∀ x, V x →L[ℝ] V' x} {B : ∀ y, W y →L[ℝ] W' y}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] V' x) x (A x)))
    (hB : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] G')) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] G') (E := fun y ↦ W y →L[ℝ] W' y) y (B y))) :
    ContMDiff (I.prodWithLp J)
      ((I.prodWithLp J).prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℝ G G')) ∞
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℝ G G')
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] ExternalTensor ℝ V' W' p) p
        (ExternalTensor.mapL (A p.1) (B p.2))) := by
  -- `A ⊠ B` is the tensor product of the pullbacks of `A` and `B` to `M × N`.
  have h (p : M × N) : ExternalTensor.mapL (A p.1) (B p.2) =
      bundleTensorMap (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
        (E₁' := (ContinuousMap.fst : C(M × N, M)) *ᵖ V')
        (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)
        (E₂' := (ContinuousMap.snd : C(M × N, N)) *ᵖ W') (fun p ↦ A p.1) (fun p ↦ B p.2) p :=
    ContinuousLinearMap.coe_injective <| ExternalTensor.linearMap_ext fun v w ↦ by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ExternalTensor.mapL_tmul]
      -- The fibres of the pullbacks are those of `V`, `V'`, `W` and `W'`.
      exact (bundleTensorMap_tmul (𝕜 := ℝ) (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
        (E₁' := (ContinuousMap.fst : C(M × N, M)) *ᵖ V')
        (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)
        (E₂' := (ContinuousMap.snd : C(M × N, N)) *ᵖ W') (fun p ↦ A p.1) (fun p ↦ B p.2) p v w).symm
  simp only [h]
  exact contMDiff_bundleTensorMap
    (Bundle.Pullback.contMDiff_hom_comp (fstWithLp I M J N) hA)
    (Bundle.Pullback.contMDiff_hom_comp (sndWithLp I M J N) hB)

end TauCeti
