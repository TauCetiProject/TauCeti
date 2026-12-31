/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom
import TauCeti.Topology.FiberBundle.TotalSpace

/-!
# External tensor products of bundle maps

Let `V`, `V'` over `M` and `W`, `W'` over `N` be vector bundles of finite rank over a complete
nontrivially normed field `𝕜`. Bundle maps
`A : V → V'` and `B : W → W'` give the bundle map `A ⊠ B` between the external tensor product
bundles `V ⊠ W` and `V' ⊠ W'` over `M × N` (`TauCeti.ExternalTensor`), which over `(x, y)` is the
tensor product `TauCeti.ExternalTensor.mapL (A x) (B y)`, sending `v ⊗ w` to `A x v ⊗ B y w`. It is
the tensor product `TauCeti.bundleTensorMap` of the pullbacks of `A` and `B` to `M × N`, so it is
`C^n` when `A` and `B` are, for every model of `M × N` for which the two projections are `C^n`
(`TauCeti.ExternalTensor.contMDiff_mapL_of_contMDiff_fst_snd`), in particular for the Euclidean
product model `I.prodWithLp J` (`TauCeti.ExternalTensor.contMDiff_mapL`). For the product model
`I.prod J` this is also stated for families of linear maps inducing `C^n` maps of total spaces
(`TauCeti.ExternalTensor.contMDiff_totalSpace_map`).

## Main declarations

* `TauCeti.ExternalTensor.contMDiff_mapL_of_contMDiff_fst_snd`: `A ⊠ B` is `C^n` when `A` and
  `B` are, for any model of `M × N` with `C^n` projections.
* `TauCeti.ExternalTensor.contMDiff_mapL`: the same for the Euclidean product model.
* `TauCeti.ExternalTensor.contMDiff_totalSpace_map`: the same for maps of total spaces and the
  product model `I.prod J`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {V V' : M → Type*} {W W' : N → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)] [∀ x, TopologicalSpace (V' x)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, AddCommGroup (W' y)] [∀ y, Module 𝕜 (W' y)] [∀ y, TopologicalSpace (W' y)]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [ChartedSpace H' N] {n : ℕ∞ω}
  {F G F' G' : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  [NormedAddCommGroup G'] [NormedSpace 𝕜 G'] [FiniteDimensional 𝕜 G']
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [TopologicalSpace (TotalSpace G V')] [FiberBundle G V'] [VectorBundle 𝕜 G V']
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [TopologicalSpace (TotalSpace G' W')] [FiberBundle G' W'] [VectorBundle 𝕜 G' W']
  [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul 𝕜 (V' x)]
  [∀ y, IsTopologicalAddGroup (W' y)] [∀ y, ContinuousSMul 𝕜 (W' y)]

/-- The external tensor product `A ⊠ B` of `C^n` bundle maps is a `C^n` bundle map from `V ⊠ W` to
`V' ⊠ W'`, for every model of `M × N` for which the two projections are `C^n`. -/
theorem ExternalTensor.contMDiff_mapL_of_contMDiff_fst_snd {EP : Type*} [NormedAddCommGroup EP]
    [NormedSpace 𝕜 EP] {IP : ModelWithCorners 𝕜 EP (ModelProd H H')}
    (hfst : ContMDiff IP I n (Prod.fst : M × N → M))
    (hsnd : ContMDiff IP J n (Prod.snd : M × N → N))
    {A : ∀ x, V x →L[𝕜] V' x} {B : ∀ y, W y →L[𝕜] W' y}
    (hA : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun x ↦ V x →L[𝕜] V' x) x (A x)))
    (hB : ContMDiff J (J.prod 𝓘(𝕜, F' →L[𝕜] G')) n
      (fun y ↦ TotalSpace.mk' (F' →L[𝕜] G') (E := fun y ↦ W y →L[𝕜] W' y) y (B y))) :
    ContMDiff IP (IP.prod 𝓘(𝕜, ProjectiveTensor 𝕜 F F' →L[𝕜] ProjectiveTensor 𝕜 G G')) n
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F F' →L[𝕜] ProjectiveTensor 𝕜 G G')
        (E := fun p ↦ ExternalTensor 𝕜 V W p →L[𝕜] ExternalTensor 𝕜 V' W' p) p
        (ExternalTensor.mapL (A p.1) (B p.2))) := by
  let fst : C(M × N, M) := ContinuousMap.fst
  let snd : C(M × N, N) := ContinuousMap.snd
  -- `A ⊠ B` is the tensor product of the pullbacks of `A` and `B` to `M × N`.
  have h (p : M × N) : ExternalTensor.mapL (A p.1) (B p.2) =
      bundleTensorMap (E₁ := fst *ᵖ V) (E₁' := fst *ᵖ V') (E₂ := snd *ᵖ W) (E₂' := snd *ᵖ W')
        (fun p ↦ A p.1) (fun p ↦ B p.2) p :=
    ContinuousLinearMap.coe_injective <| ExternalTensor.linearMap_ext fun v w ↦ by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ExternalTensor.mapL_tmul]
      -- The fibres of the pullbacks are those of `V`, `V'`, `W` and `W'`.
      exact (bundleTensorMap_tmul (𝕜 := 𝕜) (E₁ := fst *ᵖ V) (E₁' := fst *ᵖ V')
        (E₂ := snd *ᵖ W) (E₂' := snd *ᵖ W') (fun p ↦ A p.1) (fun p ↦ B p.2) p v w).symm
  simp only [h]
  -- The pullbacks of `A` and `B` are `C^n` sections of the pullbacks of the Hom bundles, which
  -- are the Hom bundles of the pullbacks.
  have hA' := (Bundle.Pullback.contMDiff_homEquiv_symm fst).comp
    ((Bundle.Pullback.contMDiff_mk_iff fst hfst).2 (hA.comp hfst))
  have hB' := (Bundle.Pullback.contMDiff_homEquiv_symm snd).comp
    ((Bundle.Pullback.contMDiff_mk_iff snd hsnd).2 (hB.comp hsnd))
  simp only [Function.comp_def, Bundle.Pullback.homEquiv_symm_apply] at hA' hB'
  exact contMDiff_bundleTensorMap hA' hB'

/-- The external tensor product `A ⊠ B` of `C^n` bundle maps, which over `(x, y)` is
`TauCeti.ExternalTensor.mapL (A x) (B y)`, is a `C^n` bundle map from `V ⊠ W` to `V' ⊠ W'`, for
the Euclidean product model of `M × N`. -/
theorem ExternalTensor.contMDiff_mapL {A : ∀ x, V x →L[𝕜] V' x} {B : ∀ y, W y →L[𝕜] W' y}
    (hA : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun x ↦ V x →L[𝕜] V' x) x (A x)))
    (hB : ContMDiff J (J.prod 𝓘(𝕜, F' →L[𝕜] G')) n
      (fun y ↦ TotalSpace.mk' (F' →L[𝕜] G') (E := fun y ↦ W y →L[𝕜] W' y) y (B y))) :
    ContMDiff (I.prodWithLp J)
      ((I.prodWithLp J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F F' →L[𝕜] ProjectiveTensor 𝕜 G G')) n
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F F' →L[𝕜] ProjectiveTensor 𝕜 G G')
        (E := fun p ↦ ExternalTensor 𝕜 V W p →L[𝕜] ExternalTensor 𝕜 V' W' p) p
        (ExternalTensor.mapL (A p.1) (B p.2))) :=
  -- The projections are `C^n` for the Euclidean product model.
  ExternalTensor.contMDiff_mapL_of_contMDiff_fst_snd
    ((WithLp.prodContinuousLinearEquiv 2 𝕜 E E').symm.contMDiff_transContinuousLinearEquiv_left.2
      contMDiff_fst)
    ((WithLp.prodContinuousLinearEquiv 2 𝕜 E E').symm.contMDiff_transContinuousLinearEquiv_left.2
      contMDiff_snd) hA hB

/-- **External tensor products of families of fibre maps.** If the families of linear maps
`φ x : V x → V' x` and `ψ y : W y → W' y` induce `C^n` maps of total spaces, then so does the family
`φ x ⊗ ψ y` from `V ⊠ W` to `V' ⊠ W'`, for the product model of `M × N`. -/
theorem ExternalTensor.contMDiff_totalSpace_map {φ : ∀ x, V x →ₗ[𝕜] V' x}
    {ψ : ∀ y, W y →ₗ[𝕜] W' y}
    (hφ : ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, G)) n
      (fun p : TotalSpace F V ↦ TotalSpace.mk' G p.proj (φ p.proj p.snd)))
    (hψ : ContMDiff (J.prod 𝓘(𝕜, F')) (J.prod 𝓘(𝕜, G')) n
      (fun p : TotalSpace F' W ↦ TotalSpace.mk' G' p.proj (ψ p.proj p.snd))) :
    ContMDiff ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F F'))
      ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 G G')) n
      (fun p : TotalSpace (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) ↦
        TotalSpace.mk' (ProjectiveTensor 𝕜 G G') (E := ExternalTensor 𝕜 V' W') p.proj
          (TensorProduct.map (φ p.proj.1) (ψ p.proj.2) p.snd)) := by
  -- The members of the two families are continuous, so the families are sections of Hom bundles.
  have hA := (contMDiff_hom_bundle_iff (fiberCLM φ hφ.continuous)).2
    (by simpa only [fiberCLM_apply] using hφ)
  have hB := (contMDiff_hom_bundle_iff (fiberCLM ψ hψ.continuous)).2
    (by simpa only [fiberCLM_apply] using hψ)
  simpa only [ExternalTensor.mapL_apply, toLinearMap_fiberCLM] using
    (contMDiff_hom_bundle_iff _).1
      (ExternalTensor.contMDiff_mapL_of_contMDiff_fst_snd contMDiff_fst contMDiff_snd hA hB)

end TauCeti
