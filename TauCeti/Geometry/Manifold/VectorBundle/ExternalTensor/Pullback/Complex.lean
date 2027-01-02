/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.RealToComplex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Fiberwise

/-!
# Pullbacks of complex external tensor products along product maps

Let `f : M → B` and `g : N → B'` be `C^n` maps of real manifolds and `V → B`, `W → B'` complex
vector bundles of finite rank. The pullback `(f × g)*(V ⊠ W)` of the complex external tensor product
has the fibre `V (f x) ⊗[ℂ] W (g y)` over `(x, y)`. This file shows that `C^n` families of
complex-linear maps `φ x : V (f x) → V' x` and `ψ y : W (g y) → W' y` have a `C^n` tensor product
`φ x ⊗ ψ y` from `(f × g)*(V ⊠ W)` to `V' ⊠ W'`
(`TauCeti.ExternalTensor.contMDiff_totalSpace_map_pullbackProdMap_complex`). In particular the
identity of the fibres is a `C^n` map from `(f × g)*(V ⊠ W)` to `f*V ⊠ g*W`
(`TauCeti.ExternalTensor.contMDiff_totalSpace_pullbackProdMap_complex`).

For vector bundles over the field of the manifolds this is
`TauCeti.ExternalTensor.contMDiff_totalSpace_map_pullbackProdMap`. The complex case follows from it
for the underlying real bundles: with the quotient map `q : v ⊗ w ↦ v ⊗ w` from the real to the
complex tensor product and its right inverse `σ (v ⊗ w) = (v ⊗ w - (i v) ⊗ (i w)) / 2`, both smooth
bundle maps, `φ ⊗[ℂ] ψ = q ∘ (φ ⊗[ℝ] ψ) ∘ σ`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Chapter 10 (pullbacks and tensor
  products of vector bundles).
-/

public section

open Bundle
open scoped Manifold TensorProduct ContDiff

namespace TauCeti.ExternalTensor

variable {n : ℕ∞ω}
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' HB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners ℝ EB' HB'} {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : B' → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  (f : C^n⟮IM, M; IB, B⟯) (g : C^n⟮IN, N; IB', B'⟯)

/-- For families of complex-linear maps `φ x : V (f x) → V' x` and `ψ y : W (g y) → W' y` of complex
vector bundles over real manifolds inducing `C^n` maps of total spaces, the family `φ x ⊗ ψ y` from
the pullback of the complex external tensor product `V ⊠ W` along `f × g` to `V' ⊠ W'` induces a
`C^n` map of total spaces. -/
theorem contMDiff_totalSpace_map_pullbackProdMap_complex
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {V' : M → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)]
    [∀ x, IsScalarTower ℝ ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
    [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]
    [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℝ F' V']
    [VectorBundle ℂ F' V']
    {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    {W' : N → Type*} [∀ y, AddCommGroup (W' y)] [∀ y, Module ℝ (W' y)] [∀ y, Module ℂ (W' y)]
    [∀ y, IsScalarTower ℝ ℂ (W' y)] [∀ y, TopologicalSpace (W' y)]
    [∀ y, IsTopologicalAddGroup (W' y)] [∀ y, ContinuousSMul ℝ (W' y)]
    [TopologicalSpace (TotalSpace G' W')] [FiberBundle G' W'] [VectorBundle ℝ G' W']
    [VectorBundle ℂ G' W']
    {φ : ∀ x, V (f x) →ₗ[ℂ] V' x} {ψ : ∀ y, W (g y) →ₗ[ℂ] W' y}
    (hφ : ContMDiff (IM.prod 𝓘(ℝ, F)) (IM.prod 𝓘(ℝ, F')) n
      (fun p : TotalSpace F (ContinuousMap.ofClass f *ᵖ V) ↦
        (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace F' V')))
    (hψ : ContMDiff (IN.prod 𝓘(ℝ, G)) (IN.prod 𝓘(ℝ, G')) n
      (fun p : TotalSpace G (ContinuousMap.ofClass g *ᵖ W) ↦
        (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace G' W'))) :
    ContMDiff ((IM.prod IN).prod 𝓘(ℝ, ProjectiveTensor ℂ F G))
      ((IM.prod IN).prod 𝓘(ℝ, ProjectiveTensor ℂ F' G')) n
      (fun p : TotalSpace (ProjectiveTensor ℂ F G)
          ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g) *ᵖ
            (ExternalTensor ℂ V W)) ↦
        (⟨p.proj, TensorProduct.map (φ p.proj.1) (ψ p.proj.2) p.snd⟩ :
          TotalSpace (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W'))) := by
  have hℝ := contMDiff_totalSpace_map_pullbackProdMap f g
    (φ := fun x ↦ (φ x).restrictScalars ℝ) (ψ := fun y ↦ (ψ y).restrictScalars ℝ) hφ hψ
  have hq := (contMDiff_hom_bundle_iff _).1 (contMDiff_externalTensorToComplexCLM
    (I := IM.prod IN) (n := n) (V := V') (W := W') (F := F') (F' := G'))
  -- The fibre of `(f × g)*(V ⊠ W)` over `p` is `V (f p.1) ⊗[ℂ] W (g p.2)` only by definition, so
  -- the naturality of the right inverse is applied to its elements as a term.
  have hσ := Bundle.Pullback.contMDiff_fiberwise_comp (U := ExternalTensor ℝ V' W')
    (φ := fun p ↦ externalTensorOfComplex V W p)
    (contMDiff_externalTensorOfComplex (I := IB.prod IB') (n := n))
    ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g))
    (f.contMDiff.prodMap g.contMDiff)
    (ψ := fun p z ↦ TensorProduct.map ((φ p.1).restrictScalars ℝ) ((ψ p.2).restrictScalars ℝ) z)
    hℝ (θ := fun p z ↦ externalTensorOfComplex V' W' p (TensorProduct.map (φ p.1) (ψ p.2) z))
    fun p z ↦ externalTensorOfComplex_map (p := (f p.1, g p.2)) (q := p) (φ p.1) (ψ p.2) z
  exact (hq.comp hσ).congr fun p ↦ congrArg (TotalSpace.mk p.proj)
    (externalTensorToComplexCLM_externalTensorOfComplex p.proj _).symm

/-- **The pullback of a complex external tensor product along a product map** is the complex
external tensor product of the pullbacks: the identity of the fibres `V (f x) ⊗[ℂ] W (g y)` is a
`C^n` map from the total space of `(f × g)*(V ⊠ W)` to that of `f*V ⊠ g*W`, for complex vector
bundles over real manifolds. -/
theorem contMDiff_totalSpace_pullbackProdMap_complex :
    ContMDiff ((IM.prod IN).prod 𝓘(ℝ, ProjectiveTensor ℂ F G))
      ((IM.prod IN).prod 𝓘(ℝ, ProjectiveTensor ℂ F G)) n
      (fun p : TotalSpace (ProjectiveTensor ℂ F G)
          ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g) *ᵖ
            (ExternalTensor ℂ V W)) ↦
        (⟨p.proj, p.snd⟩ : TotalSpace (ProjectiveTensor ℂ F G)
          (ExternalTensor ℂ (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W)))) := by
  have (x : B) := VectorBundle.isTopologicalAddGroup ℝ F V x
  have (x : B) := VectorBundle.continuousSMul ℝ F V x
  have (y : B') := VectorBundle.isTopologicalAddGroup ℝ G W y
  have (y : B') := VectorBundle.continuousSMul ℝ G W y
  -- The fibres of `(f × g)*(V ⊠ W)` and `f*V ⊠ g*W` are both `V (f x) ⊗[ℂ] W (g y)` only by
  -- definition, so `id ⊗ id = id` is applied to `p.snd` as a term.
  exact (contMDiff_totalSpace_map_pullbackProdMap_complex f g
    (V' := ContinuousMap.ofClass f *ᵖ V) (W' := ContinuousMap.ofClass g *ᵖ W)
    (φ := fun _ ↦ LinearMap.id) (ψ := fun _ ↦ LinearMap.id) contMDiff_id contMDiff_id).congr
    fun p ↦ congrArg (TotalSpace.mk p.proj) (DFunLike.congr_fun TensorProduct.map_id p.snd).symm

end TauCeti.ExternalTensor
