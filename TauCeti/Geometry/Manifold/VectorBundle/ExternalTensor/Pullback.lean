/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Map
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.Basic

/-!
# Pullbacks of external tensor products along product maps

Let `V → B` and `W → B'` be finite-rank vector bundles and `f : M → B`, `g : N → B'` be
`C^n` maps. The pullback `(f × g)*(V ⊠ W)` of the external tensor product along the product map
and the external tensor product `f*V ⊠ g*W` of the pullbacks are bundles over `M × N` with the same
fibre `V (f x) ⊗ W (g y)` over `(x, y)`. This file shows that the identity of these fibres is a
`C^n` map of total spaces, in both directions
(`TauCeti.ExternalTensor.contMDiff_totalSpace_pullbackProdMap`,
`TauCeti.ExternalTensor.contMDiff_totalSpace_pullbackProdMap_symm`), so the two total spaces are
the same `C^n` manifold. In the trivializations induced by trivializations of `V` and `W`, both
read a pure tensor `v ⊗ w` as `t v ⊗ t' w`, so the identity has identity coordinates.

This identification is what lets an operation on the pullbacks `f*V` and `g*W`, such as the external
tensor product of functionals on their tests, be compared with the corresponding operation on
`V ⊠ W` pulled back along `f × g`. In particular, `C^n` families of linear maps `V (f x) → V' x` and
`W (g y) → W' y` have a `C^n` tensor product out of `(f × g)*(V ⊠ W)`
(`TauCeti.ExternalTensor.contMDiff_totalSpace_map_pullbackProdMap`).

## Main results

* `TauCeti.ExternalTensor.contMDiff_totalSpace_pullbackProdMap`: the identity
  `(f × g)*(V ⊠ W) → f*V ⊠ g*W` is `C^n` on total spaces.
* `TauCeti.ExternalTensor.contMDiff_totalSpace_pullbackProdMap_symm`: so is its inverse.
* `TauCeti.ExternalTensor.contMDiff_totalSpace_map_pullbackProdMap`: tensor products of families of
  linear maps out of `f*V` and `g*W`, as a family out of `(f × g)*(V ⊠ W)`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Chapter 10 (pullbacks and tensor
  products of vector bundles).
-/

public noncomputable section

open Bundle Set Filter
open scoped Manifold TensorProduct ContDiff Topology

namespace TauCeti.ExternalTensor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {n : WithTop ℕ∞}
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {IN : ModelWithCorners 𝕜 EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' HB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : B' → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  (f : C^n⟮IM, M; IB, B⟯) (g : C^n⟮IN, N; IB', B'⟯)

/-- Over the product of the preimages of the base sets of atlas trivializations `t` of `V` and
`t'` of `W`, the trivialization of `(f × g)*(V ⊠ W)` pulled back from `t ⊠ t'` and the
trivialization of `f*V ⊠ g*W` induced by the pullbacks of `t` and `t'` give a vector the same
coordinates. -/
private theorem snd_pullback_externalTensor_eq (t : Trivialization F (π F V))
    [MemTrivializationAtlas t] (t' : Trivialization G (π G W)) [MemTrivializationAtlas t']
    (t₁ : Trivialization F (π F (ContinuousMap.ofClass f *ᵖ V))) [MemTrivializationAtlas t₁]
    (t₂ : Trivialization G (π G (ContinuousMap.ofClass g *ᵖ W))) [MemTrivializationAtlas t₂]
    (ht₁ : t₁ = t.pullback (ContinuousMap.ofClass f))
    (ht₂ : t₂ = t'.pullback (ContinuousMap.ofClass g))
    {q : M × N} (hq : q ∈ (f ⁻¹' t.baseSet) ×ˢ (g ⁻¹' t'.baseSet))
    (z : ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g) *ᵖ
      (ExternalTensor 𝕜 V W)) q) :
    (t₁.externalTensor 𝕜 t₂ ⟨q, z⟩).2 =
      ((t.externalTensor 𝕜 t').pullback
        ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g)) ⟨q, z⟩).2 := by
  subst ht₁ ht₂
  have hq' : q ∈ (t.pullback (ContinuousMap.ofClass f)).baseSet ×ˢ
      (t'.pullback (ContinuousMap.ofClass g)).baseSet := hq
  have hfg : (f q.1, g q.2) ∈ t.baseSet ×ˢ t'.baseSet := hq
  -- Both sides are linear in `z`, so it suffices to compare them on pure tensors.
  have hT := Trivialization.coe_linearMapAt_of_mem (R := 𝕜)
    ((t.pullback (ContinuousMap.ofClass f)).externalTensor 𝕜
      (t'.pullback (ContinuousMap.ofClass g)))
    (b := q) (by rwa [Trivialization.baseSet_externalTensor])
  have hS := Trivialization.coe_linearMapAt_of_mem (R := 𝕜)
    ((t.externalTensor 𝕜 t').pullback
      ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g))) (b := q)
    (show (f q.1, g q.2) ∈ (t.externalTensor 𝕜 t').baseSet by
      rwa [Trivialization.baseSet_externalTensor])
  -- Both read `v ⊗ w` as `t v ⊗ t' w`.
  have hL (v : V (f q.1)) (w : W (g q.2)) :
      ((t.pullback (ContinuousMap.ofClass f)).externalTensor 𝕜
        (t'.pullback (ContinuousMap.ofClass g))
          ⟨q, (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 (ContinuousMap.ofClass f *ᵖ V)
            (ContinuousMap.ofClass g *ᵖ W) q)⟩).2 =
        ProjectiveTensor.mk ((t ⟨f q.1, v⟩).2 ⊗ₜ[𝕜] (t' ⟨g q.2, w⟩).2) :=
    -- The pulled-back trivializations read `v` and `w` as `t` and `t'` do at `f q.1` and `g q.2`.
    congrArg Prod.snd (Trivialization.externalTensor_apply_mk_tmul hq' v w)
  have hR (v : V (f q.1)) (w : W (g q.2)) :
      ((t.externalTensor 𝕜 t').pullback
        ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g))
          ⟨q, (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W (f q.1, g q.2))⟩).2 =
        ProjectiveTensor.mk ((t ⟨f q.1, v⟩).2 ⊗ₜ[𝕜] (t' ⟨g q.2, w⟩).2) :=
    congrArg Prod.snd (Trivialization.externalTensor_apply_mk_tmul hfg v w)
  rw [← congrFun hT z, ← congrFun hS z]
  induction z using TensorProduct.inductionOn with
  | tmul v w => exact (congrFun hT _).trans ((hL v w).trans ((hR v w).symm.trans
      (congrFun hS _).symm))
  | add z z' hz hz' => exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans
      (map_add _ z z').symm)

/-- Near the base point `q₀`, the preferred trivializations of `f*V ⊠ g*W` and of
`(f × g)*(V ⊠ W)` at `q₀` give a vector the same coordinates. -/
private theorem eventually_snd_trivializationAt_eq (q₀ : M × N) :
    ∀ᶠ q in 𝓝 q₀, ∀ z : ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g) *ᵖ
        (ExternalTensor 𝕜 V W)) q,
      (trivializationAt (ProjectiveTensor 𝕜 F G)
        (ExternalTensor 𝕜 (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W)) q₀
          ⟨q, z⟩).2 =
        (trivializationAt (ProjectiveTensor 𝕜 F G)
          ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g) *ᵖ
            (ExternalTensor 𝕜 V W)) q₀ ⟨q, z⟩).2 := by
  have hU : (f ⁻¹' (trivializationAt F V (f q₀.1)).baseSet) ×ˢ
      (g ⁻¹' (trivializationAt G W (g q₀.2)).baseSet) ∈ 𝓝 q₀ :=
    prod_mem_nhds
      ((trivializationAt F V (f q₀.1)).open_baseSet.preimage f.contMDiff.continuous |>.mem_nhds
        (mem_baseSet_trivializationAt F V (f q₀.1)))
      ((trivializationAt G W (g q₀.2)).open_baseSet.preimage g.contMDiff.continuous |>.mem_nhds
        (mem_baseSet_trivializationAt G W (g q₀.2)))
  -- The preferred trivializations of pullbacks are the pullbacks of the preferred ones.
  have h : trivializationAt (ProjectiveTensor 𝕜 F G)
      ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g) *ᵖ (ExternalTensor 𝕜 V W)) q₀ =
        (trivializationAt (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) (f q₀.1, g q₀.2)).pullback
          ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g)) :=
    FiberBundle.pullback_trivializationAt' _ q₀
  filter_upwards [hU] with q hq z
  rw [ExternalTensor.trivializationAt_eq, h, ExternalTensor.trivializationAt_eq]
  exact snd_pullback_externalTensor_eq f g _ _ _ _
    (FiberBundle.pullback_trivializationAt' _ q₀.1)
    (FiberBundle.pullback_trivializationAt' _ q₀.2) hq z

/-- **The pullback of an external tensor product along a product map** is the external tensor
product of the pullbacks: the identity of the fibres `V (f x) ⊗ W (g y)` is a `C^n` map from the
total space of `(f × g)*(V ⊠ W)` to that of `f*V ⊠ g*W`. Its inverse is `C^n` as well
(`TauCeti.ExternalTensor.contMDiff_totalSpace_pullbackProdMap_symm`). -/
theorem contMDiff_totalSpace_pullbackProdMap :
    ContMDiff ((IM.prod IN).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      ((IM.prod IN).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G)) n
      (fun p : TotalSpace (ProjectiveTensor 𝕜 F G)
          ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g) *ᵖ (ExternalTensor 𝕜 V W)) ↦
        (⟨p.proj, p.snd⟩ : TotalSpace (ProjectiveTensor 𝕜 F G)
          (ExternalTensor 𝕜 (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W)))) := by
  -- In the preferred trivializations at each base point, the map has identity coordinates.
  refine Bundle.contMDiff_totalSpace_of_eventuallyEq (h := id) (contMDiff_proj _) contMDiff_id
    fun p ↦ ?_
  filter_upwards [(FiberBundle.continuous_proj (ProjectiveTensor 𝕜 F G) _).continuousAt.eventually
    (eventually_snd_trivializationAt_eq (𝕜 := 𝕜) (F := F) (G := G) (V := V) (W := W) f g
      p.proj)] with q hq
  exact hq q.snd

/-- The inverse of the identification of `(f × g)*(V ⊠ W)` with `f*V ⊠ g*W`
(`TauCeti.ExternalTensor.contMDiff_totalSpace_pullbackProdMap`) is `C^n` on total spaces. -/
theorem contMDiff_totalSpace_pullbackProdMap_symm :
    ContMDiff ((IM.prod IN).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      ((IM.prod IN).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G)) n
      (fun p : TotalSpace (ProjectiveTensor 𝕜 F G)
          (ExternalTensor 𝕜 (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W)) ↦
        (⟨p.proj, p.snd⟩ : TotalSpace (ProjectiveTensor 𝕜 F G)
          ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g) *ᵖ
            (ExternalTensor 𝕜 V W)))) := by
  -- In the preferred trivializations at each base point, the map has identity coordinates.
  refine Bundle.contMDiff_totalSpace_of_eventuallyEq (h := id) (contMDiff_proj _) contMDiff_id
    fun p ↦ ?_
  filter_upwards [(FiberBundle.continuous_proj (ProjectiveTensor 𝕜 F G) _).continuousAt.eventually
    (eventually_snd_trivializationAt_eq (𝕜 := 𝕜) (F := F) (G := G) (V := V) (W := W) f g
      p.proj)] with q hq
  exact (hq q.snd).symm

/-- For families of linear maps `φ x : V (f x) → V' x` and `ψ y : W (g y) → W' y` inducing `C^n`
maps of total spaces, the family `φ x ⊗ ψ y` from the pullback of `V ⊠ W` along `f × g` to `V' ⊠ W'`
induces a `C^n` map of total spaces. -/
theorem contMDiff_totalSpace_map_pullbackProdMap
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
    {V' : M → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)]
    [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
    [∀ x, ContinuousSMul 𝕜 (V' x)] [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V']
    [VectorBundle 𝕜 F' V']
    {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G'] [FiniteDimensional 𝕜 G']
    {W' : N → Type*} [∀ y, AddCommGroup (W' y)] [∀ y, Module 𝕜 (W' y)]
    [∀ y, TopologicalSpace (W' y)] [∀ y, IsTopologicalAddGroup (W' y)]
    [∀ y, ContinuousSMul 𝕜 (W' y)] [TopologicalSpace (TotalSpace G' W')] [FiberBundle G' W']
    [VectorBundle 𝕜 G' W']
    {φ : ∀ x, (ContinuousMap.ofClass f *ᵖ V) x →ₗ[𝕜] V' x}
    {ψ : ∀ y, (ContinuousMap.ofClass g *ᵖ W) y →ₗ[𝕜] W' y}
    (hφ : ContMDiff (IM.prod 𝓘(𝕜, F)) (IM.prod 𝓘(𝕜, F')) n
      (fun p : TotalSpace F (ContinuousMap.ofClass f *ᵖ V) ↦
        (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace F' V')))
    (hψ : ContMDiff (IN.prod 𝓘(𝕜, G)) (IN.prod 𝓘(𝕜, G')) n
      (fun p : TotalSpace G (ContinuousMap.ofClass g *ᵖ W) ↦
        (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace G' W'))) :
    ContMDiff ((IM.prod IN).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      ((IM.prod IN).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F' G')) n
      (fun p : TotalSpace (ProjectiveTensor 𝕜 F G)
          ((ContinuousMap.ofClass f).prodMap (ContinuousMap.ofClass g) *ᵖ (ExternalTensor 𝕜 V W)) ↦
        (⟨p.proj, (TensorProduct.map (φ p.proj.1) (ψ p.proj.2) :
            V (f p.proj.1) ⊗[𝕜] W (g p.proj.2) →ₗ[𝕜] V' p.proj.1 ⊗[𝕜] W' p.proj.2) p.snd⟩ :
          TotalSpace (ProjectiveTensor 𝕜 F' G') (ExternalTensor 𝕜 V' W'))) :=
  (contMDiff_totalSpace_map hφ hψ).comp (contMDiff_totalSpace_pullbackProdMap f g)

end TauCeti.ExternalTensor
