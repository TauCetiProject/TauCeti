/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian
public import TauCeti.Topology.VectorBundle.IsometricAction

/-!
# Products of isometric actions on external tensor products

Let a group `G` act on a space `M` and isometrically on a Hermitian (or Riemannian) vector bundle
`V → M`, and a group `H` act on `N` and isometrically on `W → N`
(`TauCeti.IsometricBundleAction`). Then `G × H` acts on `M × N` coordinatewise (the independent
product action of `TauCeti.IndependentProd`), and isometrically on the external tensor product
`V ⊠ W`: the pair `(g, h)` maps the fibre `V x ⊗ W y` to the fibre `V (g • x) ⊗ W (h • y)` by the
tensor product of the two fibre isometries
(`TauCeti.IsometricBundleAction.externalTensor`). This is the action of `G × H` on the sections of
`V ⊠ W` under which the product of a `G`-equivariant operator on `V` and an `H`-equivariant
operator on `W` is equivariant.

The fibre maps of the product action are continuous in charts because, in the trivializations of
`V ⊠ W` induced by trivializations of `V` and `W`, they read as the tensor products of the chart
expressions of the two factors (`TauCeti.IsContinuousBundleMap.externalTensor`).

## Main definitions

* `TauCeti.ExternalTensor.mapL`: the tensor product `f ⊗ g` of continuous linear maps between
  fibres of `V` and of `W`, a continuous linear map between fibres of `V ⊠ W`.
* `TauCeti.ExternalTensor.mapIsometry`: the same for linear isometries.
* `TauCeti.IsometricBundleAction.externalTensor`: the action of `G × H` on `V ⊠ W`.

## Main results

* `TauCeti.ExternalTensor.continuousLinearMapAt_comp_mapL_comp_symmL`: in induced
  trivializations, the chart expression of `f ⊗ g` is the tensor product of those of `f` and `g`.
* `TauCeti.IsContinuousBundleMap.externalTensor`: the tensor product of two bundle maps continuous
  in charts is continuous in charts.
* `TauCeti.IsometricBundleAction.externalTensor_apply_tmul`: the pair `(g, h)` acts on a pure
  tensor `v ⊗ w` by `Φ g v ⊗ Ψ h w`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the action of `G × H` on the external tensor product of a `G`-bundle and an
  `H`-bundle).
-/

public section

noncomputable section

open Bundle Set
open scoped TensorProduct TauCeti.IndependentProd

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
  [∀ x, FiniteDimensional 𝕜 (V x)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace 𝕜 (W y)]
  [∀ y, FiniteDimensional 𝕜 (W y)]

namespace ExternalTensor

/-- The tensor product `f ⊗ g` of continuous linear maps between fibres of `V` and between fibres
of `W`, a continuous linear map between fibres of `V ⊠ W`. It is continuous because the fibres of
`V ⊠ W` carry their module topology. -/
def mapL {p q : M × N} (f : V p.1 →L[𝕜] V q.1) (g : W p.2 →L[𝕜] W q.2) :
    ExternalTensor 𝕜 V W p →L[𝕜] ExternalTensor 𝕜 V W q where
  toLinearMap := TensorProduct.map (f : V p.1 →ₗ[𝕜] V q.1) (g : W p.2 →ₗ[𝕜] W q.2)
  cont := IsModuleTopology.continuous_of_linearMap _

omit [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)] in
/-- `f ⊗ g` maps `v ⊗ w` to `f v ⊗ g w`. -/
@[simp]
theorem mapL_tmul {p q : M × N} (f : V p.1 →L[𝕜] V q.1) (g : W p.2 →L[𝕜] W q.2) (v : V p.1)
    (w : W p.2) :
    mapL f g (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) = (f v ⊗ₜ[𝕜] g w : ExternalTensor 𝕜 V W q) :=
  TensorProduct.map_tmul ..

/-- The tensor product `f ⊗ g` of linear isometries between fibres of `V` and between fibres of
`W`, a linear isometry between fibres of `V ⊠ W` for their tensor product metrics. -/
def mapIsometry {p q : M × N} (f : V p.1 →ₗᵢ[𝕜] V q.1) (g : W p.2 →ₗᵢ[𝕜] W q.2) :
    ExternalTensor 𝕜 V W p →ₗᵢ[𝕜] ExternalTensor 𝕜 V W q :=
  { TensorProduct.map f.toLinearMap g.toLinearMap with
    norm_map' := TensorProduct.norm_map f g }

/-- `f ⊗ g` maps `v ⊗ w` to `f v ⊗ g w`. -/
@[simp]
theorem mapIsometry_tmul {p q : M × N} (f : V p.1 →ₗᵢ[𝕜] V q.1) (g : W p.2 →ₗᵢ[𝕜] W q.2)
    (v : V p.1) (w : W p.2) :
    mapIsometry f g (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W p) =
      (f v ⊗ₜ[𝕜] g w : ExternalTensor 𝕜 V W q) :=
  TensorProduct.map_tmul ..

/-- As a continuous linear map, the tensor product of two linear isometries is their tensor
product as continuous linear maps. -/
@[simp]
theorem toContinuousLinearMap_mapIsometry {p q : M × N} (f : V p.1 →ₗᵢ[𝕜] V q.1)
    (g : W p.2 →ₗᵢ[𝕜] W q.2) :
    (mapIsometry f g).toContinuousLinearMap =
      mapL f.toContinuousLinearMap g.toContinuousLinearMap :=
  ContinuousLinearMap.coe_injective (TensorProduct.ext' fun _ _ ↦ rfl)

omit [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)] in
/-- **Tensor products of maps between equal fibres.** For linear maps `f` and `f'` into `V x` from
the fibres over two equal points `p.1 = p'.1`, which agree on vectors that are equal up to the
equality of the points, and likewise `g` and `g'` into `W y`, the tensor products `f ⊗ g` and
`f' ⊗ g'` agree on tensors that are equal up to the equality `p = p'`. -/
theorem map_eq_map_of_heq {p p' q : M × N} (hp : p = p') {f : V p.1 →ₗ[𝕜] V q.1}
    {f' : V p'.1 →ₗ[𝕜] V q.1} {g : W p.2 →ₗ[𝕜] W q.2} {g' : W p'.2 →ₗ[𝕜] W q.2}
    (hf : ∀ v v', HEq v v' → f v = f' v') (hg : ∀ w w', HEq w w' → g w = g' w')
    {z : ExternalTensor 𝕜 V W p} {z' : ExternalTensor 𝕜 V W p'} (hz : HEq z z') :
    (TensorProduct.map f g z : ExternalTensor 𝕜 V W q) = TensorProduct.map f' g' z' := by
  subst hp
  obtain rfl : f = f' := LinearMap.ext fun v ↦ hf v v HEq.rfl
  obtain rfl : g = g' := LinearMap.ext fun w ↦ hg w w HEq.rfl
  rw [eq_of_heq hz]

end ExternalTensor

section Continuity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

omit [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)] in
/-- **Chart expressions of tensor products.** In the trivializations of `V ⊠ W` induced by
trivializations of `V` and `W`, the chart expression of the tensor product `f ⊗ g` of maps between
fibres is the tensor product of the chart expressions of `f` and `g`. -/
theorem ExternalTensor.continuousLinearMapAt_comp_mapL_comp_symmL
    (t₁ t₁' : Trivialization F (π F V)) [MemTrivializationAtlas t₁] [MemTrivializationAtlas t₁']
    (t₂ t₂' : Trivialization F' (π F' W)) [MemTrivializationAtlas t₂]
    [MemTrivializationAtlas t₂'] {p q : M × N} (hp : p ∈ t₁.baseSet ×ˢ t₂.baseSet)
    (hq : q ∈ t₁'.baseSet ×ˢ t₂'.baseSet) (f : V p.1 →L[𝕜] V q.1) (g : W p.2 →L[𝕜] W q.2) :
    ((t₁'.externalTensor 𝕜 t₂').continuousLinearMapAt 𝕜 q).comp
        ((ExternalTensor.mapL f g).comp ((t₁.externalTensor 𝕜 t₂).symmL 𝕜 p)) =
      ProjectiveTensor.mapL ((t₁'.continuousLinearMapAt 𝕜 q.1).comp (f.comp (t₁.symmL 𝕜 p.1)))
        ((t₂'.continuousLinearMapAt 𝕜 q.2).comp (g.comp (t₂.symmL 𝕜 p.2))) := by
  refine ProjectiveTensor.continuousLinearMap_ext fun a b ↦ ?_
  have he : p ∈ (t₁.externalTensor 𝕜 t₂).baseSet := by rwa [Trivialization.baseSet_externalTensor]
  have he' : q ∈ (t₁'.externalTensor 𝕜 t₂').baseSet := by
    rwa [Trivialization.baseSet_externalTensor]
  simp only [ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ he,
    Trivialization.externalTensor_symm_apply_tmul hp, ExternalTensor.mapL_tmul,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ he',
    Trivialization.externalTensor_apply_mk_tmul hq, ProjectiveTensor.mapL_tmul,
    Trivialization.symmL_apply _ hp.1, Trivialization.symmL_apply _ hp.2,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hq.1,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hq.2]

/-- **Tensor products of bundle maps.** If `A x : V (ψ x) →L V x` and `B y : W (ψ' y) →L W y` are
bundle maps continuous in charts, covering `ψ : M → M` and `ψ' : N → N`, so is their tensor
product `A x ⊗ B y : (V ⊠ W) (ψ x, ψ' y) →L (V ⊠ W) (x, y)`, covering `Prod.map ψ ψ'`. -/
theorem IsContinuousBundleMap.externalTensor {ψ : M → M} {ψ' : N → N}
    {A : ∀ x, V (ψ x) →L[𝕜] V x} {B : ∀ y, W (ψ' y) →L[𝕜] W y}
    (hA : IsContinuousBundleMap 𝕜 F F ψ A) (hB : IsContinuousBundleMap 𝕜 F' F' ψ' B) :
    IsContinuousBundleMap 𝕜 (ProjectiveTensor 𝕜 F F') (ProjectiveTensor 𝕜 F F')
      (E := ExternalTensor 𝕜 V W) (E' := ExternalTensor 𝕜 V W) (Prod.map ψ ψ')
      fun p ↦ ExternalTensor.mapL (A p.1) (B p.2) := by
  refine isContinuousBundleMap_iff.2 fun e _ e' _ v ↦ ?_
  -- Atlas trivializations of `V ⊠ W` are induced by atlas trivializations of `V` and `W`, where
  -- the chart expression of `A ⊗ B` is the tensor product of those of `A` and `B`.
  obtain ⟨t₁, _, t₂, _, rfl⟩ := ExternalTensor.exists_eq_externalTensor e
  obtain ⟨t₁', _, t₂', _, rfl⟩ := ExternalTensor.exists_eq_externalTensor e'
  have h₁ : ContinuousOn
      (fun x ↦ (t₁'.continuousLinearMapAt 𝕜 x).comp ((A x).comp (t₁.symmL 𝕜 (ψ x))))
      (ψ ⁻¹' t₁.baseSet ∩ t₁'.baseSet) :=
    continuousOn_clm_apply.2 (isContinuousBundleMap_iff.1 hA t₁ t₁')
  have h₂ : ContinuousOn
      (fun y ↦ (t₂'.continuousLinearMapAt 𝕜 y).comp ((B y).comp (t₂.symmL 𝕜 (ψ' y))))
      (ψ' ⁻¹' t₂.baseSet ∩ t₂'.baseSet) :=
    continuousOn_clm_apply.2 (isContinuousBundleMap_iff.1 hB t₂ t₂')
  have hU : Prod.map ψ ψ' ⁻¹' (t₁.externalTensor 𝕜 t₂).baseSet ∩
      (t₁'.externalTensor 𝕜 t₂').baseSet =
        (ψ ⁻¹' t₁.baseSet ∩ t₁'.baseSet) ×ˢ (ψ' ⁻¹' t₂.baseSet ∩ t₂'.baseSet) := by
    ext p
    simp only [Trivialization.baseSet_externalTensor, mem_inter_iff, mem_preimage, Prod.map_fst,
      Prod.map_snd, mem_prod]
    tauto
  rw [hU]
  refine ((((ProjectiveTensor.mapLBilinear 𝕜 F F F' F').continuous.comp_continuousOn
    (h₁.comp continuousOn_fst fun p hp ↦ (mem_prod.1 hp).1)).clm_apply
      (h₂.comp continuousOn_snd fun p hp ↦ (mem_prod.1 hp).2)).clm_apply
        (continuousOn_const (c := v))).congr fun p hp ↦ ?_
  obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hp
  simp only [Function.comp_apply, ProjectiveTensor.mapLBilinear_apply]
  exact DFunLike.congr_fun (ExternalTensor.continuousLinearMapAt_comp_mapL_comp_symmL t₁ t₁' t₂ t₂'
    (p := Prod.map ψ ψ' p) ⟨hx, hy⟩ ⟨hx', hy'⟩ (A p.1) (B p.2)) v

end Continuity

namespace IsometricBundleAction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]

/-- **The product of isometric actions on an external tensor product.** Isometric actions `Φ` of
`G` on `V → M` and `Ψ` of `H` on `W → N` give the isometric action of `G × H` on `V ⊠ W`, covering
the coordinatewise action on `M × N`, in which `(g, h)` maps the fibre over `(g⁻¹ • x, h⁻¹ • y)` to
the fibre over `(x, y)` by `Φ g x ⊗ Ψ h y`. -/
def externalTensor (Φ : IsometricBundleAction 𝕜 F V G) (Ψ : IsometricBundleAction 𝕜 F' W H) :
    IsometricBundleAction 𝕜 (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) (G × H) where
  toFun g p := ExternalTensor.mapIsometry (Φ g.1 p.1) (Ψ g.2 p.2)
  map_one' s p := by
    refine (ExternalTensor.map_eq_map_of_heq (q := p) (f' := LinearMap.id) (g' := LinearMap.id)
      (by rw [inv_one, one_smul]) (fun _ _ ↦ Φ.apply_one_eq_of_heq p.1)
      (fun _ _ ↦ Ψ.apply_one_eq_of_heq p.2) (congr_arg_heq s (by rw [inv_one, one_smul]))).trans ?_
    rw [TensorProduct.map_id]
    rfl
  map_mul' g h s p := by
    refine (ExternalTensor.map_eq_map_of_heq (q := p)
      (f' := (Φ g.1 p.1).toLinearMap ∘ₗ (Φ h.1 (g.1⁻¹ • p.1)).toLinearMap)
      (g' := (Ψ g.2 p.2).toLinearMap ∘ₗ (Ψ h.2 (g.2⁻¹ • p.2)).toLinearMap)
      (by rw [mul_inv_rev, mul_smul])
      (fun _ _ hv ↦ Φ.apply_mul_eq_of_heq g.1 h.1 p.1 hv)
      (fun _ _ hw ↦ Ψ.apply_mul_eq_of_heq g.2 h.2 p.2 hw)
      (congr_arg_heq s (by rw [mul_inv_rev, mul_smul]))).trans ?_
    rw [TensorProduct.map_comp]
    rfl
  isContinuousBundleMap' g := by
    have h := (Φ.isContinuousBundleMap g.1).externalTensor (Ψ.isContinuousBundleMap g.2)
    simp only [← ExternalTensor.toContinuousLinearMap_mapIsometry] at h
    exact h

/-- The pair `(g, h)` acts on a pure tensor `v ⊗ w` by `Φ g v ⊗ Ψ h w`. -/
@[simp]
theorem externalTensor_apply_tmul (Φ : IsometricBundleAction 𝕜 F V G)
    (Ψ : IsometricBundleAction 𝕜 F' W H) (g : G × H) (p : M × N) (v : V (g.1⁻¹ • p.1))
    (w : W (g.2⁻¹ • p.2)) :
    Φ.externalTensor Ψ g p (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W (g⁻¹ • p)) =
      (Φ g.1 p.1 v ⊗ₜ[𝕜] Ψ g.2 p.2 w : ExternalTensor 𝕜 V W p) :=
  ExternalTensor.mapIsometry_tmul ..

end IsometricBundleAction

end TauCeti
