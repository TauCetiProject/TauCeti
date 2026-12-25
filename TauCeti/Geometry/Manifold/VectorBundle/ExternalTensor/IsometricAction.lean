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

* `TauCeti.IsometricBundleAction.externalTensor`: the action of `G × H` on `V ⊠ W`.

## Main results

* `TauCeti.ExternalTensor.continuousLinearMapAt_comp_mapL_comp_symmL`: in induced
  trivializations, the chart expression of `f ⊗ g` is the tensor product of those of `f` and `g`.
* `TauCeti.IsContinuousBundleMap.externalTensor`: the tensor product of two bundle maps continuous
  in charts is continuous in charts.
* `TauCeti.IsometricBundleAction.externalTensor_apply`: the pair `(g, h)` acts on a fibre by
  `Φ g x ⊗ Ψ h y` (`TauCeti.ExternalTensor.mapIsometry`).
* `TauCeti.IsometricBundleAction.externalTensor_apply_tmul`: the pair `(g, h)` acts on a pure
  tensor `v ⊗ w` by `Φ g v ⊗ Ψ h w`.
* `TauCeti.IsometricBundleAction.externalTensor_apply_eq_map` and
  `TauCeti.IsometricBundleAction.map_linearIsometryEquiv_symm_externalTensor_apply`: the pair
  `(g, h)` acts on a fibre by the algebraic tensor product `Φ g x ⊗ Ψ h y`, which the tensor
  product of the inverse fibre maps inverts.
* `TauCeti.IsometricBundleAction.mapL_apply_eq_externalTensor_apply` and
  `TauCeti.IsometricBundleAction.mapL_apply_eq_externalTensor_inv_apply`: tensor products of fibre
  maps that move sections as the factor actions do, read from points only propositionally equal to
  `g⁻¹ • p`, move sections of `V ⊠ W` as the product action does.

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

section Continuity

variable {M' N' : Type*} [TopologicalSpace M'] [TopologicalSpace N']
  {V' : M' → Type*} [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace 𝕜 (V' x)]
  [∀ x, FiniteDimensional 𝕜 (V' x)]
  {W' : N' → Type*} [∀ y, NormedAddCommGroup (W' y)] [∀ y, InnerProductSpace 𝕜 (W' y)]
  [∀ y, FiniteDimensional 𝕜 (W' y)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ V)] [FiberBundle F₁ V] [VectorBundle 𝕜 F₁ V]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ V')] [FiberBundle F₂ V'] [VectorBundle 𝕜 F₂ V']
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [FiniteDimensional 𝕜 G₁]
  [TopologicalSpace (TotalSpace G₁ W)] [FiberBundle G₁ W] [VectorBundle 𝕜 G₁ W]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂] [FiniteDimensional 𝕜 G₂]
  [TopologicalSpace (TotalSpace G₂ W')] [FiberBundle G₂ W'] [VectorBundle 𝕜 G₂ W']

omit [∀ x, FiniteDimensional 𝕜 (V x)] [∀ y, FiniteDimensional 𝕜 (W y)]
  [∀ x, FiniteDimensional 𝕜 (V' x)] [∀ y, FiniteDimensional 𝕜 (W' y)] in
/-- **Chart expressions of tensor products.** In the trivializations of `V ⊠ W` and `V' ⊠ W'`
induced by trivializations of the factors, the chart expression of the tensor product `f ⊗ g` of
maps between fibres is the tensor product of the chart expressions of `f` and `g`. -/
theorem ExternalTensor.continuousLinearMapAt_comp_mapL_comp_symmL
    (t₁ : Trivialization F₁ (π F₁ V)) [MemTrivializationAtlas t₁]
    (t₁' : Trivialization F₂ (π F₂ V')) [MemTrivializationAtlas t₁']
    (t₂ : Trivialization G₁ (π G₁ W)) [MemTrivializationAtlas t₂]
    (t₂' : Trivialization G₂ (π G₂ W')) [MemTrivializationAtlas t₂'] {p : M × N} {q : M' × N'}
    (hp : p ∈ t₁.baseSet ×ˢ t₂.baseSet) (hq : q ∈ t₁'.baseSet ×ˢ t₂'.baseSet)
    (f : V p.1 →L[𝕜] V' q.1) (g : W p.2 →L[𝕜] W' q.2) :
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

/-- **Tensor products of bundle maps.** If `A x : V (ψ x) →L V' x` and `B y : W (ψ' y) →L W' y`
are bundle maps continuous in charts, covering `ψ : M' → M` and `ψ' : N' → N`, so is their tensor
product `A x ⊗ B y : (V ⊠ W) (ψ x, ψ' y) →L (V' ⊠ W') (x, y)`, covering `Prod.map ψ ψ'`. -/
theorem IsContinuousBundleMap.externalTensor {ψ : M' → M} {ψ' : N' → N}
    {A : ∀ x, V (ψ x) →L[𝕜] V' x} {B : ∀ y, W (ψ' y) →L[𝕜] W' y}
    (hA : IsContinuousBundleMap 𝕜 F₁ F₂ ψ A) (hB : IsContinuousBundleMap 𝕜 G₁ G₂ ψ' B) :
    IsContinuousBundleMap 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ProjectiveTensor 𝕜 F₂ G₂)
      (E := ExternalTensor 𝕜 V W) (E' := ExternalTensor 𝕜 V' W') (Prod.map ψ ψ')
      fun p ↦ ExternalTensor.mapL (A p.1) (B p.2) := by
  refine isContinuousBundleMap_iff.2 fun e _ e' _ v ↦ ?_
  -- Atlas trivializations of `V ⊠ W` and `V' ⊠ W'` are induced by atlas trivializations of the
  -- factors, where the chart expression of `A ⊗ B` is the tensor product of those of `A` and `B`.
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
  refine ((((ProjectiveTensor.mapLBilinear 𝕜 F₁ F₂ G₁ G₂).continuous.comp_continuousOn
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
    simp only [ExternalTensor.mapIsometry_apply]
    refine (ExternalTensor.map_eq_map_of_heq (q := p) (f' := LinearMap.id) (g' := LinearMap.id)
      (by rw [inv_one, one_smul]) (fun _ _ ↦ Φ.apply_one_eq_of_heq p.1)
      (fun _ _ ↦ Ψ.apply_one_eq_of_heq p.2) (congr_arg_heq s (by rw [inv_one, one_smul]))).trans ?_
    rw [TensorProduct.map_id]
    -- `LinearMap.id_apply` up to the identification of the fibre of `V ⊠ W` with the tensor
    -- product of the pullback fibres, which `rw` does not see through.
    exact LinearMap.id_apply _
  map_mul' g h s p := by
    simp only [ExternalTensor.mapIsometry_apply]
    refine (ExternalTensor.map_eq_map_of_heq (q := p)
      (f' := (Φ g.1 p.1).toLinearMap ∘ₗ (Φ h.1 (g.1⁻¹ • p.1)).toLinearMap)
      (g' := (Ψ g.2 p.2).toLinearMap ∘ₗ (Ψ h.2 (g.2⁻¹ • p.2)).toLinearMap)
      (by rw [mul_inv_rev, mul_smul])
      (fun _ _ hv ↦ Φ.apply_mul_eq_of_heq g.1 h.1 p.1 hv)
      (fun _ _ hw ↦ Ψ.apply_mul_eq_of_heq g.2 h.2 p.2 hw)
      (congr_arg_heq s (by rw [mul_inv_rev, mul_smul]))).trans ?_
    rw [TensorProduct.map_comp]
    -- `ExternalTensor.mapIsometry_apply` after `LinearMap.comp_apply`, up to the identification
    -- of the fibre of `V ⊠ W` with the tensor product of the pullback fibres, which `rw` does not
    -- see through.
    exact (ExternalTensor.mapIsometry_apply (p := (g.1⁻¹ • p.1, g.2⁻¹ • p.2)) (Φ g.1 p.1)
      (Ψ g.2 p.2) _).symm
  isContinuousBundleMap' g := by
    have h := (Φ.isContinuousBundleMap g.1).externalTensor (Ψ.isContinuousBundleMap g.2)
    simp only [← ExternalTensor.toContinuousLinearMap_mapIsometry] at h
    exact h

/-- The pair `(g, h)` acts on the fibre over `(g⁻¹ • x, h⁻¹ • y)` by `Φ g x ⊗ Ψ h y`. -/
theorem externalTensor_apply (Φ : IsometricBundleAction 𝕜 F V G)
    (Ψ : IsometricBundleAction 𝕜 F' W H) (g : G × H) (p : M × N) :
    Φ.externalTensor Ψ g p = ExternalTensor.mapIsometry (Φ g.1 p.1) (Ψ g.2 p.2) :=
  (rfl)

/-- The pair `(g, h)` acts on a pure tensor `v ⊗ w` by `Φ g v ⊗ Ψ h w`. -/
@[simp]
theorem externalTensor_apply_tmul (Φ : IsometricBundleAction 𝕜 F V G)
    (Ψ : IsometricBundleAction 𝕜 F' W H) (g : G × H) (p : M × N) (v : V (g.1⁻¹ • p.1))
    (w : W (g.2⁻¹ • p.2)) :
    Φ.externalTensor Ψ g p (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W (g⁻¹ • p)) =
      (Φ g.1 p.1 v ⊗ₜ[𝕜] Ψ g.2 p.2 w : ExternalTensor 𝕜 V W p) :=
  ExternalTensor.mapIsometry_tmul ..

/-- The fibre map of the external tensor product of two isometric actions is the algebraic tensor
product of their fibre maps. -/
theorem externalTensor_apply_eq_map (Φ : IsometricBundleAction 𝕜 F V G)
    (Ψ : IsometricBundleAction 𝕜 F' W H) (g : G × H) (p : M × N)
    (u : ExternalTensor 𝕜 V W (g⁻¹ • p)) :
    Φ.externalTensor Ψ g p u =
      (TensorProduct.map (Φ g.1 p.1).toLinearMap (Ψ g.2 p.2).toLinearMap :
        ExternalTensor 𝕜 V W (g⁻¹ • p) →ₗ[𝕜] ExternalTensor 𝕜 V W p) u := by
  rw [externalTensor_apply]
  exact ExternalTensor.mapIsometry_apply (p := (g.1⁻¹ • p.1, g.2⁻¹ • p.2)) (q := p)
    (Φ g.1 p.1) (Ψ g.2 p.2) u

/-- The algebraic tensor product of the inverses of the fibre maps of `Φ` and `Ψ`
(`TauCeti.IsometricBundleAction.linearIsometryEquiv`) inverts the fibre map of their external
tensor product. -/
theorem map_linearIsometryEquiv_symm_externalTensor_apply (Φ : IsometricBundleAction 𝕜 F V G)
    (Ψ : IsometricBundleAction 𝕜 F' W H) (g : G × H) (p : M × N)
    (u : ExternalTensor 𝕜 V W (g⁻¹ • p)) :
    (TensorProduct.map (Φ.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap
        (Ψ.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap :
        ExternalTensor 𝕜 V W p →ₗ[𝕜] ExternalTensor 𝕜 V W (g⁻¹ • p))
      (Φ.externalTensor Ψ g p u) = u := by
  rw [externalTensor_apply_eq_map]
  have h₁ : (Φ.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap ∘ₗ
      (Φ g.1 p.1).toLinearMap = LinearMap.id :=
    LinearMap.ext (Φ.linearIsometryEquiv_symm_apply_apply g.1 p.1)
  have h₂ : (Ψ.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap ∘ₗ
      (Ψ g.2 p.2).toLinearMap = LinearMap.id :=
    LinearMap.ext (Ψ.linearIsometryEquiv_symm_apply_apply g.2 p.2)
  have h := TensorProduct.map_comp (Φ.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap
    (Ψ.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap (Φ g.1 p.1).toLinearMap
    (Ψ g.2 p.2).toLinearMap
  rw [h₁, h₂, TensorProduct.map_id] at h
  exact (DFunLike.congr_fun h u).symm

section ForallSection

variable {u : G → M → M} {u' : H → N → N}

/-- Tensor products of fibre maps `A g x : V(u g x) → V x` and `C h y : W(u' h y) → W y` that move
sections as `Φ` and `Ψ` do move sections of `V ⊠ W` as the product action of `G × H` does. -/
theorem mapL_apply_eq_externalTensor_apply (Φ : IsometricBundleAction 𝕜 F V G)
    (Ψ : IsometricBundleAction 𝕜 F' W H) {A : ∀ g x, V (u g x) →L[𝕜] V x}
    {C : ∀ h y, W (u' h y) →L[𝕜] W y} (hu : ∀ g x, u g x = g⁻¹ • x)
    (hu' : ∀ h y, u' h y = h⁻¹ • y)
    (hA : ∀ g (s : ∀ x, V x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x)))
    (hC : ∀ h (s : ∀ y, W y) y, C h y (s (u' h y)) = Ψ h y (s (h⁻¹ • y)))
    (g : G × H) (p : M × N) (t : ∀ q, ExternalTensor 𝕜 V W q) :
    ExternalTensor.mapL (p := (u g.1 p.1, u' g.2 p.2)) (q := p) (A g.1 p.1) (C g.2 p.2)
        (t (u g.1 p.1, u' g.2 p.2)) =
      Φ.externalTensor Ψ g p (t (g⁻¹ • p)) := by
  have hp : ((u g.1 p.1, u' g.2 p.2) : M × N) = g⁻¹ • p := Prod.ext (hu g.1 p.1) (hu' g.2 p.2)
  rw [ExternalTensor.mapL_apply, externalTensor_apply, ExternalTensor.mapIsometry_apply]
  exact ExternalTensor.map_eq_map_of_heq hp
    (fun _ _ h ↦ Φ.apply_eq_of_heq_of_forall_section hu hA g.1 p.1 h)
    (fun _ _ h ↦ Ψ.apply_eq_of_heq_of_forall_section hu' hC g.2 p.2 h)
    (congr_arg_heq t hp)

/-- Tensor products of fibre maps `B g x : V x → V(u g x)` and `D h y : W y → W(u' h y)` that move
sections as `Φ` and `Ψ` move them by `g⁻¹` and `h⁻¹` move sections of `V ⊠ W` as the product
action of `(g, h)⁻¹` does. -/
theorem mapL_apply_eq_externalTensor_inv_apply (Φ : IsometricBundleAction 𝕜 F V G)
    (Ψ : IsometricBundleAction 𝕜 F' W H) {B : ∀ g x, V x →L[𝕜] V (u g x)}
    {D : ∀ h y, W y →L[𝕜] W (u' h y)} (hu : ∀ g x, u g x = g⁻¹ • x)
    (hu' : ∀ h y, u' h y = h⁻¹ • y)
    (hB : ∀ g (s : ∀ x, V x) x, B g x (s x) = Φ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (hD : ∀ h (s : ∀ y, W y) y, D h y (s y) = Ψ h⁻¹ (u' h y) (s (h⁻¹⁻¹ • u' h y)))
    (g : G × H) (p : M × N) (t : ∀ q, ExternalTensor 𝕜 V W q) :
    ExternalTensor.mapL (p := p) (q := (u g.1 p.1, u' g.2 p.2)) (B g.1 p.1) (D g.2 p.2) (t p) =
      Φ.externalTensor Ψ g⁻¹ (u g.1 p.1, u' g.2 p.2) (t (g⁻¹⁻¹ • (u g.1 p.1, u' g.2 p.2))) := by
  have hp : p = g⁻¹⁻¹ • ((u g.1 p.1, u' g.2 p.2) : M × N) := by
    rw [show ((u g.1 p.1, u' g.2 p.2) : M × N) = g⁻¹ • p from Prod.ext (hu g.1 p.1) (hu' g.2 p.2),
      inv_inv, smul_inv_smul]
  rw [ExternalTensor.mapL_apply, externalTensor_apply, ExternalTensor.mapIsometry_apply]
  exact ExternalTensor.map_eq_map_of_heq hp
    (fun _ _ h ↦ Φ.apply_eq_of_heq_of_forall_section' hu hB g.1 p.1 h)
    (fun _ _ h ↦ Ψ.apply_eq_of_heq_of_forall_section' hu' hD g.2 p.2 h)
    (congr_arg_heq t hp)

end ForallSection

end IsometricBundleAction

end TauCeti
