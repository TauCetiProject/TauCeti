/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.IsometricAction
public import TauCeti.Topology.VectorBundle.IsometricAction.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Prod

/-!
# Smooth families of tensor products of fibre maps

Let `V → M`, `V' → M'`, `W → N` and `W' → N'` be vector bundles over `𝕜 = ℝ` or `ℂ` with
inner-product fibres, and let `A p : V (a p) → V' (c p)` and `B p : W (b p) → W' (d p)` be families
of `𝕜`-linear maps between fibres, parametrized by the points `p` of a real manifold `P`. Call such
a family *smooth in trivializations* when, for all trivializations `t` and `t'` of the atlases and
every vector `v` of the model fibre, `p ↦ t' (A p (t⁻¹ v))` is smooth where it is defined. This file
shows that the tensor products `A p ⊗ B p : (V ⊠ W) (a p, b p) → (V' ⊠ W') (c p, d p)` then form a
family smooth in the trivializations of the external tensor products
(`TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL`).

The main application is to products of group actions. Let `G` act on `M` and on `V → M` through
fibre maps `Φ g x : V (g⁻¹ x) → V x`, and `H` act on `N` and on `W → N` through
`Ψ h y : W (h⁻¹ y) → W y`. Then `G × H` acts on `M × N` and on `V ⊠ W` through
`Φ g x ⊗ Ψ h y`. When the actions of `G` and `H` are smooth in trivializations jointly in the group
element and the point, so is that of `G × H`, jointly on `(G × H) × (M × N)`, with `M × N` charted
by products of charts (`TauCeti.prodEuclideanChartedSpace`). This is stated in the two shapes in
which an action enters the Haar averaging of pseudodifferential operators: with the fibre maps
ending at the given point
(`TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod`) and starting at it
(`TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod'`). The smoothness of
the moved base point on `M × N` is `TauCeti.contMDiff_prodMk_uncurry_prodEuclideanChartedSpace`.

The same holds for the componentwise action on Whitney sums `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁` of external tensor
products (`TauCeti.IsometricBundleAction.prod`), between which the external product of two
elliptic symbols acts: componentwise tensor products of fibre maps that move sections as the factor
actions do move sections as this action does
(`TauCeti.IsometricBundleAction.prodMap_mapL_apply_eq_prod_externalTensor_apply`), and they are
smooth in trivializations when the factors are
(`TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_prodMap_mapL_symmL`).

## Main results

* `TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL`: tensor products of
  families of fibre maps smooth in trivializations are smooth in trivializations.
* `TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod` and
  `TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod'`: the product of two
  actions smooth in trivializations is smooth in trivializations.
* `TauCeti.IsometricBundleAction.prodMap_mapL_apply_eq_prod_externalTensor_apply` and
  `TauCeti.IsometricBundleAction.prodMap_mapL_apply_eq_prod_externalTensor_inv_apply`: componentwise
  tensor products of fibre maps move sections of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁` as the product action does.
* `TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_prodMap_mapL_symmL` and
  `TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_prodMap_mapL_symmL'`: they are smooth in
  the trivializations of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁` when the factors are.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the action of `G × H` on the external tensor product of a `G`-bundle and an
  `H`-bundle).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct TauCeti.IndependentProd

namespace TauCeti

namespace ExternalTensor

variable {𝕜 : Type*} [RCLike 𝕜]

variable {M N M' N' : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace M']
  [TopologicalSpace N']
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace 𝕜 (W y)]
  {V' : M' → Type*} [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace 𝕜 (V' x)]
  {W' : N' → Type*} [∀ y, NormedAddCommGroup (W' y)] [∀ y, InnerProductSpace 𝕜 (W' y)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ V)] [FiberBundle F₁ V] [VectorBundle 𝕜 F₁ V]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  [NormedSpace ℝ F₂] [IsScalarTower ℝ 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ V')] [FiberBundle F₂ V'] [VectorBundle 𝕜 F₂ V']
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [FiniteDimensional 𝕜 G₁]
  [TopologicalSpace (TotalSpace G₁ W)] [FiberBundle G₁ W] [VectorBundle 𝕜 G₁ W]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂] [FiniteDimensional 𝕜 G₂]
  [NormedSpace ℝ G₂] [IsScalarTower ℝ 𝕜 G₂]
  [TopologicalSpace (TotalSpace G₂ W')] [FiberBundle G₂ W'] [VectorBundle 𝕜 G₂ W']
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {k : ℕ∞ω}

/-- **Tensor products of smooth families of fibre maps.** Let `A p : V (a p) → V' (c p)` and
`B p : W (b p) → W' (d p)` be families of linear maps between fibres, parametrized by a real
manifold `P` and smooth in trivializations: for atlas trivializations `t`, `t'` and a vector `v` of
the model fibre, `p ↦ t' (A p (t⁻¹ v))` is `C^k` where `a p` and `c p` lie in the base sets, and
likewise for `B`. Then the tensor products
`A p ⊗ B p : (V ⊠ W) (a p, b p) → (V' ⊠ W') (c p, d p)` are smooth in the trivializations of the
external tensor products in the same sense. -/
theorem contMDiffOn_continuousLinearMapAt_mapL_symmL {a : P → M} {b : P → N} {c : P → M'}
    {d : P → N'} {A : ∀ p, V (a p) →L[𝕜] V' (c p)} {B : ∀ p, W (b p) →L[𝕜] W' (d p)}
    (hA : ∀ (t : Trivialization F₁ (π F₁ V)) [MemTrivializationAtlas t]
      (t' : Trivialization F₂ (π F₂ V')) [MemTrivializationAtlas t'] (v : F₁),
        ContMDiffOn IP 𝓘(ℝ, F₂) k
          (fun p ↦ t'.continuousLinearMapAt 𝕜 (c p) (A p (t.symmL 𝕜 (a p) v)))
          {p | a p ∈ t.baseSet ∧ c p ∈ t'.baseSet})
    (hB : ∀ (t : Trivialization G₁ (π G₁ W)) [MemTrivializationAtlas t]
      (t' : Trivialization G₂ (π G₂ W')) [MemTrivializationAtlas t'] (w : G₁),
        ContMDiffOn IP 𝓘(ℝ, G₂) k
          (fun p ↦ t'.continuousLinearMapAt 𝕜 (d p) (B p (t.symmL 𝕜 (b p) w)))
          {p | b p ∈ t.baseSet ∧ d p ∈ t'.baseSet})
    (e : Trivialization (ProjectiveTensor 𝕜 F₁ G₁)
      (π (ProjectiveTensor 𝕜 F₁ G₁) (ExternalTensor 𝕜 V W))) [MemTrivializationAtlas e]
    (e' : Trivialization (ProjectiveTensor 𝕜 F₂ G₂)
      (π (ProjectiveTensor 𝕜 F₂ G₂) (ExternalTensor 𝕜 V' W'))) [MemTrivializationAtlas e']
    (z : ProjectiveTensor 𝕜 F₁ G₁) [NormedSpace ℝ (ProjectiveTensor 𝕜 F₂ G₂)]
    [IsScalarTower ℝ 𝕜 (ProjectiveTensor 𝕜 F₂ G₂)] :
    ContMDiffOn IP 𝓘(ℝ, ProjectiveTensor 𝕜 F₂ G₂) k
      (fun p ↦ e'.continuousLinearMapAt 𝕜 (c p, d p)
        (mapL (p := (a p, b p)) (q := (c p, d p)) (A p) (B p) (e.symmL 𝕜 (a p, b p) z)))
      {p | (a p, b p) ∈ e.baseSet ∧ (c p, d p) ∈ e'.baseSet} := by
  -- Atlas trivializations of `V ⊠ W` and `V' ⊠ W'` are induced by atlas trivializations of the
  -- factors, where the chart expression of `A p ⊗ B p` is the tensor product of those of `A p`
  -- and `B p`.
  obtain ⟨t₁, _, t₂, _, rfl⟩ := exists_eq_externalTensor e
  obtain ⟨t₁', _, t₂', _, rfl⟩ := exists_eq_externalTensor e'
  set X : P → F₁ →L[𝕜] F₂ := fun p ↦
    (t₁'.continuousLinearMapAt 𝕜 (c p)).comp ((A p).comp (t₁.symmL 𝕜 (a p)))
  set Y : P → G₁ →L[𝕜] G₂ := fun p ↦
    (t₂'.continuousLinearMapAt 𝕜 (d p)).comp ((B p).comp (t₂.symmL 𝕜 (b p)))
  set s : Set P := {p | (a p, b p) ∈ (t₁.externalTensor 𝕜 t₂).baseSet ∧
    (c p, d p) ∈ (t₁'.externalTensor 𝕜 t₂').baseSet}
  have hX (v : F₁) : ContMDiffOn IP 𝓘(ℝ, F₂) k (fun p ↦ X p v) s :=
    (hA t₁ t₁' v).mono fun p hp ↦ by
      simp only [s, mem_ofPred_eq, Trivialization.baseSet_externalTensor, mem_prod] at hp
      exact ⟨hp.1.1, hp.2.1⟩
  have hY (w : G₁) : ContMDiffOn IP 𝓘(ℝ, G₂) k (fun p ↦ Y p w) s :=
    (hB t₂ t₂' w).mono fun p hp ↦ by
      simp only [s, mem_ofPred_eq, Trivialization.baseSet_externalTensor, mem_prod] at hp
      exact ⟨hp.1.2, hp.2.2⟩
  -- The tensor product of the chart expressions is smooth on every tensor, by induction on it:
  -- on a pure tensor `v ⊗ w` it is `X p v ⊗ Y p w`, the image of a smooth pair under the
  -- (real-)bilinear map `⊗`.
  have hXY : ContMDiffOn IP 𝓘(ℝ, ProjectiveTensor 𝕜 F₂ G₂) k
      (fun p ↦ ProjectiveTensor.mapL (X p) (Y p) z) s := by
    obtain ⟨z⟩ := z
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      have h : ∀ p, ProjectiveTensor.mapL (X p) (Y p) ⟨v ⊗ₜ[𝕜] w⟩ =
          (ProjectiveTensor.tmulL 𝕜 F₂ G₂).bilinearRestrictScalars ℝ ℝ (X p v) (Y p w) :=
        fun p ↦ by
          rw [ContinuousLinearMap.bilinearRestrictScalars_apply,
            ContinuousLinearMap.coe_restrictScalars', ProjectiveTensor.tmulL_apply,
            ← ProjectiveTensor.mapL_tmul]
      simp only [h]
      exact (((ProjectiveTensor.tmulL 𝕜 F₂ G₂).bilinearRestrictScalars ℝ ℝ).contMDiff
        |>.comp_contMDiffOn (hX v)).clm_apply (hY w)
    | add z₁ z₂ h₁ h₂ =>
      simp only [ProjectiveTensor.mk_add, map_add]
      exact h₁.add h₂
  refine hXY.congr fun p hp ↦ ?_
  simp only [s, mem_ofPred_eq, Trivialization.baseSet_externalTensor] at hp
  have h := DFunLike.congr_fun (continuousLinearMapAt_comp_mapL_comp_symmL t₁ t₁' t₂ t₂'
    (p := (a p, b p)) (q := (c p, d p)) hp.1 hp.2 (A p) (B p)) z
  simp only [ContinuousLinearMap.comp_apply] at h
  exact h

section Action

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace 𝕜 (W y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {EH HH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [TopologicalSpace HH]
  {IH : ModelWithCorners ℝ EH HH} {H : Type*} [TopologicalSpace H] [ChartedSpace HH H]
  {k : ℕ∞ω} {u : G → M → M} {u' : H → N → N}

/-- **Products of actions smooth in trivializations.** Let `G` and `H` act on `V → M` and
`W → N` through fibre maps `Φ g x : V (u g x) → V x` and `Ψ h y : W (u' h y) → W y`, smooth in
trivializations jointly in `(g, x)` and in `(h, y)`. Then the fibre maps
`Φ g x ⊗ Ψ h y : (V ⊠ W) (u g x, u' h y) → (V ⊠ W) (x, y)` of the product action of `G × H` on
`V ⊠ W` are smooth in trivializations jointly in `((g, h), (x, y))`, for `M × N` charted by
products of charts. -/
theorem contMDiffOn_continuousLinearMapAt_mapL_symmL_prod
    {Φ : ∀ g x, V (u g x) →L[𝕜] V x} {Ψ : ∀ h y, W (u' h y) →L[𝕜] W y}
    (hΦ : ∀ (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
      (t' : Trivialization F (π F V)) [MemTrivializationAtlas t'] (v : F),
        ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, F) k
          (fun p : G × M ↦ t'.continuousLinearMapAt 𝕜 p.2 (Φ p.1 p.2 (t.symmL 𝕜 (u p.1 p.2) v)))
          {p | p.2 ∈ t'.baseSet ∧ u p.1 p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization F' (π F' W)) [MemTrivializationAtlas t]
      (t' : Trivialization F' (π F' W)) [MemTrivializationAtlas t'] (w : F'),
        ContMDiffOn (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, F') k
          (fun p : H × N ↦ t'.continuousLinearMapAt 𝕜 p.2 (Ψ p.1 p.2 (t.symmL 𝕜 (u' p.1 p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ u' p.1 p.2 ∈ t.baseSet})
    (e : Trivialization (ProjectiveTensor 𝕜 F F')
      (π (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W))) [MemTrivializationAtlas e]
    (e' : Trivialization (ProjectiveTensor 𝕜 F F')
      (π (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W))) [MemTrivializationAtlas e']
    (z : ProjectiveTensor 𝕜 F F') [NormedSpace ℝ (ProjectiveTensor 𝕜 F F')]
    [IsScalarTower ℝ 𝕜 (ProjectiveTensor 𝕜 F F')] :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiffOn ((IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))))
      𝓘(ℝ, ProjectiveTensor 𝕜 F F') k
      (fun p : (G × H) × (M × N) ↦ e'.continuousLinearMapAt 𝕜 p.2
        (mapL (p := (u p.1.1 p.2.1, u' p.1.2 p.2.2)) (q := p.2) (Φ p.1.1 p.2.1) (Ψ p.1.2 p.2.2)
          (e.symmL 𝕜 (u p.1.1 p.2.1, u' p.1.2 p.2.2) z)))
      {p | p.2 ∈ e'.baseSet ∧ (u p.1.1 p.2.1, u' p.1.2 p.2.2) ∈ e.baseSet} :=
  letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  (contMDiffOn_continuousLinearMapAt_mapL_symmL
    (IP := (IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m)))) (P := (G × H) × (M × N))
    (a := fun p ↦ u p.1.1 p.2.1)
    (b := fun p ↦ u' p.1.2 p.2.2) (c := fun p ↦ p.2.1) (d := fun p ↦ p.2.2)
    (A := fun p ↦ Φ p.1.1 p.2.1) (B := fun p ↦ Ψ p.1.2 p.2.2)
    (fun t _ t' _ v ↦ (hΦ t t' v).comp
      contMDiff_prodMap_fst_fst_prodEuclideanChartedSpace.contMDiffOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
    (fun t _ t' _ w ↦ (hΨ t t' w).comp
      contMDiff_prodMap_snd_snd_prodEuclideanChartedSpace.contMDiffOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
    e e' z).mono fun _ hp ↦ ⟨hp.2, hp.1⟩

/-- **Products of actions smooth in trivializations, read from the moved point.** Let `G` and `H`
act on `V → M` and `W → N` through fibre maps `Φ g x : V x → V (u g x)` and
`Ψ h y : W y → W (u' h y)`, smooth in trivializations jointly in `(g, x)` and in `(h, y)`. Then the
fibre maps `Φ g x ⊗ Ψ h y : (V ⊠ W) (x, y) → (V ⊠ W) (u g x, u' h y)` of the product action are
smooth in trivializations jointly in `((g, h), (x, y))`, for `M × N` charted by products of
charts. -/
theorem contMDiffOn_continuousLinearMapAt_mapL_symmL_prod'
    {Φ : ∀ g x, V x →L[𝕜] V (u g x)} {Ψ : ∀ h y, W y →L[𝕜] W (u' h y)}
    (hΦ : ∀ (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
      (t' : Trivialization F (π F V)) [MemTrivializationAtlas t'] (v : F),
        ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, F) k
          (fun p : G × M ↦ t'.continuousLinearMapAt 𝕜 (u p.1 p.2) (Φ p.1 p.2 (t.symmL 𝕜 p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ u p.1 p.2 ∈ t'.baseSet})
    (hΨ : ∀ (t : Trivialization F' (π F' W)) [MemTrivializationAtlas t]
      (t' : Trivialization F' (π F' W)) [MemTrivializationAtlas t'] (w : F'),
        ContMDiffOn (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, F') k
          (fun p : H × N ↦ t'.continuousLinearMapAt 𝕜 (u' p.1 p.2) (Ψ p.1 p.2 (t.symmL 𝕜 p.2 w)))
          {p | p.2 ∈ t.baseSet ∧ u' p.1 p.2 ∈ t'.baseSet})
    (e : Trivialization (ProjectiveTensor 𝕜 F F')
      (π (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W))) [MemTrivializationAtlas e]
    (e' : Trivialization (ProjectiveTensor 𝕜 F F')
      (π (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W))) [MemTrivializationAtlas e']
    (z : ProjectiveTensor 𝕜 F F') [NormedSpace ℝ (ProjectiveTensor 𝕜 F F')]
    [IsScalarTower ℝ 𝕜 (ProjectiveTensor 𝕜 F F')] :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiffOn ((IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))))
      𝓘(ℝ, ProjectiveTensor 𝕜 F F') k
      (fun p : (G × H) × (M × N) ↦ e'.continuousLinearMapAt 𝕜 (u p.1.1 p.2.1, u' p.1.2 p.2.2)
        (mapL (p := p.2) (q := (u p.1.1 p.2.1, u' p.1.2 p.2.2)) (Φ p.1.1 p.2.1) (Ψ p.1.2 p.2.2)
          (e.symmL 𝕜 p.2 z)))
      {p | p.2 ∈ e.baseSet ∧ (u p.1.1 p.2.1, u' p.1.2 p.2.2) ∈ e'.baseSet} :=
  letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  contMDiffOn_continuousLinearMapAt_mapL_symmL
    (IP := (IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m)))) (P := (G × H) × (M × N))
    (a := fun p ↦ p.2.1) (b := fun p ↦ p.2.2)
    (c := fun p ↦ u p.1.1 p.2.1) (d := fun p ↦ u' p.1.2 p.2.2)
    (A := fun p ↦ Φ p.1.1 p.2.1) (B := fun p ↦ Ψ p.1.2 p.2.2)
    (fun t _ t' _ v ↦ (hΦ t t' v).comp
      contMDiff_prodMap_fst_fst_prodEuclideanChartedSpace.contMDiffOn fun _ hp ↦ hp)
    (fun t _ t' _ w ↦ (hΨ t t' w).comp
      contMDiff_prodMap_snd_snd_prodEuclideanChartedSpace.contMDiffOn fun _ hp ↦ hp) e e' z

end Action

end ExternalTensor

/-! ### Componentwise actions on sums of external tensor products -/

section Sum

variable {𝕜 : Type*} [RCLike 𝕜] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {V₀ : M → Type*} [TopologicalSpace (TotalSpace F₀ V₀)] [∀ x, NormedAddCommGroup (V₀ x)]
  [∀ x, InnerProductSpace 𝕜 (V₀ x)] [∀ x, FiniteDimensional 𝕜 (V₀ x)] [FiberBundle F₀ V₀]
  [VectorBundle 𝕜 F₀ V₀]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, NormedAddCommGroup (V₁ x)]
  [∀ x, InnerProductSpace 𝕜 (V₁ x)] [∀ x, FiniteDimensional 𝕜 (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle 𝕜 F₁ V₁]
  {F₀' : Type*} [NormedAddCommGroup F₀'] [NormedSpace 𝕜 F₀'] [FiniteDimensional 𝕜 F₀']
  {W₀ : N → Type*} [TopologicalSpace (TotalSpace F₀' W₀)] [∀ y, NormedAddCommGroup (W₀ y)]
  [∀ y, InnerProductSpace 𝕜 (W₀ y)] [∀ y, FiniteDimensional 𝕜 (W₀ y)] [FiberBundle F₀' W₀]
  [VectorBundle 𝕜 F₀' W₀]
  {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] [FiniteDimensional 𝕜 F₁']
  {W₁ : N → Type*} [TopologicalSpace (TotalSpace F₁' W₁)] [∀ y, NormedAddCommGroup (W₁ y)]
  [∀ y, InnerProductSpace 𝕜 (W₁ y)] [∀ y, FiniteDimensional 𝕜 (W₁ y)] [FiberBundle F₁' W₁]
  [VectorBundle 𝕜 F₁' W₁]

omit [FiniteDimensional 𝕜 F₀] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₀']
  [FiniteDimensional 𝕜 F₁'] [∀ x, FiniteDimensional 𝕜 (V₀ x)] [∀ x, FiniteDimensional 𝕜 (V₁ x)]
  [∀ y, FiniteDimensional 𝕜 (W₀ y)] [∀ y, FiniteDimensional 𝕜 (W₁ y)] in
/-- On a fibre of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁`, the componentwise maps `(f₀ ⊗ g₀) ⊕ (f₁ ⊗ g₁)` act through
the tensor products of the underlying linear maps. -/
theorem ExternalTensor.prodMap_mapL_apply {p q : M × N} (f₀ : V₀ p.1 →L[𝕜] V₀ q.1)
    (g₀ : W₀ p.2 →L[𝕜] W₀ q.2) (f₁ : V₁ p.1 →L[𝕜] V₁ q.1) (g₁ : W₁ p.2 →L[𝕜] W₁ q.2)
    (y : (ExternalTensor 𝕜 V₀ W₀ ×ᵇ ExternalTensor 𝕜 V₁ W₁) p) :
    (ExternalTensor.mapL f₀ g₀).prodMap (ExternalTensor.mapL f₁ g₁) y =
      LinearMap.prodMap
        (TensorProduct.map (f₀ : V₀ p.1 →ₗ[𝕜] V₀ q.1) (g₀ : W₀ p.2 →ₗ[𝕜] W₀ q.2) :
          ExternalTensor 𝕜 V₀ W₀ p →ₗ[𝕜] ExternalTensor 𝕜 V₀ W₀ q)
        (TensorProduct.map (f₁ : V₁ p.1 →ₗ[𝕜] V₁ q.1) (g₁ : W₁ p.2 →ₗ[𝕜] W₁ q.2) :
          ExternalTensor 𝕜 V₁ W₁ p →ₗ[𝕜] ExternalTensor 𝕜 V₁ W₁ q) y :=
  Prod.ext (ExternalTensor.mapL_apply _ _ _) (ExternalTensor.mapL_apply _ _ _)

namespace IsometricBundleAction

variable {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]
  {u : G → M → M} {u' : H → N → N}

/-- Componentwise tensor products `(A₀ ⊗ C₀) ⊕ (A₁ ⊗ C₁)` of fibre maps that move sections as the
factor actions do move sections of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁` as the product action of `G × H` does. -/
theorem prodMap_mapL_apply_eq_prod_externalTensor_apply (Φ₀ : IsometricBundleAction 𝕜 F₀ V₀ G)
    (Φ₁ : IsometricBundleAction 𝕜 F₁ V₁ G) (Ψ₀ : IsometricBundleAction 𝕜 F₀' W₀ H)
    (Ψ₁ : IsometricBundleAction 𝕜 F₁' W₁ H) (hu : ∀ g x, u g x = g⁻¹ • x)
    (hu' : ∀ h y, u' h y = h⁻¹ • y)
    {A₀ : ∀ g x, V₀ (u g x) →L[𝕜] V₀ x} {A₁ : ∀ g x, V₁ (u g x) →L[𝕜] V₁ x}
    {C₀ : ∀ h y, W₀ (u' h y) →L[𝕜] W₀ y} {C₁ : ∀ h y, W₁ (u' h y) →L[𝕜] W₁ y}
    (hA₀ : ∀ g (s : ∀ x, V₀ x) x, A₀ g x (s (u g x)) = Φ₀ g x (s (g⁻¹ • x)))
    (hA₁ : ∀ g (s : ∀ x, V₁ x) x, A₁ g x (s (u g x)) = Φ₁ g x (s (g⁻¹ • x)))
    (hC₀ : ∀ h (s : ∀ y, W₀ y) y, C₀ h y (s (u' h y)) = Ψ₀ h y (s (h⁻¹ • y)))
    (hC₁ : ∀ h (s : ∀ y, W₁ y) y, C₁ h y (s (u' h y)) = Ψ₁ h y (s (h⁻¹ • y)))
    (g : G × H) (p : M × N) (t : ∀ q, (ExternalTensor 𝕜 V₀ W₀ ×ᵇ ExternalTensor 𝕜 V₁ W₁) q) :
    (ExternalTensor.mapL (p := (u g.1 p.1, u' g.2 p.2)) (q := p) (A₀ g.1 p.1)
        (C₀ g.2 p.2)).prodMap
      (ExternalTensor.mapL (p := (u g.1 p.1, u' g.2 p.2)) (q := p) (A₁ g.1 p.1) (C₁ g.2 p.2))
        (t (u g.1 p.1, u' g.2 p.2)) =
      (Φ₀.externalTensor Ψ₀).prod (Φ₁.externalTensor Ψ₁) g p (t (g⁻¹ • p)) := by
  rw [prod_apply]
  exact Prod.ext
    (Φ₀.mapL_apply_eq_externalTensor_apply Ψ₀ hu hu' hA₀ hC₀ g p fun q ↦ (t q).1)
    (Φ₁.mapL_apply_eq_externalTensor_apply Ψ₁ hu hu' hA₁ hC₁ g p fun q ↦ (t q).2)

/-- Componentwise tensor products `(B₀ ⊗ D₀) ⊕ (B₁ ⊗ D₁)` of fibre maps that move sections as the
factor actions of `g⁻¹` and `h⁻¹` do move sections of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁` as the product action of
`(g, h)⁻¹` does. -/
theorem prodMap_mapL_apply_eq_prod_externalTensor_inv_apply
    (Φ₀ : IsometricBundleAction 𝕜 F₀ V₀ G) (Φ₁ : IsometricBundleAction 𝕜 F₁ V₁ G)
    (Ψ₀ : IsometricBundleAction 𝕜 F₀' W₀ H) (Ψ₁ : IsometricBundleAction 𝕜 F₁' W₁ H)
    (hu : ∀ g x, u g x = g⁻¹ • x) (hu' : ∀ h y, u' h y = h⁻¹ • y)
    {B₀ : ∀ g x, V₀ x →L[𝕜] V₀ (u g x)} {B₁ : ∀ g x, V₁ x →L[𝕜] V₁ (u g x)}
    {D₀ : ∀ h y, W₀ y →L[𝕜] W₀ (u' h y)} {D₁ : ∀ h y, W₁ y →L[𝕜] W₁ (u' h y)}
    (hB₀ : ∀ g (s : ∀ x, V₀ x) x, B₀ g x (s x) = Φ₀ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (hB₁ : ∀ g (s : ∀ x, V₁ x) x, B₁ g x (s x) = Φ₁ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (hD₀ : ∀ h (s : ∀ y, W₀ y) y, D₀ h y (s y) = Ψ₀ h⁻¹ (u' h y) (s (h⁻¹⁻¹ • u' h y)))
    (hD₁ : ∀ h (s : ∀ y, W₁ y) y, D₁ h y (s y) = Ψ₁ h⁻¹ (u' h y) (s (h⁻¹⁻¹ • u' h y)))
    (g : G × H) (p : M × N) (t : ∀ q, (ExternalTensor 𝕜 V₀ W₀ ×ᵇ ExternalTensor 𝕜 V₁ W₁) q) :
    (ExternalTensor.mapL (p := p) (q := (u g.1 p.1, u' g.2 p.2)) (B₀ g.1 p.1)
        (D₀ g.2 p.2)).prodMap
      (ExternalTensor.mapL (p := p) (q := (u g.1 p.1, u' g.2 p.2)) (B₁ g.1 p.1) (D₁ g.2 p.2))
        (t p) =
      (Φ₀.externalTensor Ψ₀).prod (Φ₁.externalTensor Ψ₁) g⁻¹ (u g.1 p.1, u' g.2 p.2)
        (t (g⁻¹⁻¹ • (u g.1 p.1, u' g.2 p.2))) := by
  rw [prod_apply]
  exact Prod.ext
    (Φ₀.mapL_apply_eq_externalTensor_inv_apply Ψ₀ hu hu' hB₀ hD₀ g p fun q ↦ (t q).1)
    (Φ₁.mapL_apply_eq_externalTensor_inv_apply Ψ₁ hu hu' hB₁ hD₁ g p fun q ↦ (t q).2)

end IsometricBundleAction

end Sum

section SumSmooth

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  [NormedSpace ℝ F₀] [IsScalarTower ℝ 𝕜 F₀]
  {V₀ : M → Type*} [TopologicalSpace (TotalSpace F₀ V₀)] [∀ x, NormedAddCommGroup (V₀ x)]
  [∀ x, InnerProductSpace 𝕜 (V₀ x)] [FiberBundle F₀ V₀] [VectorBundle 𝕜 F₀ V₀]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedSpace ℝ F₁] [IsScalarTower ℝ 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, NormedAddCommGroup (V₁ x)]
  [∀ x, InnerProductSpace 𝕜 (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₀' : Type*} [NormedAddCommGroup F₀'] [NormedSpace 𝕜 F₀'] [FiniteDimensional 𝕜 F₀']
  [NormedSpace ℝ F₀'] [IsScalarTower ℝ 𝕜 F₀']
  {W₀ : N → Type*} [TopologicalSpace (TotalSpace F₀' W₀)] [∀ y, NormedAddCommGroup (W₀ y)]
  [∀ y, InnerProductSpace 𝕜 (W₀ y)] [FiberBundle F₀' W₀] [VectorBundle 𝕜 F₀' W₀]
  {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] [FiniteDimensional 𝕜 F₁']
  [NormedSpace ℝ F₁'] [IsScalarTower ℝ 𝕜 F₁']
  {W₁ : N → Type*} [TopologicalSpace (TotalSpace F₁' W₁)] [∀ y, NormedAddCommGroup (W₁ y)]
  [∀ y, InnerProductSpace 𝕜 (W₁ y)] [FiberBundle F₁' W₁] [VectorBundle 𝕜 F₁' W₁]
  [NormedSpace ℝ (ProjectiveTensor 𝕜 F₀ F₀')] [IsScalarTower ℝ 𝕜 (ProjectiveTensor 𝕜 F₀ F₀')]
  [NormedSpace ℝ (ProjectiveTensor 𝕜 F₁ F₁')] [IsScalarTower ℝ 𝕜 (ProjectiveTensor 𝕜 F₁ F₁')]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {EH HH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [TopologicalSpace HH]
  {IH : ModelWithCorners ℝ EH HH} {H : Type*} [TopologicalSpace H] [ChartedSpace HH H]
  {k : ℕ∞ω} {u : G → M → M} {u' : H → N → N}

/-- **Componentwise products of actions smooth in trivializations.** Componentwise tensor products
`(A₀ ⊗ C₀) ⊕ (A₁ ⊗ C₁)` of families of fibre maps ending at the given points, smooth in
trivializations jointly in the group element and the point, are smooth in the trivializations of
`V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁`, jointly on `(G × H) × (M × N)`, for `M × N` charted by products of
charts. -/
theorem ExternalTensor.contMDiffOn_continuousLinearMapAt_prodMap_mapL_symmL
    {A₀ : ∀ g x, V₀ (u g x) →L[𝕜] V₀ x} {A₁ : ∀ g x, V₁ (u g x) →L[𝕜] V₁ x}
    {C₀ : ∀ h y, W₀ (u' h y) →L[𝕜] W₀ y} {C₁ : ∀ h y, W₁ (u' h y) →L[𝕜] W₁ y}
    (hA₀ : ∀ (t : Trivialization F₀ (π F₀ V₀)) [MemTrivializationAtlas t]
      (t' : Trivialization F₀ (π F₀ V₀)) [MemTrivializationAtlas t'] (v : F₀),
        ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, F₀) k
          (fun p : G × M ↦ t'.continuousLinearMapAt 𝕜 p.2 (A₀ p.1 p.2 (t.symmL 𝕜 (u p.1 p.2) v)))
          {p | p.2 ∈ t'.baseSet ∧ u p.1 p.2 ∈ t.baseSet})
    (hA₁ : ∀ (t : Trivialization F₁ (π F₁ V₁)) [MemTrivializationAtlas t]
      (t' : Trivialization F₁ (π F₁ V₁)) [MemTrivializationAtlas t'] (v : F₁),
        ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, F₁) k
          (fun p : G × M ↦ t'.continuousLinearMapAt 𝕜 p.2 (A₁ p.1 p.2 (t.symmL 𝕜 (u p.1 p.2) v)))
          {p | p.2 ∈ t'.baseSet ∧ u p.1 p.2 ∈ t.baseSet})
    (hC₀ : ∀ (t : Trivialization F₀' (π F₀' W₀)) [MemTrivializationAtlas t]
      (t' : Trivialization F₀' (π F₀' W₀)) [MemTrivializationAtlas t'] (w : F₀'),
        ContMDiffOn (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, F₀') k
          (fun p : H × N ↦ t'.continuousLinearMapAt 𝕜 p.2 (C₀ p.1 p.2 (t.symmL 𝕜 (u' p.1 p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ u' p.1 p.2 ∈ t.baseSet})
    (hC₁ : ∀ (t : Trivialization F₁' (π F₁' W₁)) [MemTrivializationAtlas t]
      (t' : Trivialization F₁' (π F₁' W₁)) [MemTrivializationAtlas t'] (w : F₁'),
        ContMDiffOn (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, F₁') k
          (fun p : H × N ↦ t'.continuousLinearMapAt 𝕜 p.2 (C₁ p.1 p.2 (t.symmL 𝕜 (u' p.1 p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ u' p.1 p.2 ∈ t.baseSet})
    (t : Trivialization (ProjectiveTensor 𝕜 F₀ F₀' × ProjectiveTensor 𝕜 F₁ F₁')
      (π _ (ExternalTensor 𝕜 V₀ W₀ ×ᵇ ExternalTensor 𝕜 V₁ W₁))) [MemTrivializationAtlas t]
    (t' : Trivialization (ProjectiveTensor 𝕜 F₀ F₀' × ProjectiveTensor 𝕜 F₁ F₁')
      (π _ (ExternalTensor 𝕜 V₀ W₀ ×ᵇ ExternalTensor 𝕜 V₁ W₁))) [MemTrivializationAtlas t']
    (w : ProjectiveTensor 𝕜 F₀ F₀' × ProjectiveTensor 𝕜 F₁ F₁') :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiffOn ((IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))))
      𝓘(ℝ, ProjectiveTensor 𝕜 F₀ F₀' × ProjectiveTensor 𝕜 F₁ F₁') k
      (fun p : (G × H) × (M × N) ↦ t'.continuousLinearMapAt 𝕜 p.2
        ((ExternalTensor.mapL (p := (u p.1.1 p.2.1, u' p.1.2 p.2.2)) (q := p.2) (A₀ p.1.1 p.2.1)
            (C₀ p.1.2 p.2.2)).prodMap
          (ExternalTensor.mapL (p := (u p.1.1 p.2.1, u' p.1.2 p.2.2)) (q := p.2) (A₁ p.1.1 p.2.1)
            (C₁ p.1.2 p.2.2))
          (t.symmL 𝕜 (u p.1.1 p.2.1, u' p.1.2 p.2.2) w)))
      {p | p.2 ∈ t'.baseSet ∧ (u p.1.1 p.2.1, u' p.1.2 p.2.2) ∈ t.baseSet} :=
  letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  (Bundle.Prod.contMDiffOn_continuousLinearMapAt_prodMap_symmL
    (a := fun p : (G × H) × (M × N) ↦ ((u p.1.1 p.2.1, u' p.1.2 p.2.2) : M × N))
    (c := fun p ↦ p.2)
    (fun e _ e' _ v ↦ (ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod hA₀ hC₀ e e'
      v).mono fun _ hp ↦ ⟨hp.2, hp.1⟩)
    (fun e _ e' _ v ↦ (ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod hA₁ hC₁ e e'
      v).mono fun _ hp ↦ ⟨hp.2, hp.1⟩)
    t t' w).mono fun _ hp ↦ ⟨hp.2, hp.1⟩

/-- **Componentwise products of actions smooth in trivializations, read from the moved point.**
Componentwise tensor products `(B₀ ⊗ D₀) ⊕ (B₁ ⊗ D₁)` of families of fibre maps starting at the
given points, smooth in trivializations jointly in the group element and the point, are smooth in
the trivializations of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁`, jointly on `(G × H) × (M × N)`, for `M × N` charted by
products of charts. -/
theorem ExternalTensor.contMDiffOn_continuousLinearMapAt_prodMap_mapL_symmL'
    {B₀ : ∀ g x, V₀ x →L[𝕜] V₀ (u g x)} {B₁ : ∀ g x, V₁ x →L[𝕜] V₁ (u g x)}
    {D₀ : ∀ h y, W₀ y →L[𝕜] W₀ (u' h y)} {D₁ : ∀ h y, W₁ y →L[𝕜] W₁ (u' h y)}
    (hB₀ : ∀ (t : Trivialization F₀ (π F₀ V₀)) [MemTrivializationAtlas t]
      (t' : Trivialization F₀ (π F₀ V₀)) [MemTrivializationAtlas t'] (v : F₀),
        ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, F₀) k
          (fun p : G × M ↦ t'.continuousLinearMapAt 𝕜 (u p.1 p.2) (B₀ p.1 p.2 (t.symmL 𝕜 p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ u p.1 p.2 ∈ t'.baseSet})
    (hB₁ : ∀ (t : Trivialization F₁ (π F₁ V₁)) [MemTrivializationAtlas t]
      (t' : Trivialization F₁ (π F₁ V₁)) [MemTrivializationAtlas t'] (v : F₁),
        ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, F₁) k
          (fun p : G × M ↦ t'.continuousLinearMapAt 𝕜 (u p.1 p.2) (B₁ p.1 p.2 (t.symmL 𝕜 p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ u p.1 p.2 ∈ t'.baseSet})
    (hD₀ : ∀ (t : Trivialization F₀' (π F₀' W₀)) [MemTrivializationAtlas t]
      (t' : Trivialization F₀' (π F₀' W₀)) [MemTrivializationAtlas t'] (w : F₀'),
        ContMDiffOn (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, F₀') k
          (fun p : H × N ↦ t'.continuousLinearMapAt 𝕜 (u' p.1 p.2) (D₀ p.1 p.2 (t.symmL 𝕜 p.2 w)))
          {p | p.2 ∈ t.baseSet ∧ u' p.1 p.2 ∈ t'.baseSet})
    (hD₁ : ∀ (t : Trivialization F₁' (π F₁' W₁)) [MemTrivializationAtlas t]
      (t' : Trivialization F₁' (π F₁' W₁)) [MemTrivializationAtlas t'] (w : F₁'),
        ContMDiffOn (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, F₁') k
          (fun p : H × N ↦ t'.continuousLinearMapAt 𝕜 (u' p.1 p.2) (D₁ p.1 p.2 (t.symmL 𝕜 p.2 w)))
          {p | p.2 ∈ t.baseSet ∧ u' p.1 p.2 ∈ t'.baseSet})
    (t : Trivialization (ProjectiveTensor 𝕜 F₀ F₀' × ProjectiveTensor 𝕜 F₁ F₁')
      (π _ (ExternalTensor 𝕜 V₀ W₀ ×ᵇ ExternalTensor 𝕜 V₁ W₁))) [MemTrivializationAtlas t]
    (t' : Trivialization (ProjectiveTensor 𝕜 F₀ F₀' × ProjectiveTensor 𝕜 F₁ F₁')
      (π _ (ExternalTensor 𝕜 V₀ W₀ ×ᵇ ExternalTensor 𝕜 V₁ W₁))) [MemTrivializationAtlas t']
    (w : ProjectiveTensor 𝕜 F₀ F₀' × ProjectiveTensor 𝕜 F₁ F₁') :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiffOn ((IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))))
      𝓘(ℝ, ProjectiveTensor 𝕜 F₀ F₀' × ProjectiveTensor 𝕜 F₁ F₁') k
      (fun p : (G × H) × (M × N) ↦
        t'.continuousLinearMapAt 𝕜 (u p.1.1 p.2.1, u' p.1.2 p.2.2)
          ((ExternalTensor.mapL (p := p.2) (q := (u p.1.1 p.2.1, u' p.1.2 p.2.2)) (B₀ p.1.1 p.2.1)
              (D₀ p.1.2 p.2.2)).prodMap
            (ExternalTensor.mapL (p := p.2) (q := (u p.1.1 p.2.1, u' p.1.2 p.2.2))
              (B₁ p.1.1 p.2.1) (D₁ p.1.2 p.2.2))
            (t.symmL 𝕜 p.2 w)))
      {p | p.2 ∈ t.baseSet ∧ (u p.1.1 p.2.1, u' p.1.2 p.2.2) ∈ t'.baseSet} :=
  letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  Bundle.Prod.contMDiffOn_continuousLinearMapAt_prodMap_symmL
    (a := fun p : (G × H) × (M × N) ↦ p.2)
    (c := fun p ↦ ((u p.1.1 p.2.1, u' p.1.2 p.2.2) : M × N))
    (fun e _ e' _ v ↦
      ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod' hB₀ hD₀ e e' v)
    (fun e _ e' _ v ↦
      ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod' hB₁ hD₁ e e' v)
    t t' w

end SumSmooth

end TauCeti
