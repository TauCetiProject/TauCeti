/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.IsometricAction

/-!
# Smooth families of tensor products of fibre maps

Let `V → M`, `V' → M'`, `W → N` and `W' → N'` be complex vector bundles with Hermitian fibres, and
let `A p : V (a p) → V' (c p)` and `B p : W (b p) → W' (d p)` be families of linear maps between
fibres, parametrized by the points `p` of a real manifold `P`. Call such a family *smooth in
trivializations* when, for all trivializations `t` and `t'` of the atlases and every vector `v` of
the model fibre, `p ↦ t' (A p (t⁻¹ v))` is smooth where it is defined. This file shows that the
tensor products `A p ⊗ B p : (V ⊠ W) (a p, b p) → (V' ⊠ W') (c p, d p)` then form a family smooth in
the trivializations of the external tensor products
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
(`TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod'`), together with the
smoothness of the moved base point (`TauCeti.contMDiff_prodMk_uncurry_prodEuclideanChartedSpace`).

## Main results

* `TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL`: tensor products of
  families of fibre maps smooth in trivializations are smooth in trivializations.
* `TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod` and
  `TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod'`: the product of two
  actions smooth in trivializations is smooth in trivializations.
* `TauCeti.contMDiff_prodMk_uncurry_prodEuclideanChartedSpace`: the product of two smooth actions
  on the bases is smooth.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the action of `G × H` on the external tensor product of a `G`-bundle and an
  `H`-bundle).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

section ProdAction

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {EH HH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [TopologicalSpace HH]
  {IH : ModelWithCorners ℝ EH HH} {H : Type*} [TopologicalSpace H] [ChartedSpace HH H]
  {k : ℕ∞ω}

/-- The projection `((g, h), (x, y)) ↦ (g, x)` is `C^k` for `TauCeti.prodEuclideanChartedSpace`. -/
private theorem contMDiff_fst_fst_prodMk_fst_snd :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiff ((IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))))
      (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) k fun p : (G × H) × (M × N) ↦ (p.1.1, p.2.1) :=
  letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  (contMDiff_fst.comp contMDiff_fst).prodMk
    (contMDiff_fst_prodEuclideanChartedSpace.comp contMDiff_snd)

/-- The projection `((g, h), (x, y)) ↦ (h, y)` is `C^k` for `TauCeti.prodEuclideanChartedSpace`. -/
private theorem contMDiff_fst_snd_prodMk_snd_snd :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiff ((IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))))
      (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) k fun p : (G × H) × (M × N) ↦ (p.1.2, p.2.2) :=
  letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  (contMDiff_snd.comp contMDiff_fst).prodMk
    (contMDiff_snd_prodEuclideanChartedSpace.comp contMDiff_snd)

/-- **The moved base point of a product action is smooth.** If `(g, x) ↦ u g x` and
`(h, y) ↦ u' h y` are `C^k`, so is `((g, h), (x, y)) ↦ (u g x, u' h y)`, for `M × N` charted by
products of charts. For actions by diffeomorphisms `ρ g` and `ρ' h`, with `u g x = (ρ g)⁻¹ x` and
`u' h y = (ρ' h)⁻¹ y`, this is the smoothness of the action of `G × H` on `M × N`. -/
theorem contMDiff_prodMk_uncurry_prodEuclideanChartedSpace {u : G → M → M} {u' : H → N → N}
    (hu : ContMDiff (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k
      fun p : G × M ↦ u p.1 p.2)
    (hu' : ContMDiff (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) k
      fun p : H × N ↦ u' p.1 p.2) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiff ((IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) k
      fun p : (G × H) × (M × N) ↦ (u p.1.1 p.2.1, u' p.1.2 p.2.2) :=
  letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  contMDiff_prodMk_prodEuclideanChartedSpace (hu.comp contMDiff_fst_fst_prodMk_fst_snd)
    (hu'.comp contMDiff_fst_snd_prodMk_snd_snd)

end ProdAction

namespace ExternalTensor

variable {M N M' N' : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace M']
  [TopologicalSpace N']
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℂ (W y)]
  {V' : M' → Type*} [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace ℂ (V' x)]
  {W' : N' → Type*} [∀ y, NormedAddCommGroup (W' y)] [∀ y, InnerProductSpace ℂ (W' y)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  [TopologicalSpace (TotalSpace F₁ V)] [FiberBundle F₁ V] [VectorBundle ℂ F₁ V]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  [TopologicalSpace (TotalSpace F₂ V')] [FiberBundle F₂ V'] [VectorBundle ℂ F₂ V']
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [TopologicalSpace (TotalSpace G₁ W)] [FiberBundle G₁ W] [VectorBundle ℂ G₁ W]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [TopologicalSpace (TotalSpace G₂ W')] [FiberBundle G₂ W'] [VectorBundle ℂ G₂ W']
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
    {d : P → N'} {A : ∀ p, V (a p) →L[ℂ] V' (c p)} {B : ∀ p, W (b p) →L[ℂ] W' (d p)}
    (hA : ∀ (t : Trivialization F₁ (π F₁ V)) [MemTrivializationAtlas t]
      (t' : Trivialization F₂ (π F₂ V')) [MemTrivializationAtlas t'] (v : F₁),
        ContMDiffOn IP 𝓘(ℝ, F₂) k
          (fun p ↦ t'.continuousLinearMapAt ℂ (c p) (A p (t.symmL ℂ (a p) v)))
          {p | a p ∈ t.baseSet ∧ c p ∈ t'.baseSet})
    (hB : ∀ (t : Trivialization G₁ (π G₁ W)) [MemTrivializationAtlas t]
      (t' : Trivialization G₂ (π G₂ W')) [MemTrivializationAtlas t'] (w : G₁),
        ContMDiffOn IP 𝓘(ℝ, G₂) k
          (fun p ↦ t'.continuousLinearMapAt ℂ (d p) (B p (t.symmL ℂ (b p) w)))
          {p | b p ∈ t.baseSet ∧ d p ∈ t'.baseSet})
    (e : Trivialization (ProjectiveTensor ℂ F₁ G₁)
      (π (ProjectiveTensor ℂ F₁ G₁) (ExternalTensor ℂ V W))) [MemTrivializationAtlas e]
    (e' : Trivialization (ProjectiveTensor ℂ F₂ G₂)
      (π (ProjectiveTensor ℂ F₂ G₂) (ExternalTensor ℂ V' W'))) [MemTrivializationAtlas e']
    (z : ProjectiveTensor ℂ F₁ G₁) :
    ContMDiffOn IP 𝓘(ℝ, ProjectiveTensor ℂ F₂ G₂) k
      (fun p ↦ e'.continuousLinearMapAt ℂ (c p, d p)
        (mapL (p := (a p, b p)) (q := (c p, d p)) (A p) (B p) (e.symmL ℂ (a p, b p) z)))
      {p | (a p, b p) ∈ e.baseSet ∧ (c p, d p) ∈ e'.baseSet} := by
  -- Atlas trivializations of `V ⊠ W` and `V' ⊠ W'` are induced by atlas trivializations of the
  -- factors, where the chart expression of `A p ⊗ B p` is the tensor product of those of `A p`
  -- and `B p`.
  obtain ⟨t₁, _, t₂, _, rfl⟩ := exists_eq_externalTensor e
  obtain ⟨t₁', _, t₂', _, rfl⟩ := exists_eq_externalTensor e'
  set X : P → F₁ →L[ℂ] F₂ := fun p ↦
    (t₁'.continuousLinearMapAt ℂ (c p)).comp ((A p).comp (t₁.symmL ℂ (a p)))
  set Y : P → G₁ →L[ℂ] G₂ := fun p ↦
    (t₂'.continuousLinearMapAt ℂ (d p)).comp ((B p).comp (t₂.symmL ℂ (b p)))
  set s : Set P := {p | (a p, b p) ∈ (t₁.externalTensor ℂ t₂).baseSet ∧
    (c p, d p) ∈ (t₁'.externalTensor ℂ t₂').baseSet}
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
  have hXY : ContMDiffOn IP 𝓘(ℝ, ProjectiveTensor ℂ F₂ G₂) k
      (fun p ↦ ProjectiveTensor.mapL (X p) (Y p) z) s := by
    obtain ⟨z⟩ := z
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      have h : ∀ p, ProjectiveTensor.mapL (X p) (Y p) ⟨v ⊗ₜ[ℂ] w⟩ =
          (ProjectiveTensor.tmulL ℂ F₂ G₂).bilinearRestrictScalars ℝ ℝ (X p v) (Y p w) :=
        fun p ↦ by
          rw [ContinuousLinearMap.bilinearRestrictScalars_apply,
            ContinuousLinearMap.coe_restrictScalars', ProjectiveTensor.tmulL_apply,
            ← ProjectiveTensor.mapL_tmul]
      simp only [h]
      exact (((ProjectiveTensor.tmulL ℂ F₂ G₂).bilinearRestrictScalars ℝ ℝ).contMDiff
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
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℂ (W y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℂ F' W]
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
    {Φ : ∀ g x, V (u g x) →L[ℂ] V x} {Ψ : ∀ h y, W (u' h y) →L[ℂ] W y}
    (hΦ : ∀ (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
      (t' : Trivialization F (π F V)) [MemTrivializationAtlas t'] (v : F),
        ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, F) k
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2 (Φ p.1 p.2 (t.symmL ℂ (u p.1 p.2) v)))
          {p | p.2 ∈ t'.baseSet ∧ u p.1 p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization F' (π F' W)) [MemTrivializationAtlas t]
      (t' : Trivialization F' (π F' W)) [MemTrivializationAtlas t'] (w : F'),
        ContMDiffOn (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, F') k
          (fun p : H × N ↦ t'.continuousLinearMapAt ℂ p.2 (Ψ p.1 p.2 (t.symmL ℂ (u' p.1 p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ u' p.1 p.2 ∈ t.baseSet})
    (e : Trivialization (ProjectiveTensor ℂ F F')
      (π (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W))) [MemTrivializationAtlas e]
    (e' : Trivialization (ProjectiveTensor ℂ F F')
      (π (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W))) [MemTrivializationAtlas e']
    (z : ProjectiveTensor ℂ F F') :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiffOn ((IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))))
      𝓘(ℝ, ProjectiveTensor ℂ F F') k
      (fun p : (G × H) × (M × N) ↦ e'.continuousLinearMapAt ℂ p.2
        (mapL (p := (u p.1.1 p.2.1, u' p.1.2 p.2.2)) (q := p.2) (Φ p.1.1 p.2.1) (Ψ p.1.2 p.2.2)
          (e.symmL ℂ (u p.1.1 p.2.1, u' p.1.2 p.2.2) z)))
      {p | p.2 ∈ e'.baseSet ∧ (u p.1.1 p.2.1, u' p.1.2 p.2.2) ∈ e.baseSet} :=
  letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  (contMDiffOn_continuousLinearMapAt_mapL_symmL
    (IP := (IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m)))) (P := (G × H) × (M × N))
    (a := fun p ↦ u p.1.1 p.2.1)
    (b := fun p ↦ u' p.1.2 p.2.2) (c := fun p ↦ p.2.1) (d := fun p ↦ p.2.2)
    (A := fun p ↦ Φ p.1.1 p.2.1) (B := fun p ↦ Ψ p.1.2 p.2.2)
    (fun t _ t' _ v ↦ (hΦ t t' v).comp contMDiff_fst_fst_prodMk_fst_snd.contMDiffOn
      fun _ hp ↦ ⟨hp.2, hp.1⟩)
    (fun t _ t' _ w ↦ (hΨ t t' w).comp contMDiff_fst_snd_prodMk_snd_snd.contMDiffOn
      fun _ hp ↦ ⟨hp.2, hp.1⟩) e e' z).mono fun _ hp ↦ ⟨hp.2, hp.1⟩

/-- **Products of actions smooth in trivializations, read from the moved point.** Let `G` and `H`
act on `V → M` and `W → N` through fibre maps `Φ g x : V x → V (u g x)` and
`Ψ h y : W y → W (u' h y)`, smooth in trivializations jointly in `(g, x)` and in `(h, y)`. Then the
fibre maps `Φ g x ⊗ Ψ h y : (V ⊠ W) (x, y) → (V ⊠ W) (u g x, u' h y)` of the product action are
smooth in trivializations jointly in `((g, h), (x, y))`, for `M × N` charted by products of
charts. -/
theorem contMDiffOn_continuousLinearMapAt_mapL_symmL_prod'
    {Φ : ∀ g x, V x →L[ℂ] V (u g x)} {Ψ : ∀ h y, W y →L[ℂ] W (u' h y)}
    (hΦ : ∀ (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
      (t' : Trivialization F (π F V)) [MemTrivializationAtlas t'] (v : F),
        ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, F) k
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ (u p.1 p.2) (Φ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ u p.1 p.2 ∈ t'.baseSet})
    (hΨ : ∀ (t : Trivialization F' (π F' W)) [MemTrivializationAtlas t]
      (t' : Trivialization F' (π F' W)) [MemTrivializationAtlas t'] (w : F'),
        ContMDiffOn (IH.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, F') k
          (fun p : H × N ↦ t'.continuousLinearMapAt ℂ (u' p.1 p.2) (Ψ p.1 p.2 (t.symmL ℂ p.2 w)))
          {p | p.2 ∈ t.baseSet ∧ u' p.1 p.2 ∈ t'.baseSet})
    (e : Trivialization (ProjectiveTensor ℂ F F')
      (π (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W))) [MemTrivializationAtlas e]
    (e' : Trivialization (ProjectiveTensor ℂ F F')
      (π (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W))) [MemTrivializationAtlas e']
    (z : ProjectiveTensor ℂ F F') :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiffOn ((IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))))
      𝓘(ℝ, ProjectiveTensor ℂ F F') k
      (fun p : (G × H) × (M × N) ↦ e'.continuousLinearMapAt ℂ (u p.1.1 p.2.1, u' p.1.2 p.2.2)
        (mapL (p := p.2) (q := (u p.1.1 p.2.1, u' p.1.2 p.2.2)) (Φ p.1.1 p.2.1) (Ψ p.1.2 p.2.2)
          (e.symmL ℂ p.2 z)))
      {p | p.2 ∈ e.baseSet ∧ (u p.1.1 p.2.1, u' p.1.2 p.2.2) ∈ e'.baseSet} :=
  letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
  contMDiffOn_continuousLinearMapAt_mapL_symmL
    (IP := (IG.prod IH).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m)))) (P := (G × H) × (M × N))
    (a := fun p ↦ p.2.1) (b := fun p ↦ p.2.2)
    (c := fun p ↦ u p.1.1 p.2.1) (d := fun p ↦ u' p.1.2 p.2.2)
    (A := fun p ↦ Φ p.1.1 p.2.1) (B := fun p ↦ Ψ p.1.2 p.2.2)
    (fun t _ t' _ v ↦ (hΦ t t' v).comp contMDiff_fst_fst_prodMk_fst_snd.contMDiffOn
      fun _ hp ↦ hp)
    (fun t _ t' _ w ↦ (hΨ t t' w).comp contMDiff_fst_snd_prodMk_snd_snd.contMDiffOn
      fun _ hp ↦ hp) e e' z

end Action

end ExternalTensor

end TauCeti
