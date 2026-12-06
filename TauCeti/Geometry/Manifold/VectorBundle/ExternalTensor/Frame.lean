/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame

/-!
# Frames of pure tensors in an external tensor product

Let `V → M` and `W → N` be real vector bundles with fibre metrics, and give the fibres of the
external tensor product `V ⊠ W` over `M × N` the tensor product metric
`⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫`. If `sᵢ` and `tⱼ` are Parseval frames of the fibres `V x` and
`W y`, so that `v = ∑ᵢ ⟪sᵢ, v⟫ sᵢ` and `w = ∑ⱼ ⟪tⱼ, w⟫ tⱼ`, then the pure tensors `sᵢ ⊗ tⱼ` are a
Parseval frame of the fibre of `V ⊠ W` over `(x, y)`
(`TauCeti.ExternalTensor.sum_inner_tmul_smul_tmul`).

Over compact bases, finite Parseval frames of smooth sections exist
(`IsCompact.exists_sum_inner_smul_apply_eq`), so there are finitely many smooth sections `sₖ` of
`V` and `tₗ` of `W` such that every smooth section of `V ⊠ W` is a finite sum
`ζ = ∑ₖₗ ⟪sₖ ⊗ tₗ, ζ⟫ • (sₖ ⊗ tₗ)` with smooth coefficients on `M × N`
(`TauCeti.exists_forall_eq_sum_smul_externalTensor`). Together with
`ContMDiffSection.smul_externalTensor_smul`, `(f s) ⊗ (g t) = (f(x) g(y)) (s ⊗ t)`, this reduces
approximation questions for sections of `V ⊠ W` to functions on `M × N`.

## Main results

* `TauCeti.ExternalTensor.sum_inner_tmul_smul_tmul`: pure tensors of Parseval frames of the
  factors are a Parseval frame of a fibre of `V ⊠ W`.
* `ContMDiffSection.smul_externalTensor_smul`: smooth functions on the factors pass through the
  external tensor product of sections.
* `TauCeti.exists_forall_eq_sum_smul_externalTensor`: over compact bases, every smooth section of
  `V ⊠ W` is a combination of finitely many fixed pure tensors of smooth sections, with smooth
  coefficients.
-/

public section

open Bundle
open scoped ContDiff Manifold InnerProductSpace TensorProduct

noncomputable section

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]

namespace TauCeti.ExternalTensor

/-- **Pure tensors of Parseval frames are a Parseval frame of `V ⊠ W`.** If `v = ∑ᵢ ⟪sᵢ, v⟫ sᵢ`
for every `v ∈ V x` and `w = ∑ⱼ ⟪tⱼ, w⟫ tⱼ` for every `w ∈ W y`, then
`z = ∑ᵢⱼ ⟪sᵢ ⊗ tⱼ, z⟫ (sᵢ ⊗ tⱼ)` for every `z` in the fibre of `V ⊠ W` over `(x, y)`. -/
theorem sum_inner_tmul_smul_tmul {p : M × N} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {s : ι → ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p}
    {t : κ → ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p}
    (hs : ∀ v, ∑ i, ⟪s i, v⟫_ℝ • s i = v) (ht : ∀ w, ∑ j, ⟪t j, w⟫_ℝ • t j = w)
    (z : ExternalTensor ℝ V W p) :
    ∑ q : ι × κ, ⟪(s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W p), z⟫_ℝ •
      (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W p) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    conv_rhs => rw [← hs v, ← ht w]
    rw [TensorProduct.sum_tmul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.smul_tmul_smul]
    exact congrArg (· • _) (inner_tmul _ _ _ _)
  | add z z' hz hz' =>
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib, hz, hz']

end TauCeti.ExternalTensor

namespace ContMDiffSection

/-- **Smooth functions pass through the external tensor product of sections.** For smooth
functions `f` on `M` and `g` on `N`, `(f s) ⊗ (g t)` is the product `(x, y) ↦ f x * g y` times
`s ⊗ t`. -/
theorem smul_externalTensor_smul (f : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) (g : C^∞⟮J, N; ℝ⟯)
    (t : Cₛ^∞⟮J; G, W⟯) :
    (f • s).externalTensor (g • t) =
      (f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd) • s.externalTensor t :=
  ContMDiffSection.ext fun p ↦ by
    simp only [ContMDiffSection.smul_apply, ContMDiffSection.externalTensor_apply,
      ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply]
    exact TensorProduct.smul_tmul_smul _ _ _ _

end ContMDiffSection

namespace TauCeti

variable [∀ x, FiniteDimensional ℝ (V x)] [∀ y, FiniteDimensional ℝ (W y)]
  [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [FiniteDimensional ℝ EN] [IsManifold J ∞ N] [CompactSpace N] [T2Space N]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [ContMDiffVectorBundle ∞ G W J] [IsContMDiffRiemannianBundle J ∞ G W]

/-- **Expansion in a frame of pure tensors.** Over compact bases there are finitely many smooth
sections `sₖ` of `V` and `tₗ` of `W` such that every smooth section of `V ⊠ W` is
`∑ₖₗ fₖₗ • (sₖ ⊗ tₗ)` for smooth functions `fₖₗ` on `M × N`. -/
theorem exists_forall_eq_sum_smul_externalTensor :
    ∃ (n₁ n₂ : ℕ) (s : Fin n₁ → Cₛ^∞⟮I; F, V⟯) (t : Fin n₂ → Cₛ^∞⟮J; G, W⟯),
      ∀ ζ : Cₛ^∞⟮I.prod J; ProjectiveTensor ℝ F G, ExternalTensor ℝ V W⟯,
        ∃ f : Fin n₁ × Fin n₂ → C^∞⟮I.prod J, M × N; ℝ⟯,
          ζ = ∑ q, f q • (s q.1).externalTensor (t q.2) := by
  obtain ⟨n₁, s, -, hs⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq (I := I) (n := ∞)
    (F := F) (V := V)
  obtain ⟨n₂, t, -, ht⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq (I := J) (n := ∞)
    (F := G) (V := W)
  refine ⟨n₁, n₂, s, t, fun ζ ↦ ?_⟩
  -- The coefficients `fₖₗ = ⟪sₖ ⊗ tₗ, ζ⟫`.
  let f : Fin n₁ × Fin n₂ → C^∞⟮I.prod J, M × N; ℝ⟯ := fun q ↦
    ⟨fun p ↦ ⟪(s q.1).externalTensor (t q.2) p, ζ p⟫_ℝ,
      ((s q.1).externalTensor (t q.2)).contMDiff.inner_bundle ζ.contMDiff⟩
  refine ⟨f, ContMDiffSection.ext fun p ↦ ?_⟩
  rw [ContMDiffSection.coe_sum, Finset.sum_apply]
  -- In the fibre over `p`, the tensors `sₖ ⊗ tₗ` of the two Parseval frames are a Parseval frame.
  refine (ExternalTensor.sum_inner_tmul_smul_tmul (s := fun k ↦ s k p.1) (t := fun l ↦ t l p.2)
    (hs p.1 (Set.mem_univ _)) (ht p.2 (Set.mem_univ _)) (ζ p)).symm.trans
    (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [ContMDiffSection.smul_apply (𝕜 := ℝ) (f q), ContMDiffSection.externalTensor_apply]
  simp only [f, ContMDiffMap.coeFn_mk, ContMDiffSection.externalTensor_apply]

end TauCeti
