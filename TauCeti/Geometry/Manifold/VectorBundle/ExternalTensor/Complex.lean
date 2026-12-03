/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Smooth complex external tensor products over real bases

Let `V → M` and `W → N` be finite-rank complex vector bundles over real manifolds whose
underlying real bundles are `C^n`, for instance Hermitian bundles on which complex elliptic
operators act. Their complex external tensor product `V ⊠ W` over `M × N`, with fibre
`V x ⊗[ℂ] W y` over `(x, y)` (`TauCeti.ExternalTensor ℂ V W`), with its real structure obtained by
restricting scalars, is a `C^n` vector bundle
(`ContMDiffVectorBundle.externalTensor_restrictScalars`), and the section `(x, y) ↦ s x ⊗ t y` of
`C^n` sections `s` of `V` and `t` of `W` is `C^n`
(`TauCeti.ExternalTensor.contMDiff_totalSpace_complexTmul`).

The `C^n` structure of `TauCeti.ExternalTensor 𝕜 V W` requires the fibres to be vector spaces
over the field of the base models, so over real bases it covers only real external tensor
products. The complex external tensor product is the complex tensor product of the pullbacks of `V`
and `W` along the two projections, so both statements follow from those for complex tensor products
over a real base (`ContMDiffVectorBundle.tensorProduct_restrictScalars`,
`ContMDiff.complexTmul_section`). They make `V ⊠ W` a smooth complex bundle over the real manifold
`M × N`, on which the external product of two complex elliptic operators acts.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators on `V ⊠ W`).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff TensorProduct

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℂ G W]

/-- **The complex external tensor product of `C^n` complex bundles over real bases is `C^n`.** For
finite-rank complex vector bundles `V` over `M` and `W` over `N` whose underlying real bundles are
`C^n`, the complex external tensor product `V ⊠ W` over `M × N`, with its real structure obtained by
restricting scalars, is a `C^n` vector bundle. -/
theorem ContMDiffVectorBundle.externalTensor_restrictScalars [∀ x, Module ℝ (V x)]
    [VectorBundle ℝ F V] [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W] [ContMDiffVectorBundle n F V I]
    [ContMDiffVectorBundle n G W J] [∀ p, Module ℝ (ExternalTensor ℂ V W p)]
    [∀ p, IsScalarTower ℝ ℂ (ExternalTensor ℂ V W p)] :
    let : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    ContMDiffVectorBundle n (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) (I.prod J) :=
  -- `V ⊠ W` is the complex tensor product of the pullbacks of `V` and `W` along the projections,
  -- which are `C^n` complex bundles over the real manifold `M × N`.
  have : ContMDiffVectorBundle n F ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) (I.prod J) :=
    Bundle.Pullback.contMDiffVectorBundle contMDiff_fst
  have : ContMDiffVectorBundle n G ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) (I.prod J) :=
    Bundle.Pullback.contMDiffVectorBundle contMDiff_snd
  ContMDiffVectorBundle.tensorProduct_restrictScalars

/-- **External tensor products of `C^n` sections of complex bundles are `C^n`.** For `C^n`
sections `s` of `V` and `t` of `W`, the section `q ↦ s q.1 ⊗ t q.2` of the complex external
tensor product `V ⊠ W` is `C^n` as a map into its total space. -/
theorem TauCeti.ExternalTensor.contMDiff_totalSpace_complexTmul {s : Π x : M, V x}
    {t : Π y : N, W y} (hs : CMDiff n (T% s)) (ht : CMDiff n (T% t)) :
    ContMDiff (I.prod J) ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℂ F G)) n
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor ℂ F G) (E := ExternalTensor ℂ V W) q
        (s q.1 ⊗ₜ[ℂ] t q.2)) :=
  -- The pullbacks of `s` and `t` along the projections are `q ↦ s q.1` and `q ↦ t q.2`; the
  -- closing `rfl` unfolds `ContMDiffMap.fst q` to `q.1` and `ContMDiffMap.snd q` to `q.2`.
  ContMDiff.complexTmul_section (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)
    ((ContMDiffSection.pullback ⟨s, hs⟩
      (ContMDiffMap.fst : C^n⟮I.prod J, M × N; I, M⟯)).contMDiff.congr fun q ↦ by
        erw [ContMDiffSection.pullback_apply]; rfl)
    ((ContMDiffSection.pullback ⟨t, ht⟩
      (ContMDiffMap.snd : C^n⟮I.prod J, M × N; J, N⟯)).contMDiff.congr fun q ↦ by
        erw [ContMDiffSection.pullback_apply]; rfl)
