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
(`TauCeti.ExternalTensor.contMDiff_totalSpace_tmul_complex`), so it is a `C^n` section of `V ⊠ W`
(`ContMDiffSection.externalTensorComplex`), supported in the product of the supports of `s` and `t`
(`ContMDiffSection.tsupport_externalTensorComplex_subset`). It is complex-bilinear in `s` and `t`,
so it is a complex-linear map on the algebraic tensor product of the spaces of `C^n` sections
(`ContMDiffSection.externalTensorComplexₗ`).

The `C^n` structure of `TauCeti.ExternalTensor 𝕜 V W` requires the fibres to be vector spaces
over the field of the base models, so over real bases it covers only real external tensor
products. The complex external tensor product is the complex tensor product of the pullbacks of `V`
and `W` along the two projections, so both statements follow from those for complex tensor products
over a real base (`ContMDiffVectorBundle.tensorProduct_restrictScalars`,
`ContMDiff.tmul_section_complex`). They make `V ⊠ W` a smooth complex bundle over the real manifold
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
  let : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  -- `V ⊠ W` is the complex tensor product of the pullbacks of `V` and `W` along the projections,
  -- which are `C^n` complex bundles over the real manifold `M × N`.
  ContMDiffVectorBundle.tensorProduct_restrictScalars

/-- **External tensor products of `C^n` sections of complex bundles are `C^n`.** For `C^n`
sections `s` of `V` and `t` of `W`, the section `q ↦ s q.1 ⊗ t q.2` of the complex external
tensor product `V ⊠ W` is `C^n` as a map into its total space. -/
theorem TauCeti.ExternalTensor.contMDiff_totalSpace_tmul_complex {s : Π x : M, V x}
    {t : Π y : N, W y} (hs : CMDiff n (T% s)) (ht : CMDiff n (T% t)) :
    ContMDiff (I.prod J) ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℂ F G)) n
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor ℂ F G) (E := ExternalTensor ℂ V W) q
        (s q.1 ⊗ₜ[ℂ] t q.2)) :=
  -- The sections `q ↦ s q.1` and `q ↦ t q.2` of the pullbacks of `V` and `W` along the projections
  -- lift to `T% s ∘ Prod.fst` and `T% t ∘ Prod.snd` in the original total spaces. `simp` cannot
  -- rewrite with `Pullback.lift_mk` here, since the pullback fibre `(fst *ᵖ V) q` is only
  -- definitionally `V q.1`, so these lifts are matched by unification.
  ContMDiff.tmul_section_complex (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)
    ((Bundle.Pullback.contMDiff_iff _ contMDiff_fst).2 ⟨contMDiff_id, hs.comp contMDiff_fst⟩)
    ((Bundle.Pullback.contMDiff_iff _ contMDiff_snd).2 ⟨contMDiff_id, ht.comp contMDiff_snd⟩)

/-- The **external tensor product** `(x, y) ↦ s x ⊗ t y` of a `C^n` section `s` of the complex
bundle `V` over `M` and a `C^n` section `t` of the complex bundle `W` over `N`, a `C^n` section of
the complex external tensor product `V ⊠ W` over `M × N`. It is the complex counterpart, over real
bases, of `ContMDiffSection.externalTensor`. -/
def ContMDiffSection.externalTensorComplex (s : Cₛ^n⟮I; F, V⟯) (t : Cₛ^n⟮J; G, W⟯) :
    Cₛ^n⟮I.prod J; ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯ where
  toFun p := s p.1 ⊗ₜ[ℂ] t p.2
  contMDiff_toFun := ExternalTensor.contMDiff_totalSpace_tmul_complex s.contMDiff t.contMDiff

/-- The complex external tensor product of sections is `(x, y) ↦ s x ⊗ t y`. -/
@[simp]
theorem ContMDiffSection.externalTensorComplex_apply (s : Cₛ^n⟮I; F, V⟯) (t : Cₛ^n⟮J; G, W⟯)
    (p : M × N) :
    s.externalTensorComplex t p = (s p.1 ⊗ₜ[ℂ] t p.2 : ExternalTensor ℂ V W p) :=
  (rfl)

/-- The external tensor product of sections of complex bundles is supported in the product of the
supports of the factors. -/
theorem ContMDiffSection.tsupport_externalTensorComplex_subset (s : Cₛ^n⟮I; F, V⟯)
    (t : Cₛ^n⟮J; G, W⟯) :
    (s.externalTensorComplex t).tsupport ⊆ s.tsupport ×ˢ t.tsupport := by
  rw [tsupport_def, tsupport_def, tsupport_def, ← closure_prod_eq]
  refine closure_mono fun p hp ↦ ⟨fun h ↦ hp ?_, fun h ↦ hp ?_⟩
  · rw [externalTensorComplex_apply, h, ExternalTensor.zero_tmul]
  · rw [externalTensorComplex_apply, h, ExternalTensor.tmul_zero]

section Linear

variable [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W]
  [∀ p, Module ℝ (ExternalTensor ℂ V W p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]

/-- The **external tensor product of sections as a linear map**: the complex-linear map
`s ⊗ t ↦ ((x, y) ↦ s x ⊗ t y)` from the algebraic tensor product of the spaces of `C^n` sections of
the complex bundles `V` over `M` and `W` over `N` to the `C^n` sections of the complex external
tensor product `V ⊠ W` over `M × N`, lifted from `ContMDiffSection.externalTensorComplex`. -/
def ContMDiffSection.externalTensorComplexₗ :
    Cₛ^n⟮I; F, V⟯ ⊗[ℂ] Cₛ^n⟮J; G, W⟯ →ₗ[ℂ]
      Cₛ^n⟮I.prod J; ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯ :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun s t ↦ s.externalTensorComplex t)
    (fun s s' t ↦ by ext p; simp [ExternalTensor.add_tmul])
    (fun c s t ↦ by ext p; simp [ExternalTensor.smul_tmul'])
    (fun s t t' ↦ by ext p; simp [ExternalTensor.tmul_add])
    (fun c s t ↦ by ext p; simp)

/-- The external tensor product of sections as a linear map sends `s ⊗ t` to
`(x, y) ↦ s x ⊗ t y`. -/
@[simp]
theorem ContMDiffSection.externalTensorComplexₗ_tmul (s : Cₛ^n⟮I; F, V⟯) (t : Cₛ^n⟮J; G, W⟯) :
    ContMDiffSection.externalTensorComplexₗ (s ⊗ₜ[ℂ] t) = s.externalTensorComplex t :=
  TensorProduct.lift.tmul _ _

end Linear
