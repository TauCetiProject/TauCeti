/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# Cut-off frames of an external tensor product in product charts

Let `V → M` and `W → N` be smooth complex vector bundles over real manifolds modelled on `ℝⁿ` and
`ℝᵐ`, and chart `M × N` on `ℝⁿ⁺ᵐ` by `TauCeti.prodEuclideanChartedSpace`. Chart data of `V` (a
chart `e`, a cutoff `ψ` on its target, a trivialization `t`, a smooth function `ρ` supported in
its base set and a basis `b` of the model fibre) and of `W` (`e'`, `φ`, `t'`, `χ`, `b'`) give
chart data of the external tensor product `V ⊠ W`: the product chart `c = e.prodEuclidean e'`, the
product cutoff `θ = e.prodEuclideanCutoff e' ψ φ`, the trivialization
`t ⊠ t' = t.externalTensor ℂ t'`, the product function `ρ ⊠ χ = ρ.prodEuclideanMul χ` and the
product basis `ProjectiveTensor.basis b b'`, whose coordinates we write `ℓ`.
These are the data from which the Sobolev spaces of sections of `V ⊠ W` over `M × N` are read
(`TauCeti.sectionChartReading`): the product function is supported in the base set of the product
trivialization
(`Bundle.Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor`), and so is the
product cutoff read through the product chart when `ψ` and `φ` are read inside the base sets
(`Bundle.Trivialization.symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor`),
as is the source of the product chart when those of `e` and `e'` are
(`Bundle.Trivialization.prodEuclidean_source_subset_baseSet_externalTensor`);
if `ρ = 1` on the support of `ψ` read through `e`, and `χ = 1` on that of `φ` read through `e'`,
then the product function is `1` on the support of the product cutoff read through the product chart
(`ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one`); and products of cutoffs whose
pullbacks add up to `1` on the factors add up to `1` on `M × N`
(`OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply`).

On a section `σ` of `V ⊠ W` with pure tensor values `σ (x, y) = s x ⊗ u y`, these data read
factor by factor:

* the trivialization `t ⊠ t'` reads `v ⊗ w` as the pure tensor of the readings
  of `v` by `t` and of `w` by `t'`
  (`Bundle.Trivialization.continuousLinearMapAt_externalTensor_tmul`);
* the cut-off frame coefficient of `σ` for the product data is the product of the cut-off frame
  coefficients of `s` and `u`
  (`Bundle.Trivialization.cutoffFrameCoeff_externalTensor_apply_of_eq_tmul`);
* dually, the cut-off frame section of the product data at a pure tensor `v ⊗ w` of model vectors
  is the tensor product of the cut-off frame sections of the factors at `v` and `w`
  (`Bundle.Trivialization.cutoffFrameSection_externalTensor_apply`);
* consequently the chart reading `θ · ((ρ ⊠ χ) ℓ((t ⊠ t') σ) ∘ c⁻¹)` of `σ` in the product
  chart `c` with the product cutoff `θ` is the tensor product of the chart readings of `s` and
  `u`, composed with the identification `EuclideanSpace.finAddEquivProd` of `ℝⁿ⁺ᵐ` with `ℝⁿ × ℝᵐ`
  (`Bundle.Trivialization.cutoffPushforwardSchwartz_cutoffFrameCoeff_externalTensor_apply`).

Reading the external product `P ⊗ 1` of an operator `P` on `V` in product charts, with the point
of `N` as a parameter, starts from these factorizations.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the external product of elliptic operators on `V ⊠ W` over `M × N`).
-/

public section

noncomputable section

open Bundle Set Function TauCeti
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap

namespace Bundle.Trivialization

section CutoffFrame

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, AddCommGroup (W y)]
  [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)] [∀ y, TopologicalSpace (W y)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)]
  {t : Trivialization F (π F V)} [MemTrivializationAtlas t]
  {t' : Trivialization G (π G W)} [MemTrivializationAtlas t']
  {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {χ : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯}

attribute [local instance] prodEuclideanChartedSpace

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] in
/-- The product `(x, y) ↦ ρ x χ y` of functions supported in the base sets of `t` and `t'` is
supported in the base set of the trivialization of `V ⊠ W` induced by `t` and `t'`. -/
theorem tsupport_prodEuclideanMul_subset_baseSet_externalTensor (hρ : tsupport ρ ⊆ t.baseSet)
    (hχ : tsupport χ ⊆ t'.baseSet) :
    tsupport (ρ.prodEuclideanMul χ) ⊆ (t.externalTensor ℂ t').baseSet := by
  rw [baseSet_externalTensor]
  exact (ContMDiffMap.tsupport_prodEuclideanMul_subset ρ χ).trans (prod_mono hρ hχ)

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] [ChartedSpace (CoordinateSpace n) M]
  [ChartedSpace (CoordinateSpace m) N] in
/-- A product cutoff `ψ ⊠ φ` of cutoffs whose supports lie, read through the charts `e` and `e'`, in
the base sets of `t` and `t'` has support in the base set of `t ⊠ t'`, read through the product
chart. -/
theorem symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace m)} {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hφ : e'.symm '' tsupport φ ⊆ t'.baseSet) :
    (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' ψ φ) ⊆
      (t.externalTensor ℂ t').baseSet := by
  rintro _ ⟨z, hz, rfl⟩
  have h := OpenPartialHomeomorph.tsupport_prodEuclideanCutoff_subset ψ φ hz
  rw [baseSet_externalTensor, OpenPartialHomeomorph.prodEuclidean_symm_apply]
  exact ⟨hψ ⟨_, h.1, rfl⟩, hφ ⟨_, h.2, rfl⟩⟩

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] [ChartedSpace (CoordinateSpace n) M]
  [ChartedSpace (CoordinateSpace m) N] in
/-- The source of a product chart lies in the base set of `t ⊠ t'` when the sources of the factor
charts lie in the base sets of `t` and `t'`. -/
theorem prodEuclidean_source_subset_baseSet_externalTensor
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace m)} (hE : e.source ⊆ t.baseSet)
    (hE' : e'.source ⊆ t'.baseSet) :
    (e.prodEuclidean e').source ⊆ (t.externalTensor ℂ t').baseSet := by
  rw [OpenPartialHomeomorph.prodEuclidean_source, baseSet_externalTensor]
  exact prod_mono hE hE'

variable [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + m))]
  {κ κ' : Type*} (b : Module.Basis κ ℂ F) (b' : Module.Basis κ' ℂ G)

/-- **Cut-off frame coefficients of pure tensors.** Let `σ` be a smooth section of `V ⊠ W` with
pure tensor values `σ (x, y) = s x ⊗ u y`. Its cut-off frame coefficient for the trivialization
`t.externalTensor ℂ t'`, the product function `(x, y) ↦ ρ x χ y` and the coordinate of index
`(k, k')` of the product basis is the product of the cut-off frame coefficients of `s` for `t`, `ρ`
and `b_k*` and of `u` for `t'`, `χ` and `b'_{k'}*`. -/
theorem cutoffFrameCoeff_externalTensor_apply_of_eq_tmul (hρ : tsupport ρ ⊆ t.baseSet)
    (hχ : tsupport χ ⊆ t'.baseSet)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    (hσ : ∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ V W p)) (k : κ × κ') (p : M × N) :
    (t.externalTensor ℂ t').cutoffFrameCoeff (ρ.prodEuclideanMul χ)
        (tsupport_prodEuclideanMul_subset_baseSet_externalTensor hρ hχ)
        ((ProjectiveTensor.basis b b').coord k).toContinuousLinearMap σ p =
      t.cutoffFrameCoeff ρ hρ (b.coord k.1).toContinuousLinearMap s p.1 *
        t'.cutoffFrameCoeff χ hχ (b'.coord k.2).toContinuousLinearMap u p.2 := by
  simp only [cutoffFrameCoeff_apply, ContMDiffMap.prodEuclideanMul_apply, hσ,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  by_cases hp : p ∈ t.baseSet ×ˢ t'.baseSet
  · rw [continuousLinearMapAt_externalTensor_tmul hp, ProjectiveTensor.basis_repr_mk_tmul]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  · -- Off the product of the base sets, one of the two cutoffs vanishes.
    rcases not_and_or.1 (mem_prod.not.1 hp) with h | h
    · simp [image_eq_zero_of_notMem_tsupport fun h' ↦ h (hρ h')]
    · simp [image_eq_zero_of_notMem_tsupport fun h' ↦ h (hχ h')]

/-- **Cut-off frame sections of a product frame.** At a pure tensor `v ⊗ w` of model vectors, the
cut-off frame section `(ρ ⊠ χ) (t ⊠ t')⁻¹ (v ⊗ w)` of the product frame is the tensor product
`(x, y) ↦ ρ x t⁻¹ v ⊗ χ y t'⁻¹ w` of the cut-off frame sections of the factors. -/
theorem cutoffFrameSection_externalTensor_apply (hρ : tsupport ρ ⊆ t.baseSet)
    (hχ : tsupport χ ⊆ t'.baseSet) (v : F) (w : G) (p : M × N) :
    (t.externalTensor ℂ t').cutoffFrameSection (ρ.prodEuclideanMul χ)
        (tsupport_prodEuclideanMul_subset_baseSet_externalTensor hρ hχ)
        (ProjectiveTensor.mk (v ⊗ₜ[ℂ] w)) p =
      (t.cutoffFrameSection ρ hρ v p.1 ⊗ₜ[ℂ] t'.cutoffFrameSection χ hχ w p.2 :
        ExternalTensor ℂ V W p) := by
  by_cases hp : p ∈ t.baseSet ×ˢ t'.baseSet
  · have hp' : p ∈ (t.externalTensor ℂ t').baseSet := by rwa [baseSet_externalTensor]
    have hvw : ((ρ p.1 * χ p.2 : ℝ) : ℂ) • ProjectiveTensor.mk (v ⊗ₜ[ℂ] w) =
        ProjectiveTensor.mk (((ρ p.1 : ℂ) • v) ⊗ₜ[ℂ] ((χ p.2 : ℂ) • w)) := by
      rw [TensorProduct.smul_tmul_smul, ProjectiveTensor.mk_smul, Complex.ofReal_mul]
    rw [cutoffFrameSection_apply_eq_symmL _ _ _ _ hp',
      t.cutoffFrameSection_apply_eq_symmL _ _ _ hp.1,
      t'.cutoffFrameSection_apply_eq_symmL _ _ _ hp.2, ContMDiffMap.prodEuclideanMul_apply, hvw,
      symmL_apply (R := ℂ) _ hp', externalTensor_symm_apply_tmul hp,
      symmL_apply (R := ℂ) _ hp.1, symmL_apply (R := ℂ) _ hp.2]
  · -- Off the product of the base sets one of the cutoffs vanishes, and both sides are `0`.
    rcases not_and_or.1 (mem_prod.not.1 hp) with h | h
    · have h0 : ρ p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ h (hρ h')
      simp [h0, ExternalTensor.zero_tmul]
    · have h0 : χ p.2 = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ h (hχ h')
      simp [h0, ExternalTensor.tmul_zero]

variable [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace m)}

omit [T2Space M] [T2Space N] in
/-- **Chart readings of pure tensors.** Let `σ` be a smooth section of `V ⊠ W` with pure tensor
values `σ (x, y) = s x ⊗ u y`. Its reading `θ · ((ρ ⊠ χ) ℓ((t ⊠ t') σ) ∘ c⁻¹)` in the product
chart `c = e.prodEuclidean e'` through the product cutoff `θ = e.prodEuclideanCutoff e' ψ φ`, for
the trivialization `t ⊠ t' = t.externalTensor ℂ t'`, the product function
`ρ ⊠ χ = ρ.prodEuclideanMul χ` and the coordinate `ℓ` of index `(k, k')` of the product basis, is
the tensor product of the readings of `s` in `e` through `ψ` and of `u` in `e'` through `φ`,
composed with `EuclideanSpace.finAddEquivProd`. -/
theorem cutoffPushforwardSchwartz_cutoffFrameCoeff_externalTensor_apply
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (hρ : tsupport ρ ⊆ t.baseSet) (hχ : tsupport χ ⊆ t'.baseSet)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    (hσ : ∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ V W p)) (k : κ × κ')
    (z : CoordinateSpace (n + m)) :
    (e.prodEuclidean e').cutoffPushforwardSchwartz
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
        (e.prodEuclideanCutoff e' ψ φ)
        ((t.externalTensor ℂ t').cutoffFrameCoeff (ρ.prodEuclideanMul χ)
          (tsupport_prodEuclideanMul_subset_baseSet_externalTensor hρ hχ)
          ((ProjectiveTensor.basis b b').coord k).toContinuousLinearMap σ) z =
      SchwartzMap.prodSMul
        (e.cutoffPushforwardSchwartz he ψ
          (t.cutoffFrameCoeff ρ hρ (b.coord k.1).toContinuousLinearMap s))
        (e'.cutoffPushforwardSchwartz he' φ
          (t'.cutoffFrameCoeff χ hχ (b'.coord k.2).toContinuousLinearMap u))
        (EuclideanSpace.finAddEquivProd z) :=
  OpenPartialHomeomorph.cutoffPushforwardSchwartz_prodEuclideanCutoff_apply he he' ψ φ _ _ _
    (cutoffFrameCoeff_externalTensor_apply_of_eq_tmul b b' hρ hχ hσ k) z

end CutoffFrame

end Bundle.Trivialization
