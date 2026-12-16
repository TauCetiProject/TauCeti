/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Truncated amplifications on external tensor products have smooth kernels

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ²`, with finite measures `μ` and `ν`
having smooth positive densities, and let `E → M` and `E₂ → N` be smooth complex vector bundles
whose Hermitian metrics are smooth. Chart `M × N` on `ℝⁿ⁺ⁿ²` by products of charts
(`TauCeti.prodEuclideanChartedSpace`), so that the classical pseudodifferential operators between
bundles over `M × N` are defined, and give the complex external tensor product `E ⊠ E₂` its
tensor product Hermitian metric. The space `L²(E ⊠ E₂, μ ⊗ ν)` is the completed Hilbert tensor
product `L²(E, μ) ⊗̂ L²(E₂, ν)` through the unitary `U` sending `f ⊗ g` to `(x, y) ↦ f x ⊗ g y`
(`TauCeti.LpSection.completedTensorProdEquiv`), so Hilbert bases `b` of `L²(E, μ)` and `b'` of
`L²(E₂, ν)` give the product basis `B = b ⊠ b'` of `L²(E ⊠ E₂, μ ⊗ ν)`
(`HilbertBasis.externalTensor`).

This file shows that when `b` and `b'` consist of classes of smooth sections `uᵢ` and `vⱼ`, as the
eigenbases of elliptic operators do, the amplification `S ⊗ 1` of a bounded operator
`S : L²(E, μ) → L²(F, μ)`, read on `L²(E ⊠ E₂)` through `U` and composed with the projection
`Π_s` onto the vectors `B (i, j)`, `(i, j) ∈ s`, of a finite set `s`, is given on smooth sections by
an operator of order `-∞` on `M × N`, as soon as `S` sends the `bᵢ` involved to classes of smooth
sections `wᵢ`, as a smoothing operator does
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_rTensorCompletion`).
The same holds for `1 ⊗ S'` with `S' : L²(E₂, ν) → L²(F₂, ν)`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_lTensorCompletion`).

Such truncations, with `Π_R` the spectral truncation at `R²` of the shifted connection Laplacian
of `E ⊠ E₂`, which keeps finitely many products of eigensections, are how the bounded amplified
terms `S ⊗ 1` of the external product of two elliptic operators, such as the smoothing remainders
of the factors, are approximated by finite-rank operators in the operator norm from `H¹`; for real
bundles the error is at most `‖S‖ / R`
(`CovariantDerivative.SobolevH1.norm_comp_toLp_sub_comp_projection_tensorProduct_comp_toLp_le`).
This file shows that the truncated operators are operators of order `-∞` between bundles over
`M × N`, so that they may be added to classical pseudodifferential operators on the product. It is
the bundle form of
`TauCeti.Manifold.SobolevH1.exists_rTensorCompletion_comp_projection_eq_integralOperatorL2`
for functions.

## The argument

The operator `(S ⊗ 1) Π_s` sends `f` to `∑_{(i, j) ∈ s} ⟪B (i, j), f⟫ (S ⊗ 1) B (i, j)`, and
`(S ⊗ 1) B (i, j)` is the class of the smooth section `wᵢ ⊠ vⱼ : (x, y) ↦ wᵢ x ⊗ vⱼ y`. A finite sum
of rank-one operators `f ↦ ⟪[σ], f⟫ [τ]` built from smooth sections is an operator of order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset`,
from `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul`),
provided the measure has a smooth positive density, which holds for `μ ⊗ ν`
(`TauCeti.HasSmoothPositiveDensity.prod`), and the Hermitian metric of the source bundle is smooth.
The tensor product metric of `E ⊠ E₂` is smooth
(`TauCeti.isContMDiffRiemannianBundle_externalTensor_rclikeToReal`): on the frame vectors
`t⁻¹ (a • bₖ) ⊗ t'⁻¹ cₗ`, `a ∈ {1, i}`, of the real bundle underlying `E ⊠ E₂`, the real part of
the metric is the real part of a product of Hermitian pairings of frame vectors of `E` and of `E₂`,
which are smooth.

## Main results

* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset`:
  on a compact manifold, `T ∘ Π_s` is given on smooth sections by an operator of order `-∞` when
  the basis vectors `B i`, `i ∈ s`, and their images under `T` are classes of smooth sections.
* `TauCeti.isContMDiffRiemannianBundle_externalTensor_rclikeToReal`: the Hermitian metric of
  `E ⊠ E₂` is smooth for the Euclidean product charts.
* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_rTensorCompletion`,
  `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_lTensorCompletion`:
  the truncated amplifications `(S ⊗ 1) Π_s` and `(1 ⊗ S') Π_s` have order `-∞` on `M × N`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (the product of two elliptic operators, and the approximation of operators by finite-rank
  operators built from eigensections).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace TensorProduct ComplexConjugate

namespace TauCeti

/-! ### Finite-rank truncations on one manifold -/

section FiniteRank

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]

/-- **Finite-rank truncations by smooth sections have order `-∞`.** On a compact manifold, let `μ`
be a finite measure with a smooth positive density, let the Hermitian metric of `E` be smooth, and
let `B` be a Hilbert basis of `L²(E, μ)`. For a finite set `s` of indices such that every `B i`,
`i ∈ s`, is the class of a smooth section `uᵢ`, and a linear map `T : L²(E, μ) → L²(F, μ)` sending
every such `B i` to the class of a smooth section `wᵢ`, the operator `T ∘ Π_s`, where
`Π_s = B.projection s`, is given on smooth sections by an operator `Q` of order `-∞`:
`[Q σ] = T (Π_s [σ])`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    {ι : Type*} (B : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)) (s : Finset ι)
    {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : ∀ i ∈ s, ContMDiffSection.toLp 2 μ (u i) = B i)
    (T : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ W F 2 μ)
    {w : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hw : ∀ i ∈ s, T (B i) = ContMDiffSection.toLp 2 μ (w i)) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 μ (Q σ) = T (B.projection s (ContMDiffSection.toLp 2 μ σ)) := by
  obtain ⟨Q, hQ, hQσ⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul s u w
      (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he) hE
  refine ⟨Q, hQ, fun σ ↦ ?_⟩
  rw [hQσ, B.projection_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_smul, hw i hi, hu i hi]

end FiniteRank

/-! ### External tensor products over a product -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [∀ x, FiniteDimensional ℂ (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ y, NormedAddCommGroup (F₂ y)]
  [∀ y, InnerProductSpace ℂ (F₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)] [FiberBundle W₂ F₂]
  [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)]

omit [FiniteDimensional ℂ V] [∀ x, FiniteDimensional ℂ (E x)] in
/-- The Hermitian pairing `x ↦ ⟪t⁻¹ v, t⁻¹ v'⟫` of two frame vectors of an atlas trivialization
`t` of a bundle whose Hermitian metric is smooth is smooth on the base set of `t`. -/
private theorem contMDiffOn_inner_symmL_symmL
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (v v' : V) :
    ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞
      (fun x ↦ ⟪t.symmL ℂ x v, t.symmL ℂ x v'⟫_ℂ) t.baseSet := by
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  have hs (v : V) : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
      ∞ (fun x ↦ TotalSpace.mk' V x (t.symmL ℂ x v)) t.baseSet :=
    (t.contMDiffOn_section_symm subset_rfl (contMDiffOn_const (c := v))).congr fun y hy ↦ by
      rw [t.symmL_apply (R := ℂ) hy]
  exact ((hs v).extendRCLike_innerₗ_bundle (hs v')).congr fun x _ ↦
    (extendRCLike_innerₗ_eq_inner _ _).symm

/-- The Hermitian metric of `E ⊠ E₂` is smooth for the product model `ℝⁿ × ℝⁿ²` of `M × N`. -/
private theorem isContMDiffRiemannianBundle_externalTensor_rclikeToReal_prod
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ E E₂ p)
    IsContMDiffRiemannianBundle (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n₂)) ∞
      (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ E E₂ p)
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ V₂
  -- The real basis `(bₖ ⊗ cₗ, i • (bₖ ⊗ cₗ))` of the model fibre.
  refine isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame
    (Complex.basisOneI.smulTower (ProjectiveTensor.basis b c)) fun p k l ↦ ?_
  set t := trivializationAt V E p.1
  set t' := trivializationAt V₂ E₂ p.2
  have he : trivializationAt (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) p =
      t.externalTensor ℂ t' := ExternalTensor.trivializationAt_eq p
  have hbase : (trivializationAt (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) p).baseSet =
      t.baseSet ×ˢ t'.baseSet := by
    rw [he, Trivialization.baseSet_externalTensor]
  -- On the base set the frame vectors are `t⁻¹ (a • bₖ) ⊗ t'⁻¹ cₗ` with `a ∈ {1, i}`.
  have hframe (k : Fin 2 × (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V₂))) {q : M × N}
      (hq : q ∈ (trivializationAt (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) p).baseSet) :
      (trivializationAt (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) p).localFrame
          (Complex.basisOneI.smulTower (ProjectiveTensor.basis b c)) k q =
        (t.symmL ℂ q.1 (Complex.basisOneI k.1 • b k.2.1) ⊗ₜ[ℂ] t'.symmL ℂ q.2 (c k.2.2) :
          ExternalTensor ℂ E E₂ q) := by
    have hq' : q ∈ t.baseSet ×ˢ t'.baseSet := hbase ▸ hq
    rw [← Manifold.symmL_basis_eq_localFrame, Trivialization.symmL_apply _ hq,
      Module.Basis.smulTower_apply, ProjectiveTensor.basis_apply, ← ProjectiveTensor.mk_smul,
      TensorProduct.smul_tmul', he, Trivialization.externalTensor_symm_apply_tmul hq',
      t.symmL_apply (R := ℂ) hq'.1, t'.symmL_apply (R := ℂ) hq'.2]
  have hmaps₁ : MapsTo Prod.fst
      (trivializationAt (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) p).baseSet t.baseSet :=
    fun q hq ↦ (hbase ▸ hq).1
  have hmaps₂ : MapsTo Prod.snd
      (trivializationAt (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) p).baseSet
      t'.baseSet :=
    fun q hq ↦ (hbase ▸ hq).2
  -- The real inner product of two frame vectors is the real part of the product of these
  -- pairings.
  refine (Complex.reCLM.contMDiff.comp_contMDiffOn
    (((contMDiffOn_inner_symmL_symmL hE t (Complex.basisOneI k.1 • b k.2.1)
      (Complex.basisOneI l.1 • b l.2.1)).comp contMDiff_fst.contMDiffOn hmaps₁).mul
        ((contMDiffOn_inner_symmL_symmL hE₂ t' (c k.2.2) (c l.2.2)).comp
          contMDiff_snd.contMDiffOn hmaps₂))).congr fun q hq ↦ ?_
  rw [hframe k hq, hframe l hq, inner_real_eq_re_inner ℂ]
  simp only [Function.comp_apply, Complex.reCLM_apply, Pi.mul_apply]
  -- `ExternalTensor.inner_tmul`, up to unfolding `RCLike.re` for `ℂ`.
  exact congrArg RCLike.re (ExternalTensor.inner_tmul _ _ _ _)

/-- **The Hermitian metric of a complex external tensor product is smooth.** If the Hermitian
metrics of `E` and `E₂` are smooth, in the sense that their real parts are smooth Riemannian
metrics, then so is the tensor product metric `⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫` of the complex
external tensor product `E ⊠ E₂` over `M × N`, charted on `ℝⁿ⁺ⁿ²` by
`TauCeti.prodEuclideanChartedSpace`, with the real structure of `E ⊠ E₂` obtained by restricting
scalars. -/
theorem isContMDiffRiemannianBundle_externalTensor_rclikeToReal
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ E E₂ p)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (ProjectiveTensor ℂ V V₂)
      (ExternalTensor ℂ E E₂) := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ E E₂ p)
  have := isContMDiffRiemannianBundle_externalTensor_rclikeToReal_prod hE hE₂
  exact IsContMDiffRiemannianBundle.prodEuclideanChartedSpace

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsFiniteMeasure ν] [ContinuousFiberNorm V₂ E₂] [ContinuousFiberNorm W₂ F₂]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] in
/-- The pure tensor `(x, y) ↦ u x ⊗ v y` of smooth sections `u` of `E` and `v` of `E₂` is a smooth
section of `E ⊠ E₂` for the Euclidean product charts, and its class in `L²(E ⊠ E₂, μ ⊗ ν)` is the
pointwise tensor of the classes of `u` and `v`. -/
private theorem exists_toLp_eq_prodTmul (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    ∃ σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯,
      ContMDiffSection.toLp 2 (μ.prod ν) σ =
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν v) := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ :=
    ⟨fun p ↦ (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p),
      contMDiff_section_prodEuclideanChartedSpace_iff.2
        (ExternalTensor.contMDiff_totalSpace_tmul_complex u.contMDiff v.contMDiff)⟩
  refine ⟨σ, ?_⟩
  rw [LpSection.ext_iff]
  filter_upwards [ContMDiffSection.coeFn_toLp 2 (μ.prod ν) σ,
    LpSection.coeFn_prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν v),
    Measure.quasiMeasurePreserving_fst.ae (ContMDiffSection.coeFn_toLp 2 μ u),
    Measure.quasiMeasurePreserving_snd.ae (ContMDiffSection.coeFn_toLp 2 ν v)]
    with p h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- **The truncated amplification `(S ⊗ 1) Π_s` has order `-∞` on `M × N`.** Let `μ` and `ν` have
smooth positive densities, let the Hermitian metrics of `E` and `E₂` be smooth, and let the
classes of smooth sections `uᵢ` of `E` and `vⱼ` of `E₂` form Hilbert bases `b` of `L²(E, μ)` and
`b'` of `L²(E₂, ν)`. For a bounded operator `S : L²(E, μ) → L²(F, μ)` and a finite set `s` of pairs
of indices such that `S bᵢ` is the class of a smooth section `wᵢ` of `F` for every `(i, j) ∈ s`, as
for a smoothing operator, the amplification `S ⊗ 1`, read on `L²(E ⊠ E₂, μ ⊗ ν)` through the
unitary `U` of `TauCeti.LpSection.completedTensorProdEquiv` and composed with the projection
`Π_s` onto the vectors `B (i, j) = [uᵢ ⊠ vⱼ]`, `(i, j) ∈ s`, of the product basis
`B = b ⊠ b'`, is given on smooth sections of `E ⊠ E₂` over `M × N`, charted by
`TauCeti.prodEuclideanChartedSpace`, by an operator `Q` of order `-∞` from `E ⊠ E₂` to `F ⊠ E₂`:
`[Q σ] = U ((S ⊗ 1) (U⁻¹ (Π_s [σ])))`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_rTensorCompletion
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {ι κ : Type*} {b : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)}
    {b' : HilbertBasis κ ℂ (LpSection ℂ V₂ E₂ 2 ν)} {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hu : ∀ i, ContMDiffSection.toLp 2 μ (u i) = b i)
    (hv : ∀ j, ContMDiffSection.toLp 2 ν (v j) = b' j)
    (S : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ) (s : Finset (ι × κ))
    {w : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hw : ∀ p ∈ s, S (b p.1) = ContMDiffSection.toLp 2 μ (w p.1)) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂, ExternalTensor ℂ F E₂⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          LpSection.completedTensorProdEquiv (S.rTensorCompletion (LpSection ℂ V₂ E₂ 2 ν)
            (LpSection.completedTensorProdEquiv.symm
              ((b.externalTensor b').projection s (ContMDiffSection.toLp 2 (μ.prod ν) σ)))) := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  choose σ hσ using fun p : ι × κ ↦ exists_toLp_eq_prodTmul (μ := μ) (ν := ν) (u p.1) (v p.2)
  choose τ hτ using fun p : ι × κ ↦ exists_toLp_eq_prodTmul (μ := μ) (ν := ν) (w p.1) (v p.2)
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset
    (hμ.prod hν) (isContMDiffRiemannianBundle_externalTensor_rclikeToReal hE hE₂)
    (b.externalTensor b') s (u := σ)
    (fun p _ ↦ by rw [hσ, HilbertBasis.externalTensor_apply, hu, hv])
    (((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := W) (V := F) (G := V₂)
        (W := E₂) (μ := μ) (ν := ν)).toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
      S.rTensorCompletion (LpSection ℂ V₂ E₂ 2 ν) ∘L
        ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V) (V := E) (G := V₂) (W := E₂)
          (μ := μ) (ν := ν)).symm.toContinuousLinearEquiv : _ →L[ℂ] _)).toLinearMap (w := τ)
    (fun p hp ↦ by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        HilbertBasis.externalTensor_apply, LpSection.completedTensorProdEquiv_symm_prodTmul,
        ContinuousLinearMap.rTensorCompletion_tmul, LpSection.completedTensorProdEquiv_coe_tmul]
      rw [hτ, hw p hp, hv])

/-- **The truncated amplification `(1 ⊗ S') Π_s` has order `-∞` on `M × N`.** Let `μ` and `ν` have
smooth positive densities, let the Hermitian metrics of `E` and `E₂` be smooth, and let the
classes of smooth sections `uᵢ` of `E` and `vⱼ` of `E₂` form Hilbert bases `b` of `L²(E, μ)` and
`b'` of `L²(E₂, ν)`. For a bounded operator `S' : L²(E₂, ν) → L²(F₂, ν)` and a finite set `s` of
pairs of indices such that `S' b'ⱼ` is the class of a smooth section `w'ⱼ` of `F₂` for every
`(i, j) ∈ s`, the amplification `1 ⊗ S'`, read on `L²(E ⊠ E₂, μ ⊗ ν)` through the unitary `U` of
`TauCeti.LpSection.completedTensorProdEquiv` and composed with the projection `Π_s` onto the
vectors `B (i, j) = [uᵢ ⊠ vⱼ]`, `(i, j) ∈ s`, of the product basis `B = b ⊠ b'`, is given on smooth
sections of `E ⊠ E₂` over `M × N`, charted by `TauCeti.prodEuclideanChartedSpace`, by an operator
`Q` of order `-∞` from `E ⊠ E₂` to `E ⊠ F₂`: `[Q σ] = U ((1 ⊗ S') (U⁻¹ (Π_s [σ])))`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_lTensorCompletion
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {ι κ : Type*} {b : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)}
    {b' : HilbertBasis κ ℂ (LpSection ℂ V₂ E₂ 2 ν)} {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hu : ∀ i, ContMDiffSection.toLp 2 μ (u i) = b i)
    (hv : ∀ j, ContMDiffSection.toLp 2 ν (v j) = b' j)
    (S' : LpSection ℂ V₂ E₂ 2 ν →L[ℂ] LpSection ℂ W₂ F₂ 2 ν) (s : Finset (ι × κ))
    {w' : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hw' : ∀ p ∈ s, S' (b' p.2) = ContMDiffSection.toLp 2 ν (w' p.2)) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂, ExternalTensor ℂ E F₂⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          LpSection.completedTensorProdEquiv (S'.lTensorCompletion (LpSection ℂ V E 2 μ)
            (LpSection.completedTensorProdEquiv.symm
              ((b.externalTensor b').projection s (ContMDiffSection.toLp 2 (μ.prod ν) σ)))) := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  choose σ hσ using fun p : ι × κ ↦ exists_toLp_eq_prodTmul (μ := μ) (ν := ν) (u p.1) (v p.2)
  choose τ hτ using fun p : ι × κ ↦ exists_toLp_eq_prodTmul (μ := μ) (ν := ν) (u p.1) (w' p.2)
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset
    (hμ.prod hν) (isContMDiffRiemannianBundle_externalTensor_rclikeToReal hE hE₂)
    (b.externalTensor b') s (u := σ)
    (fun p _ ↦ by rw [hσ, HilbertBasis.externalTensor_apply, hu, hv])
    (((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V) (V := E) (G := W₂)
        (W := F₂) (μ := μ) (ν := ν)).toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
      S'.lTensorCompletion (LpSection ℂ V E 2 μ) ∘L
        ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V) (V := E) (G := V₂) (W := E₂)
          (μ := μ) (ν := ν)).symm.toContinuousLinearEquiv : _ →L[ℂ] _)).toLinearMap (w := τ)
    (fun p hp ↦ by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        HilbertBasis.externalTensor_apply, LpSection.completedTensorProdEquiv_symm_prodTmul,
        ContinuousLinearMap.lTensorCompletion_tmul, LpSection.completedTensorProdEquiv_coe_tmul]
      rw [hτ, hw' p hp, hu])

end TauCeti
