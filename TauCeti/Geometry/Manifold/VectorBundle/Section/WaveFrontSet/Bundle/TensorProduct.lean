/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Bundle.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Bundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.TensorProduct.Cone

/-!
# External tensor products of distributional sections of vector bundles

Let `M` and `N` be boundaryless Hausdorff `σ`-compact manifolds modelled on finite-dimensional real
inner product spaces, with `M × N` given the Euclidean product model `I.prodWithLp J`, and let
`V → M` and `W → N` be smooth real vector bundles of finite rank. The **external tensor product**
of a distributional section `S` of `V` and a distributional section `T` of `W` is the
distributional section `S ⊠ T` of the external tensor product bundle `V ⊠ W`
(`TauCeti.ExternalTensor`), whose fibre over `(x, y)` is `V x ⊗ W y`
(`TauCeti.BundleDistribution.bundleTensorProduct`). It is the product of distributions

`S ⊠ T = (S ⊗ 1) (1 ⊗ T)`,

where `S ⊗ 1 = π₁^* S` and `1 ⊗ T = π₂^* T` are the pullbacks along the two projections
(`TauCeti.fstWithLp`, `TauCeti.sndWithLp`, `TauCeti.BundleDistribution.bundlePullback`), and the
product is that of distributional sections of the two pullback bundles
(`TauCeti.BundleDistribution.bundleProduct`), whose tensor product is `V ⊠ W`. For distributions on
open sets of Euclidean spaces this formula is the identity `u ⊗ v = (u ⊗ 1) (1 ⊗ v)`, whose two
factors have wave front sets in complementary directions. It is the counterpart for distributional
sections of the tensor product `TauCeti.BundleDistribution.tensorProduct` of scalar distributions,
which is defined chart by chart. It differs from `TauCeti.BundleTest.externalTensorProduct`, which
pairs functionals on the tests of `V` and of `W` into a functional on the tests of `V ⊠ W`: the
tests of a distributional section of `V ⊠ W` are the `V ⊠ W`-dual densities on `M × N` instead.

No hypothesis is needed. The projections are submersions, so every distribution pulls back along
them (`TauCeti.BundleDistribution.comp_mfderiv_fstWithLp_ne_zero`). A covector of the wave front
set of `S ⊗ 1` vanishes on `T N`, and one of `1 ⊗ T` vanishes on `T M`, so no covector of the
first is opposite to one of the second
(`TauCeti.BundleDistribution.noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp`), and the
product is defined.

For covector fields `ε` of `V` and `φ` of `W`, the contraction of `S ⊠ T` with the pulled-back
tensor product `π₁^* ε ⊗ π₂^* φ` is

`⟨S ⊠ T, π₁^* ε ⊗ π₂^* φ⟩ = (π₁^* ⟨S, ε⟩) (π₂^* ⟨T, φ⟩)`

(`TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleTensorProduct`). The external tensor
product is characterized by its contractions with the tensor products `α ⊗ β` of arbitrary
covector fields `α` and `β` of the pullbacks of `V` and `W` along the two projections: a
distributional section `R` of `V ⊠ W` is `S ⊠ T` exactly when `⟨R, α ⊗ β⟩ = ⟨S ⊗ 1, α⟩ ⟨1 ⊗ T, β⟩`
for all such `α` and `β` (`TauCeti.BundleDistribution.eq_bundleTensorProduct_iff`). Its wave front
set obeys Hörmander's bound in the fixed cone `Γ₁ ⊠ Γ₂` (`TauCeti.BundleDistribution.tensorCone`):

`WF(S ⊠ T) ⊆ WF(S) ⊠ WF(T)`

(`TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset`), where the cone `Γ₁ ⊠ Γ₂`
consists of the nonzero covectors `ζ` at `(x, y)` whose restriction to `T_x M` is `0` or in `Γ₁`,
and whose restriction to `T_y N` is `0` or in `Γ₂`. The bound follows from the bounds for the
pullbacks, which lie in the cones `Γ₁ ⊠ ∅` and `∅ ⊠ Γ₂`
(`TauCeti.BundleDistribution.covectorPullback_fstWithLp_subset_tensorCone`,
`TauCeti.BundleDistribution.covectorPullback_sndWithLp_subset_tensorCone`), and from the bound for
products, since the sums of covectors of these two cones lie in `Γ₁ ⊠ Γ₂`
(`TauCeti.BundleDistribution.productCone_tensorCone_empty_right_tensorCone_empty_left_subset`).

## Main declarations

* `TauCeti.BundleDistribution.bundleTensorProduct`: the external tensor product `S ⊠ T`, with its
  defining equation `TauCeti.BundleDistribution.bundleTensorProduct_def`.
* `TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleTensorProduct`: its contraction
  with `π₁^* ε ⊗ π₂^* φ`, for covector fields `ε` of `V` and `φ` of `W`.
* `TauCeti.BundleDistribution.eq_bundleTensorProduct_iff`: its characterization by the
  contractions with `α ⊗ β`, for covector fields `α` and `β` of the pullbacks of `V` and `W`,
  which are the products of the contractions of `S ⊗ 1` with `α` and of `1 ⊗ T` with `β`.
* `TauCeti.BundleDistribution.add_bundleTensorProduct`,
  `TauCeti.BundleDistribution.bundleTensorProduct_add`,
  `TauCeti.BundleDistribution.smul_bundleTensorProduct`,
  `TauCeti.BundleDistribution.bundleTensorProduct_smul`: bilinearity.
* `TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset`,
  `TauCeti.BundleDistribution.waveFrontSet_bundleTensorProduct_subset_tensorCone`: its wave front
  set lies in `WF(S) ⊠ WF(T)`, hence in `Γ₁ ⊠ Γ₂` when `WF(S) ⊆ Γ₁` and `WF(T) ⊆ Γ₂`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product), Theorem 8.2.10 (the
  product of distributions) and §8.2 (wave front sets on manifolds and for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 4.6 (the tensor product of distributions).
-/

public section

noncomputable section

open Bundle Set WithLp
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.BundleDistribution

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-! ### The external tensor product -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]

/-- The fibres `V x ⊗ W y` of the tensor product of the pullbacks of `V` and `W` along the two
projections, which are by definition those of `V ⊠ W`, carry their module topology, as those of
`TauCeti.ExternalTensor` do. This is the topology on the fibres of the bundle of the product of
`S ⊗ 1` and `1 ⊗ T`. -/
instance (p : M × N) : TopologicalSpace ((ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p ⊗[ℝ]
    (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p) :=
  moduleTopology ℝ _

instance (p : M × N) : IsModuleTopology ℝ ((ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p ⊗[ℝ]
    (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p) :=
  ⟨rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- The wave front set of the pullback `S ⊗ 1` of a distributional section of `V` along the first
projection lies in `WF(S) ⊠ ∅`. -/
theorem waveFrontSet_bundlePullback_fstWithLp_subset (S : BundleDistribution I M F V) :
    BundleTest.waveFrontSet (I.prodWithLp J)
        (S.bundlePullback (fstWithLp I M J N)
          (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S)) ⊆
      tensorCone (BundleTest.waveFrontSet I S) (∅ : Set (CotangentBundle J N)) :=
  fun _ hp ↦ covectorPullback_fstWithLp_subset_tensorCone
    (fun _ hp ↦ (BundleTest.mem_waveFrontSet_iff.1 hp).1)
    (ContMDiffMap.mem_covectorPullback.2 (waveFrontSet_bundlePullback_subset _ _ hp))

/-- The wave front set of the pullback `1 ⊗ T` of a distributional section of `W` along the second
projection lies in `∅ ⊠ WF(T)`. -/
theorem waveFrontSet_bundlePullback_sndWithLp_subset (T : BundleDistribution J N F' W) :
    BundleTest.waveFrontSet (I.prodWithLp J)
        (T.bundlePullback (sndWithLp I M J N)
          (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)) ⊆
      tensorCone (∅ : Set (CotangentBundle I M)) (BundleTest.waveFrontSet J T) :=
  fun _ hp ↦ covectorPullback_sndWithLp_subset_tensorCone
    (fun _ hp ↦ (BundleTest.mem_waveFrontSet_iff.1 hp).1)
    (ContMDiffMap.mem_covectorPullback.2 (waveFrontSet_bundlePullback_subset _ _ hp))

/-- **`S ⊗ 1` and `1 ⊗ T` can be multiplied.** No covector of the wave front set of the pullback of
`S` along the first projection is opposite to a covector of the wave front set of the pullback of
`T` along the second. -/
theorem noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp (S : BundleDistribution I M F V)
    (T : BundleDistribution J N F' W) :
    NoOppositeCovectors (S.bundlePullback (fstWithLp I M J N)
          (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S))
      (T.bundlePullback (sndWithLp I M J N)
          (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)) :=
  noOppositeCovectors_iff.2 fun _ _ hξ hη ↦
    neg_notMem_tensorCone_empty_left_of_mem_tensorCone_empty_right
      (waveFrontSet_bundlePullback_fstWithLp_subset S hξ)
      (waveFrontSet_bundlePullback_sndWithLp_subset T hη)

variable (S : BundleDistribution I M F V) (T : BundleDistribution J N F' W)

/-- **The external tensor product of distributional sections.** For a distributional section `S` of
`V` over `M` and `T` of `W` over `N`, `S ⊠ T` is the distributional section of the external tensor
product bundle `V ⊠ W` over `M × N` given by the product `(S ⊗ 1) (1 ⊗ T)` of the pullbacks of `S`
and `T` along the two projections (`TauCeti.BundleDistribution.bundleTensorProduct_def`). Its
contraction with `π₁^* ε ⊗ π₂^* φ`, for covector fields `ε` of `V` and `φ` of `W`, is
`(π₁^* ⟨S, ε⟩) (π₂^* ⟨T, φ⟩)`
(`TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleTensorProduct`). -/
def bundleTensorProduct :
    BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) :=
  -- The bundle `V ⊠ W` is by definition the tensor product of the pullbacks of `V` and `W` along
  -- the projections, which is the bundle of this product. The ascription elaborates the product on
  -- its own, with the pullback bundles along `π₁` and `π₂`, before it is read as a distributional
  -- section of `V ⊠ W`.
  ((S.bundlePullback (fstWithLp I M J N)
      (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S)).bundleProduct
    (T.bundlePullback (sndWithLp I M J N) (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T))
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T) :
      BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
        fun p ↦ (ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p ⊗[ℝ]
          (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p)

/-- The external tensor product `S ⊠ T` is the product `(S ⊗ 1) (1 ⊗ T)` of the pullbacks of `S`
and `T` along the two projections, a distributional section of the tensor product of the pullbacks
of `V` and `W`, which is by definition `V ⊠ W`. -/
theorem bundleTensorProduct_def :
    S.bundleTensorProduct T =
      ((S.bundlePullback (fstWithLp I M J N)
          (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S)).bundleProduct
        (T.bundlePullback (sndWithLp I M J N)
          (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T))
        (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T) :
          BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
            fun p ↦ (ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p ⊗[ℝ]
              (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p) := by
  rw [bundleTensorProduct]

/-- **The external tensor product contracted with a tensor product of covector fields.** For
smooth covector fields `ε` of `V` and `φ` of `W`, the contraction of `S ⊠ T` with the covector field
`π₁^* ε ⊗ π₂^* φ : v ⊗ w ↦ ε(v) φ(w)` of `V ⊠ W` is the product `(π₁^* ⟨S, ε⟩) (π₂^* ⟨T, φ⟩)` of
the pullbacks of the contractions `⟨S, ε⟩` and `⟨T, φ⟩` along the two projections. -/
-- Not `@[simp]`: simp rewrites the `ContinuousMap.ofClass` coercions inside the covector field on
-- the left-hand side, so the simpNF linter rejects it.
theorem mapCLM_bundleTensorCovector_bundleTensorProduct {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    {φ : ∀ y, W y →L[ℝ] Trivial N ℝ y}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (hφ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (φ y))) :
    mapCLM (contMDiff_bundleTensorCovector (V := ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V)
          (W := ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W)
          (Pullback.contMDiff_dual_comp (fstWithLp I M J N) hε)
          (Pullback.contMDiff_dual_comp (sndWithLp I M J N) hφ)) (S.bundleTensorProduct T) =
      ((mapCLM hε S).pullback (fstWithLp I M J N)
          (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet _)).product
        ((mapCLM hφ T).pullback (sndWithLp I M J N)
          (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet _))
        (noOppositeCovectors_pullback_fstWithLp_sndWithLp _ _) := by
  have h := mapCLM_bundleTensorCovector_bundleProduct
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T)
    (Pullback.contMDiff_dual_comp (fstWithLp I M J N) hε)
    (Pullback.contMDiff_dual_comp (sndWithLp I M J N) hφ)
  -- `S ⊠ T` is by definition the product of the pullbacks, read in `V ⊠ W`; the contraction of
  -- each pullback is the pullback of the contraction.
  refine h.trans ?_
  congr 1
  · exact mapCLM_bundlePullback _ _ hε
  · exact mapCLM_bundlePullback _ _ hφ

/-- **Characterization of the external tensor product.** A distributional section `R` of `V ⊠ W`
is `S ⊠ T` exactly when, for all smooth covector fields `α` and `β` of the pullbacks of `V` and
`W` along the two projections, its contraction with `α ⊗ β` is the product of the contractions
`⟨S ⊗ 1, α⟩` and `⟨1 ⊗ T, β⟩`. -/
theorem eq_bundleTensorProduct_iff
    {R : BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W)} :
    R = S.bundleTensorProduct T ↔
      ∀ (α : ∀ p, (ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p →L[ℝ] Trivial (M × N) ℝ p)
        (β : ∀ p, (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p →L[ℝ] Trivial (M × N) ℝ p)
        (hα : ContMDiff (I.prodWithLp J) ((I.prodWithLp J).prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
          (fun p ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
            (E := fun p ↦ (ContinuousMap.ofClass (fstWithLp I M J N) *ᵖ V) p →L[ℝ]
              Trivial (M × N) ℝ p) p (α p)))
        (hβ : ContMDiff (I.prodWithLp J) ((I.prodWithLp J).prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
          (fun p ↦ TotalSpace.mk' (F' →L[ℝ] ℝ)
            (E := fun p ↦ (ContinuousMap.ofClass (sndWithLp I M J N) *ᵖ W) p →L[ℝ]
              Trivial (M × N) ℝ p) p (β p))),
        mapCLM (contMDiff_bundleTensorCovector hα hβ) R =
          (mapCLM hα (S.bundlePullback (fstWithLp I M J N)
              (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S))).product
            (mapCLM hβ (T.bundlePullback (sndWithLp I M J N)
              (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)))
            ((noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T).mapCLM_mapCLM hα hβ) :=
  -- `S ⊠ T` is by definition the product of the pullbacks, read in `V ⊠ W`.
  eq_bundleProduct_iff _

/-! ### Bilinearity -/

/-- The external tensor product is additive in the first factor. -/
@[simp]
theorem add_bundleTensorProduct (S' : BundleDistribution I M F V) :
    (S + S').bundleTensorProduct T = S.bundleTensorProduct T + S'.bundleTensorProduct T := by
  refine Eq.trans ?_ (bundleProduct_add_left
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T)
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S' T))
  -- `S ⊠ T` is by definition the product of the pullbacks, and pulling back is additive.
  rw [bundleTensorProduct_def]
  congr 1
  exact bundlePullback_add (fstWithLp I M J N)
    (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S)
    (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S')

/-- The external tensor product is additive in the second factor. -/
@[simp]
theorem bundleTensorProduct_add (T' : BundleDistribution J N F' W) :
    S.bundleTensorProduct (T + T') = S.bundleTensorProduct T + S.bundleTensorProduct T' := by
  refine Eq.trans ?_ (bundleProduct_add_right
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T)
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T'))
  -- `S ⊠ T` is by definition the product of the pullbacks, and pulling back is additive.
  rw [bundleTensorProduct_def]
  congr 1
  exact bundlePullback_add (sndWithLp I M J N)
    (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)
    (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T')

/-- The external tensor product is homogeneous in the first factor. -/
@[simp]
theorem smul_bundleTensorProduct (a : ℝ) :
    (a • S).bundleTensorProduct T = a • S.bundleTensorProduct T := by
  refine Eq.trans ?_ (bundleProduct_smul_left
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T) a)
  -- `S ⊠ T` is by definition the product of the pullbacks, and pulling back is homogeneous.
  rw [bundleTensorProduct_def]
  congr 1
  exact bundlePullback_smul (fstWithLp I M J N) a
    (comp_mfderiv_fstWithLp_ne_zero_of_mem_waveFrontSet S)

/-- The external tensor product is homogeneous in the second factor. -/
@[simp]
theorem bundleTensorProduct_smul (a : ℝ) :
    S.bundleTensorProduct (a • T) = a • S.bundleTensorProduct T := by
  refine Eq.trans ?_ (bundleProduct_smul_right
    (noOppositeCovectors_bundlePullback_fstWithLp_sndWithLp S T) a)
  -- `S ⊠ T` is by definition the product of the pullbacks, and pulling back is homogeneous.
  rw [bundleTensorProduct_def]
  congr 1
  exact bundlePullback_smul (sndWithLp I M J N) a
    (comp_mfderiv_sndWithLp_ne_zero_of_mem_waveFrontSet T)

/-- The external tensor product with zero in the first factor vanishes. -/
@[simp]
theorem zero_bundleTensorProduct :
    (0 : BundleDistribution I M F V).bundleTensorProduct T = 0 := by
  rw [← zero_smul ℝ (0 : BundleDistribution I M F V), smul_bundleTensorProduct, zero_smul]

/-- The external tensor product with zero in the second factor vanishes. -/
@[simp]
theorem bundleTensorProduct_zero :
    S.bundleTensorProduct (0 : BundleDistribution J N F' W) = 0 := by
  rw [← zero_smul ℝ (0 : BundleDistribution J N F' W), bundleTensorProduct_smul, zero_smul]

/-! ### The wave front set -/

/-- **The wave front set of an external tensor product** (Hörmander I, Theorem 8.2.9). The wave
front set of `S ⊠ T` lies in the cone `WF(S) ⊠ WF(T)` of the nonzero covectors `ζ` at points
`(x, y)` whose restriction to `T_x M` is `0` or a covector of `WF(S)` at `x`, and whose restriction
to `T_y N` is `0` or a covector of `WF(T)` at `y`. -/
theorem waveFrontSet_bundleTensorProduct_subset :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.bundleTensorProduct T) ⊆
      tensorCone (BundleTest.waveFrontSet I S) (BundleTest.waveFrontSet J T) :=
  (waveFrontSet_bundleProduct_subset_productCone _
    (waveFrontSet_bundlePullback_fstWithLp_subset S)
    (waveFrontSet_bundlePullback_sndWithLp_subset T)).trans
    productCone_tensorCone_empty_right_tensorCone_empty_left_subset

variable {S T} in
/-- **The wave front set of an external tensor product in a fixed cone.** If `WF(S) ⊆ Γ₁` and
`WF(T) ⊆ Γ₂`, then the wave front set of `S ⊠ T` lies in the cone `Γ₁ ⊠ Γ₂`, which does not depend
on `S` and `T`. -/
theorem waveFrontSet_bundleTensorProduct_subset_tensorCone {Γ₁ : Set (CotangentBundle I M)}
    {Γ₂ : Set (CotangentBundle J N)} (hS : BundleTest.waveFrontSet I S ⊆ Γ₁)
    (hT : BundleTest.waveFrontSet J T ⊆ Γ₂) :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.bundleTensorProduct T) ⊆ tensorCone Γ₁ Γ₂ :=
  (waveFrontSet_bundleTensorProduct_subset S T).trans (tensorCone_mono hS hT)

end TauCeti.BundleDistribution
