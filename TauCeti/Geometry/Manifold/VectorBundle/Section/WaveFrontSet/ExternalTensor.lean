/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.TensorProduct
public import TauCeti.Analysis.Normed.Algebra.RealField
public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ExternalTensor
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization

/-!
# The wave front set of an external tensor product of bundle-valued distributions

Let `V → M` and `W → N` be finite-rank smooth real vector bundles over boundaryless Hausdorff
`σ`-compact manifolds modelled on finite-dimensional real inner product spaces `E` and `E'`, and let
`S` and `T` be continuous linear functionals on their bundle tests, for instance distributional
sections, with values in a field `𝕜` between `ℝ` and `ℂ`, so real- or complex-valued ones. Their
external tensor product `S ⊠ T` (`TauCeti.BundleTest.externalTensorProduct`) is a functional on the
bundle tests of `V ⊠ W` over `M × N`. This file proves Hörmander's bound for its wave front set
(Hörmander I, Theorem 8.2.9, for distributions with values in vector bundles):

`WF(S ⊠ T) ⊆ (WF(S) × WF(T)) ∪ ((supp S × {0}) × WF(T)) ∪ (WF(S) × (supp T × {0}))`,

where a covector `ζ` at `(x, y)` is split into its restrictions `ξ` to `T_x M` and `η` to `T_y N`.
The terms with a zero covector in one factor are exact: a covector with `η = 0` lies in
`WF(S ⊠ T)` exactly when `(x, ξ) ∈ WF(S)` and `y ∈ supp T`, and symmetrically.

## The Euclidean product model

Wave front sets read covectors through the inner product of the model space, and the product model
`I.prod J` of `M × N` lives on `E × E'`, which has none. So `M × N` is given the Euclidean product
model `I.prodWithLp J` on `WithLp 2 (E × E')`, with the same charts, over which `V ⊠ W` is again a
smooth vector bundle (`ContMDiffVectorBundle.transContinuousLinearEquiv`). Its bundle tests are
bundle tests for the product model (`TauCeti.BundleTest.ofTransContinuousLinearEquivCLM`), and
`S ⊠ T` read on them is `TauCeti.BundleTest.externalTensorProductWithLp`, whose wave front set is
described here.

## The argument

Charts `c` of `M` and `d` of `N` give the chart `(x, y) ↦ (c x, d y)` of `M × N` with values in
the Euclidean product (`OpenPartialHomeomorph.prodWithLp`), and frames `t` of `V` and `t'` of `W`
give the frame `t ⊠ t'` of `V ⊠ W`. In them, the component of `S ⊠ T` along a pure tensor `v ⊗ w`
of the model fibres is the Euclidean tensor product of the component of `S` along `v` in `c` and
`t` and the component of `T` along `w` in `d` and `t'`
(`TauCeti.BundleTest.chartComponent_externalTensorProductWithLp`): both sides take the value
`S (φ • v) * T (ψ • w)` on a product test function `φ ⊗ ψ`, which determines a distribution on a
product. The components along a basis of pure tensors determine all components, so microlocal
smoothness of `S ⊠ T` is microlocal smoothness of these Euclidean tensor products
(`TauCeti.BundleTest.isMicrolocallySmoothAt_externalTensorProductWithLp_iff`). The Euclidean bound
`Distribution.waveFrontSet_transportCLM_tensorProduct_subset` and its converse for zero covectors
`Distribution.IsMicrolocallySmoothAt.of_transportCLM_tensorProduct_left` then transfer to the
manifold, as for the scalar tensor product
(`TauCeti.BundleTest.waveFrontSet_tensorProductWithLp_subset`).

## Main results

* `TauCeti.BundleTest.externalTensorProductWithLp`: the external tensor product `S ⊠ T`, read with
  the Euclidean product model.
* `TauCeti.BundleTest.chartComponent_externalTensorProductWithLp`: the components of `S ⊠ T` along
  pure tensors in a product chart and frame are the Euclidean tensor products of the components of
  `S` and `T`.
* `TauCeti.BundleTest.waveFrontSet_externalTensorProductWithLp_subset`: the wave front set bound
  for `S ⊠ T`.
* `TauCeti.BundleTest.mem_waveFrontSet_externalTensorProductWithLp_iff_of_comp_inrL2_eq_zero`,
  `TauCeti.BundleTest.mem_waveFrontSet_externalTensorProductWithLp_iff_of_comp_inlL2_eq_zero`: the
  wave front set over covectors vanishing on one factor.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product) and §8.2 (the wave front
  set on a manifold, after Theorem 8.2.4).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 4.6.
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace WithLp InnerProductSpace OpenPartialHomeomorph
open scoped ContDiff Manifold Topology CompactConvergenceCLM RealInnerProductSpace TensorProduct
  Distributions

namespace TauCeti.BundleTest

-- Tensor products of `𝕜`-valued functionals are defined for complete `𝕜`, which is automatic here.
attribute [local instance] NormedField.completeSpace_of_normedSpace_real

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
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
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {c : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N E'}

/-- The external tensor product `S ⊠ T` (`TauCeti.BundleTest.externalTensorProduct`) of functionals
on bundle tests with values in a Banach algebra `A`, read with the Euclidean product model
`I.prodWithLp J`: its composition with the identification of the bundle tests of `V ⊠ W` for the
Euclidean product model with those for the product model `I.prod J`
(`TauCeti.BundleTest.ofTransContinuousLinearEquivCLM`). -/
def externalTensorProductWithLp (S : BundleTest I F V →L_c[ℝ] A)
    (T : BundleTest J F' W →L_c[ℝ] A) :
    BundleTest (I.prodWithLp J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L_c[ℝ] A :=
  (ofTransContinuousLinearEquivCLM
    (prodContinuousLinearEquiv 2 ℝ E E').symm).precompCompactConvergenceCLM A
      (externalTensorProduct S T)

/-- `S ⊠ T`, read with the Euclidean product model, pairs with a test `Φ` as `S ⊠ T` does with `Φ`
read with the product model. -/
@[simp]
theorem externalTensorProductWithLp_apply (S : BundleTest I F V →L_c[ℝ] A)
    (T : BundleTest J F' W →L_c[ℝ] A)
    (Φ : BundleTest (I.prodWithLp J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)) :
    externalTensorProductWithLp S T Φ =
      externalTensorProduct S T
        (ofTransContinuousLinearEquivCLM (prodContinuousLinearEquiv 2 ℝ E E').symm Φ) :=
  (rfl)

/-- **The components of an external tensor product in a product chart.** The component along a
pure tensor `v ⊗ w` of `S ⊠ T`, read with the Euclidean product model, in the product chart
`c.prodWithLp d` and the frame `t ⊠ t'` is the Euclidean tensor product of the component of `S`
along `v` in `c` and `t` and the component of `T` along `w` in `d` and `t'`, moved to the Euclidean
product. -/
theorem chartComponent_externalTensorProductWithLp (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hd : ContMDiffOn J 𝓘(ℝ, E') ∞ d d.source)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t]
    {t' : Trivialization F' (π F' W)} [MemTrivializationAtlas t']
    (hct : c.source ⊆ t.baseSet) (hdt : d.source ⊆ t'.baseSet)
    (hPt : (c.prodWithLp d).source ⊆ (t.externalTensor ℝ t').baseSet)
    (S : BundleTest I F V →L_c[ℝ] 𝕜) (T : BundleTest J F' W →L_c[ℝ] 𝕜) (v : F) (w : F') :
    (t.externalTensor ℝ t').chartComponent (c.prodWithLp d) (contMDiffOn_prodWithLp hc hd) hPt
        (externalTensorProductWithLp S T) (ProjectiveTensor.mk (v ⊗ₜ[ℝ] w)) =
      Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
        (V := ⟨c.target ×ˢ d.target, c.open_target.prod d.open_target⟩)
        (mapsTo_prodWithLp_target c d)
        ((t.chartComponent c hc hct S v).tensorProduct
          (t'.chartComponent d hd hdt T w) subset_rfl) := by
  have h' : MapsTo (prodContinuousLinearEquiv 2 ℝ E E').symm
      ((⟨c.target ×ˢ d.target, c.open_target.prod d.open_target⟩ : Opens (E × E')) : Set (E × E'))
      ((⟨(c.prodWithLp d).target, (c.prodWithLp d).open_target⟩ : Opens (WithLp 2 (E × E'))) :
        Set (WithLp 2 (E × E'))) := fun z hz ↦ by
    simpa [prodWithLp_target] using hz
  -- Move both sides to `E × E'`, where `Distribution.tensorProduct_eq` characterizes `S ⊗ T` by
  -- its values on the product test functions `φ ⊗ ψ`.
  refine (Distribution.transportCLM_transportCLM_symm _ (mapsTo_prodWithLp_target c d) h'
    _).symm.trans ?_
  congr 1
  refine (Distribution.tensorProduct_eq _ _ rfl fun φ ψ ↦ ?_).symm
  simp only [Distribution.transportCLM_apply, Trivialization.chartComponent_apply,
    externalTensorProductWithLp_apply]
  rw [← map_mul, ← externalTensorProduct_externalTensor]
  congr 2
  -- The test of `V ⊠ W` extended from `(φ ⊗ ψ) • (v ⊗ w)` through the product chart and frame is
  -- the external tensor product of the tests extended from `φ • v` and `ψ • w`.
  refine BundleTest.ext fun q ↦ ?_
  rw [ofTransContinuousLinearEquivCLM_apply, externalTensor_apply]
  by_cases hq : q ∈ (c.prodWithLp d).source
  · have hq' : q.1 ∈ c.source ∧ q.2 ∈ d.source := by simpa [prodWithLp_source] using hq
    rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hq,
      Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hq'.1,
      Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hq'.2]
    simp only [prodWithLp_apply, TestFunction.postcompCLM_apply, comp_apply,
      ContinuousLinearEquiv.transportTestFunction_apply, ContinuousLinearEquiv.symm_symm,
      prodContinuousLinearEquiv_apply, TestFunction.prodSMulCLM_apply,
      ContinuousLinearMap.toSpanSingleton_apply, map_smul]
    rw [Trivialization.symmL_apply _ (hPt hq), Trivialization.symmL_apply _ (hct hq'.1),
      Trivialization.symmL_apply _ (hdt hq'.2),
      Trivialization.externalTensor_symm_apply_tmul ⟨hct hq'.1, hdt hq'.2⟩, smul_smul, mul_comm]
    exact (ExternalTensor.smul_tmul_smul _ _ _ _).symm
  · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hq]
    rcases not_and_or.1 (by simpa [prodWithLp_source] using hq :
      ¬(q.1 ∈ c.source ∧ q.2 ∈ d.source)) with hq' | hq'
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hq']
      exact (TensorProduct.zero_tmul _ _).symm
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hq']
      exact (TensorProduct.tmul_zero _ _).symm

/-- **Microlocal smoothness of an external tensor product, read in a product chart.** `S ⊠ T`,
read with the Euclidean product model, is microlocally smooth at a covector `ζ` at `(x, y)` exactly
when, for all `v` and `w`, the Euclidean tensor product of the components of `S` along `v` in `c`
and `t` and of `T` along `w` in `d` and `t'` is microlocally smooth at `(c x, d y)` in the direction
of the pair of the readings of `ζ ∘ ι₁` in `c` and of `ζ ∘ ι₂` in `d`. -/
theorem isMicrolocallySmoothAt_externalTensorProductWithLp_iff
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hd : ContMDiffOn J 𝓘(ℝ, E') ∞ d d.source) (hds : ContMDiffOn 𝓘(ℝ, E') J ∞ d.symm d.target)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t]
    {t' : Trivialization F' (π F' W)} [MemTrivializationAtlas t']
    (hct : c.source ⊆ t.baseSet) (hdt : d.source ⊆ t'.baseSet) {x : M} {y : N}
    (hx : x ∈ c.source) (hy : y ∈ d.source)
    (S : BundleTest I F V →L_c[ℝ] 𝕜) (T : BundleTest J F' W →L_c[ℝ] 𝕜)
    (ζ : TangentSpace (I.prodWithLp J) (x, y) →L[ℝ] ℝ) :
    IsMicrolocallySmoothAt (externalTensorProductWithLp S T) (x, y) ζ ↔
      ∀ v w, (Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
        (Ω' := ⟨(c.prodWithLp d).target, (c.prodWithLp d).open_target⟩)
        (V := ⟨c.target ×ˢ d.target, c.open_target.prod d.open_target⟩)
        (mapsTo_prodWithLp_target c d)
        ((t.chartComponent c hc hct S v).tensorProduct
          (t'.chartComponent d hd hdt T w) subset_rfl)).IsMicrolocallySmoothAt
        (toLp 2 (c x, d y))
        (toLp 2 ((toDual ℝ E).symm ((ζ ∘L inlL2 ℝ E E') ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x)),
          (toDual ℝ E').symm ((ζ ∘L inrL2 ℝ E E') ∘L mfderiv 𝓘(ℝ, E') J d.symm (d y)))) := by
  have hq : (x, y) ∈ (c.prodWithLp d).source := by simp [prodWithLp_source, hx, hy]
  have hPt : (c.prodWithLp d).source ⊆ (t.externalTensor ℝ t').baseSet := by
    rw [prodWithLp_source, Trivialization.baseSet_externalTensor]
    exact prod_mono hct hdt
  rw [isMicrolocallySmoothAt_iff _ (contMDiffOn_prodWithLp hc hd)
    (contMDiffOn_prodWithLp_symm hcs hds) hPt hq,
    toDual_symm_comp_mfderiv_prodWithLp_symm hcs hds hq ζ, prodWithLp_apply]
  refine ⟨fun h v w ↦ ?_, fun h u ↦ ?_⟩
  · rw [← chartComponent_externalTensorProductWithLp hc hd hct hdt hPt]
    exact h _
  · -- The components along a basis of pure tensors determine all components.
    rw [Trivialization.chartComponent_eq_sum _ _ _ _
      (ProjectiveTensor.basis (Module.finBasis ℝ F) (Module.finBasis ℝ F'))]
    refine Distribution.IsMicrolocallySmoothAt.sum _
      (by simpa [prodWithLp_apply] using (c.prodWithLp d).map_source hq) fun k _ ↦ ?_
    rw [ProjectiveTensor.basis_apply, chartComponent_externalTensorProductWithLp hc hd hct hdt hPt]
    exact (h _ _).smul _

/-- **The wave front set of an external tensor product on manifolds** (Hörmander I,
Theorem 8.2.9). Read with the Euclidean product model, a covector `ζ` at `(x, y)` in the wave front
set of `S ⊠ T` has its restriction `ξ = ζ ∘ ι₁` to `T_x M` in `WF(S)`, or `ξ = 0` with
`x ∈ supp S`, and its restriction `η = ζ ∘ ι₂` to `T_y N` in `WF(T)`, or `η = 0` with
`y ∈ supp T`. Since wave front covectors are nonzero, this is the bound
`WF(S ⊠ T) ⊆ (WF(S) × WF(T)) ∪ ((supp S × {0}) × WF(T)) ∪ (WF(S) × (supp T × {0}))`. -/
theorem waveFrontSet_externalTensorProductWithLp_subset
    (S : BundleTest I F V →L_c[ℝ] 𝕜) (T : BundleTest J F' W →L_c[ℝ] 𝕜) :
    waveFrontSet (I.prodWithLp J) (externalTensorProductWithLp S T) ⊆
      {p | (TotalSpace.mk p.proj.1 (p.snd ∘L inlL2 ℝ E E') ∈ waveFrontSet I S ∨
          p.snd ∘L inlL2 ℝ E E' = 0 ∧ p.proj.1 ∈ BundleTest.dsupport S) ∧
        (TotalSpace.mk p.proj.2 (p.snd ∘L inrL2 ℝ E E') ∈ waveFrontSet J T ∨
          p.snd ∘L inrL2 ℝ E E' = 0 ∧ p.proj.2 ∈ BundleTest.dsupport T)} := by
  rintro ⟨⟨x, y⟩, ζ⟩ hp
  obtain ⟨hζ, hns⟩ := mem_waveFrontSet_iff.1 hp
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet F I V (n := ∞) x
  obtain ⟨d, hd, hds, hdt, hyd⟩ := exists_chart_source_subset_baseSet F' J W (n := ∞) y
  have hq : (x, y) ∈ (c.prodWithLp d).source := by simp [prodWithLp_source, hxc, hyd]
  -- Some component of `S ⊠ T` along a pure tensor `v ⊗ w` is not microlocally smooth at `ζ` read
  -- in the product chart.
  obtain ⟨v, hv⟩ := not_forall.1 (mt (isMicrolocallySmoothAt_externalTensorProductWithLp_iff hc
    hcs hd hds hct hdt hxc hyd S T ζ).2 hns)
  obtain ⟨w, hw⟩ := not_forall.1 hv
  have hne := mt ((c.prodWithLp d).toDual_symm_comp_mfderiv_symm_eq_zero_iff
    (contMDiffOn_prodWithLp hc hd) (contMDiffOn_prodWithLp_symm hcs hds) hq).1 hζ
  rw [toDual_symm_comp_mfderiv_prodWithLp_symm hcs hds hq ζ] at hne
  -- Apply the Euclidean bound to the tensor product of the components of `S` and `T`.
  have hmem := Distribution.waveFrontSet_transportCLM_tensorProduct_subset _ _ rfl _
    (Distribution.mem_waveFrontSet_iff.2
      ⟨by simpa using (c.prodWithLp d).map_source hq, hne, hw⟩)
  simp only [mem_ofPred_eq, toLp_fst, toLp_snd] at hmem
  exact ⟨mem_waveFrontSet_or_of_mem_chartComponent hc hcs hct hxc hmem.1,
    mem_waveFrontSet_or_of_mem_chartComponent hd hds hdt hyd hmem.2⟩

/-- A covector at `(x, y)` vanishing on `T_y N` whose restriction to `T_x M` lies in `WF(S)`, over
a point `y ∈ supp T`, lies in `WF(S ⊠ T)`. -/
private theorem mem_waveFrontSet_externalTensorProductWithLp_of_comp_inrL2_eq_zero
    {S : BundleTest I F V →L_c[ℝ] 𝕜} {T : BundleTest J F' W →L_c[ℝ] 𝕜}
    {p : CotangentBundle (I.prodWithLp J) (M × N)} (hη : p.snd ∘L inrL2 ℝ E E' = 0)
    (hS : TotalSpace.mk p.proj.1 (p.snd ∘L inlL2 ℝ E E') ∈ waveFrontSet I S)
    (hT : p.proj.2 ∈ BundleTest.dsupport T) :
    p ∈ waveFrontSet (I.prodWithLp J) (externalTensorProductWithLp S T) := by
  obtain ⟨⟨x, y⟩, ζ⟩ := p
  obtain ⟨hξ, hSns⟩ := mem_waveFrontSet_iff.1 hS
  dsimp only at hη hξ hT
  refine mem_waveFrontSet_iff.2 ⟨fun hζ ↦ hξ ?_, fun hU ↦ hSns ?_⟩
  · dsimp only at hζ
    rw [hζ]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet F I V (n := ∞) x
  obtain ⟨d, hd, hds, hdt, hyd⟩ := exists_chart_source_subset_baseSet F' J W (n := ∞) y
  -- Some component of `T` along a basis vector `b j` is supported at `d y`.
  obtain ⟨j, hy⟩ := Trivialization.exists_mem_dsupport_chartComponent _ hd hdt
    (Module.finBasis ℝ F') hds hyd hT
  -- By the Euclidean converse, every component of `S` is microlocally smooth at `ζ ∘ ι₁`.
  refine (isMicrolocallySmoothAt_iff S hc hcs hct hxc _).2 fun v ↦ ?_
  exact ((isMicrolocallySmoothAt_externalTensorProductWithLp_iff hc hcs hd hds hct hdt hxc hyd S T
    ζ).1 hU v (Module.finBasis ℝ F' j)).of_transportCLM_tensorProduct_left rfl
    (mapsTo_prodWithLp_target c d)
    (by
      rw [toLp_snd, hη]
      exact (congrArg (toDual ℝ E').symm (ContinuousLinearMap.zero_comp _)).trans (map_zero _))
    (by simpa using hy)

/-- A covector at `(x, y)` vanishing on `T_x M` whose restriction to `T_y N` lies in `WF(T)`, over
a point `x ∈ supp S`, lies in `WF(S ⊠ T)`. -/
private theorem mem_waveFrontSet_externalTensorProductWithLp_of_comp_inlL2_eq_zero
    {S : BundleTest I F V →L_c[ℝ] 𝕜} {T : BundleTest J F' W →L_c[ℝ] 𝕜}
    {p : CotangentBundle (I.prodWithLp J) (M × N)} (hξ : p.snd ∘L inlL2 ℝ E E' = 0)
    (hS : p.proj.1 ∈ BundleTest.dsupport S)
    (hT : TotalSpace.mk p.proj.2 (p.snd ∘L inrL2 ℝ E E') ∈ waveFrontSet J T) :
    p ∈ waveFrontSet (I.prodWithLp J) (externalTensorProductWithLp S T) := by
  obtain ⟨⟨x, y⟩, ζ⟩ := p
  obtain ⟨hη, hTns⟩ := mem_waveFrontSet_iff.1 hT
  dsimp only at hξ hη hS
  refine mem_waveFrontSet_iff.2 ⟨fun hζ ↦ hη ?_, fun hU ↦ hTns ?_⟩
  · dsimp only at hζ
    rw [hζ]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet F I V (n := ∞) x
  obtain ⟨d, hd, hds, hdt, hyd⟩ := exists_chart_source_subset_baseSet F' J W (n := ∞) y
  -- Some component of `S` along a basis vector `b i` is supported at `c x`.
  obtain ⟨i, hx⟩ := Trivialization.exists_mem_dsupport_chartComponent _ hc hct
    (Module.finBasis ℝ F) hcs hxc hS
  -- By the Euclidean converse, every component of `T` is microlocally smooth at `ζ ∘ ι₂`.
  refine (isMicrolocallySmoothAt_iff T hd hds hdt hyd _).2 fun w ↦ ?_
  exact ((isMicrolocallySmoothAt_externalTensorProductWithLp_iff hc hcs hd hds hct hdt hxc hyd S T
    ζ).1 hU (Module.finBasis ℝ F i) w).of_transportCLM_tensorProduct_right rfl
    (mapsTo_prodWithLp_target c d)
    (by
      rw [toLp_fst, hξ]
      exact (congrArg (toDual ℝ E).symm (ContinuousLinearMap.zero_comp _)).trans (map_zero _))
    (by simpa using hx)

/-- **The wave front set of an external tensor product over covectors vanishing on the second
factor.** A covector `ζ` at `(x, y)` with `ζ ∘ ι₂ = 0` lies in `WF(S ⊠ T)` exactly when
`(x, ζ ∘ ι₁)` lies in `WF(S)` and `y ∈ supp T`. -/
theorem mem_waveFrontSet_externalTensorProductWithLp_iff_of_comp_inrL2_eq_zero
    (S : BundleTest I F V →L_c[ℝ] 𝕜) (T : BundleTest J F' W →L_c[ℝ] 𝕜)
    {p : CotangentBundle (I.prodWithLp J) (M × N)} (hη : p.snd ∘L inrL2 ℝ E E' = 0) :
    p ∈ waveFrontSet (I.prodWithLp J) (externalTensorProductWithLp S T) ↔
      TotalSpace.mk p.proj.1 (p.snd ∘L inlL2 ℝ E E') ∈ waveFrontSet I S ∧
        p.proj.2 ∈ BundleTest.dsupport T := by
  refine ⟨fun hp ↦ ?_, fun h ↦
    mem_waveFrontSet_externalTensorProductWithLp_of_comp_inrL2_eq_zero hη h.1 h.2⟩
  obtain ⟨hS, hT⟩ := waveFrontSet_externalTensorProductWithLp_subset S T hp
  refine ⟨hS.resolve_right fun h ↦ (mem_waveFrontSet_iff.1 hp).1
    (ContinuousLinearMap.ext_inlL2_inrL2 (h.1.trans (ContinuousLinearMap.zero_comp _).symm)
      (hη.trans (ContinuousLinearMap.zero_comp _).symm)), hT.elim (fun h ↦ ?_) (·.2)⟩
  exact absurd hη (mem_waveFrontSet_iff.1 h).1

/-- **The wave front set of an external tensor product over covectors vanishing on the first
factor.** A covector `ζ` at `(x, y)` with `ζ ∘ ι₁ = 0` lies in `WF(S ⊠ T)` exactly when
`x ∈ supp S` and `(y, ζ ∘ ι₂)` lies in `WF(T)`. -/
theorem mem_waveFrontSet_externalTensorProductWithLp_iff_of_comp_inlL2_eq_zero
    (S : BundleTest I F V →L_c[ℝ] 𝕜) (T : BundleTest J F' W →L_c[ℝ] 𝕜)
    {p : CotangentBundle (I.prodWithLp J) (M × N)} (hξ : p.snd ∘L inlL2 ℝ E E' = 0) :
    p ∈ waveFrontSet (I.prodWithLp J) (externalTensorProductWithLp S T) ↔
      p.proj.1 ∈ BundleTest.dsupport S ∧
        TotalSpace.mk p.proj.2 (p.snd ∘L inrL2 ℝ E E') ∈ waveFrontSet J T := by
  refine ⟨fun hp ↦ ?_, fun h ↦
    mem_waveFrontSet_externalTensorProductWithLp_of_comp_inlL2_eq_zero hξ h.1 h.2⟩
  obtain ⟨hS, hT⟩ := waveFrontSet_externalTensorProductWithLp_subset S T hp
  refine ⟨hS.elim (fun h ↦ ?_) (·.2), hT.resolve_right fun h ↦ (mem_waveFrontSet_iff.1 hp).1
    (ContinuousLinearMap.ext_inlL2_inrL2 (hξ.trans (ContinuousLinearMap.zero_comp _).symm)
      (h.1.trans (ContinuousLinearMap.zero_comp _).symm))⟩
  exact absurd hξ (mem_waveFrontSet_iff.1 h).1

end TauCeti.BundleTest
