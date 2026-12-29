/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.TensorProduct
public import TauCeti.Analysis.Normed.Algebra.RealField
public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Topology.FiberBundle.Trivial

/-!
# The wave front set of an external tensor product on manifolds

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds modelled on
finite-dimensional real inner product spaces `E` and `E'`, and let `S` and `T` be distribution
densities on `M` and `N`: continuous linear functionals on their scalar tests, with values in a
field `𝕜` between `ℝ` and `ℂ`, so real- or complex-valued ones. Their external tensor product
`S ⊠ T` (`TauCeti.BundleTest.tensorProduct`) is a distribution density on `M × N`. This file proves
Hörmander's bound for its wave front set (Hörmander I, Theorem 8.2.9, on manifolds):

`WF(S ⊠ T) ⊆ (WF(S) × WF(T)) ∪ ((supp S × {0}) × WF(T)) ∪ (WF(S) × (supp T × {0}))`,

where a covector `ζ` at `(x, y)` is split into its restrictions `ξ` to `T_x M` and `η` to
`T_y N`. The terms with a zero covector in one factor cannot be omitted, and they are exact: a
covector with `η = 0` lies in `WF(S ⊠ T)` exactly when `(x, ξ) ∈ WF(S)` and `y ∈ supp T`, and
symmetrically. So if `T` has no wave front set, for instance if it is a smooth density, then
`WF(S ⊠ T)` consists of the covectors `(ξ, 0)` at `(x, y)` with `(x, ξ) ∈ WF(S)` and
`y ∈ supp T`. The product of two distributions on a manifold is the pullback of their tensor product
along the diagonal, and this bound is what decides when that pullback exists.

## The Euclidean product model

The wave front set of a functional on the tests of a manifold (`TauCeti.BundleTest.waveFrontSet`)
reads covectors through the inner product of the model space. The product model `I.prod J` of
`M × N` lives on `E × E'`, which carries the sup norm and no inner product. So `M × N` is also given
the Euclidean product model `I.prodWithLp J` (`ModelWithCorners.prodWithLp`) on
`WithLp 2 (E × E')`, with the same charts followed by the identification
`E × E' ≃ WithLp 2 (E × E')`. The identity of `M × N` is a diffeomorphism from the first model to
the second (`ContinuousLinearEquiv.toTransContinuousLinearEquiv`), and pushing `S ⊠ T` forward
along it gives a functional on the tests of the second model
(`TauCeti.BundleTest.tensorProductWithLp`), whose wave front set is described here. A covector `ζ`
at `(x, y)` is then a linear form on `WithLp 2 (E × E')`, and its restrictions to the two factors
are `ζ ∘ ι₁` and `ζ ∘ ι₂`, for the inclusions `ι₁ = WithLp.inlL2 ℝ E E'` and
`ι₂ = WithLp.inrL2 ℝ E E'`.

## The argument

Charts `c` of `M` and `d` of `N` give the chart `(x, y) ↦ (c x, d y)` of `M × N` with values in
the Euclidean product (`OpenPartialHomeomorph.prodWithLp`). In it, the components of `S ⊠ T` are
the Euclidean tensor products of the components of `S` in `c` and of `T` in `d`
(`TauCeti.BundleTest.chartComponent_tensorProductWithLp`), since both sides take the value
`S φ * T ψ` on the product test functions `φ ⊗ ψ`, which determine a distribution on a product
(`Distribution.tensorProduct_eq`). A covector `ζ` at `(x, y)` is read in this chart as the pair of
the readings of `ζ ∘ ι₁` in `c` and of `ζ ∘ ι₂` in `d`
(`OpenPartialHomeomorph.toDual_symm_comp_mfderiv_prodWithLp_symm`), so microlocal smoothness of
`S ⊠ T` is microlocal smoothness of these Euclidean tensor products
(`TauCeti.BundleTest.isMicrolocallySmoothAt_tensorProductWithLp_iff`). Thus the Euclidean bound
`Distribution.waveFrontSet_transportCLM_tensorProduct_subset` and its converse for zero covectors
`Distribution.IsMicrolocallySmoothAt.of_transportCLM_tensorProduct_left` transfer to the manifold.

## Main results

* `TauCeti.BundleTest.tensorProductWithLp`: the tensor product `S ⊠ T`, read with the Euclidean
  product model.
* `TauCeti.BundleTest.chartComponent_tensorProductWithLp`: the components of `S ⊠ T` in a product
  chart are the Euclidean tensor products of the components of `S` and `T`.
* `TauCeti.BundleTest.isMicrolocallySmoothAt_tensorProductWithLp_iff`: microlocal smoothness of
  `S ⊠ T`, read in a product chart.
* `TauCeti.BundleTest.waveFrontSet_tensorProductWithLp_subset`: the wave front set bound for
  `S ⊠ T`.
* `TauCeti.BundleTest.mem_waveFrontSet_tensorProductWithLp_iff_of_comp_inrL2_eq_zero`,
  `TauCeti.BundleTest.mem_waveFrontSet_tensorProductWithLp_iff_of_comp_inlL2_eq_zero`: the exact
  description of the covectors of `WF(S ⊠ T)` vanishing on one factor.
* `TauCeti.BundleTest.waveFrontSet_tensorProductWithLp_of_waveFrontSet_right_eq_empty`,
  `TauCeti.BundleTest.waveFrontSet_tensorProductWithLp_of_waveFrontSet_left_eq_empty`: the wave
  front set of a tensor product with a factor that has none.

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
open scoped ContDiff Manifold Topology CompactConvergenceCLM RealInnerProductSpace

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
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {c : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N E'}

/-- The external tensor product `S ⊠ T` (`TauCeti.BundleTest.tensorProduct`) of distribution
densities with values in a Banach algebra `A`, read with the Euclidean product model
`I.prodWithLp J`: its pushforward along the identity of `M × N`, a diffeomorphism from the model
`I.prod J` to `I.prodWithLp J`
(`ContinuousLinearEquiv.toTransContinuousLinearEquiv`). -/
def tensorProductWithLp (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] A)
    (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] A) :
    BundleTest (I.prodWithLp J) ℝ (Trivial (M × N) ℝ) →L_c[ℝ] A :=
  pushforwardCLM ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
    (I.prod J) (M × N)).toContMDiffMap isProperMap_id (tensorProduct S T)

/-- `S ⊠ T`, read with the Euclidean product model, pairs with a test `φ` as `S ⊠ T` does with `φ`
read with the product model. -/
@[simp]
theorem tensorProductWithLp_apply (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] A)
    (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] A)
    (φ : BundleTest (I.prodWithLp J) ℝ (Trivial (M × N) ℝ)) :
    tensorProductWithLp S T φ =
      tensorProduct S T (compCLM
        ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
          (I.prod J) (M × N)).toContMDiffMap isProperMap_id φ) :=
  pushforwardCLM_apply _ _ _ _

/-- **The components of a tensor product in a product chart.** The component along `v` of
`S ⊠ T`, read with the Euclidean product model, in the product chart `c.prodWithLp d` is the
Euclidean tensor product of the component of `S` along `v` in `c` and the component of `T` along
`1` in `d`, moved to the Euclidean product. -/
theorem chartComponent_tensorProductWithLp (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hd : ContMDiffOn J 𝓘(ℝ, E') ∞ d d.source)
    {t : Trivialization ℝ (π ℝ (Trivial (M × N) ℝ))} [MemTrivializationAtlas t]
    {t₁ : Trivialization ℝ (π ℝ (Trivial M ℝ))} [MemTrivializationAtlas t₁]
    {t₂ : Trivialization ℝ (π ℝ (Trivial N ℝ))} [MemTrivializationAtlas t₂]
    (hct : (c.prodWithLp d).source ⊆ t.baseSet) (hct₁ : c.source ⊆ t₁.baseSet)
    (hct₂ : d.source ⊆ t₂.baseSet)
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] 𝕜)
    (v : ℝ) :
    t.chartComponent (c.prodWithLp d) (contMDiffOn_prodWithLp hc hd) hct
        (tensorProductWithLp S T) v =
      Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
        (V := ⟨c.target ×ˢ d.target, c.open_target.prod d.open_target⟩)
        (mapsTo_prodWithLp_target c d)
        ((t₁.chartComponent c hc hct₁ S v).tensorProduct
          (t₂.chartComponent d hd hct₂ T 1) subset_rfl) := by
  obtain rfl := Trivial.eq_trivialization (M × N) ℝ t
  obtain rfl := Trivial.eq_trivialization M ℝ t₁
  obtain rfl := Trivial.eq_trivialization N ℝ t₂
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
    tensorProductWithLp_apply]
  rw [← map_mul, ← tensorProduct_tensor]
  congr 2
  -- The test of `M × N` extended from `φ ⊗ ψ` through the product chart is the tensor product of
  -- the tests extended from `φ` and `ψ`.
  refine BundleTest.ext fun q ↦ (compCLM_apply _ _ _ q).trans ?_
  rw [tensor_apply, Diffeomorph.coe_coe, ContinuousLinearEquiv.coe_toTransContinuousLinearEquiv, id]
  by_cases hq : q ∈ (c.prodWithLp d).source
  · have hq' : q.1 ∈ c.source ∧ q.2 ∈ d.source := by simpa using hq
    rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hq,
      Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hq'.1,
      Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hq'.2]
    simp only [Trivial.symmL_trivialization, prodWithLp_apply, TestFunction.postcompCLM_apply,
      comp_apply, ContinuousLinearEquiv.transportTestFunction_apply,
      ContinuousLinearEquiv.symm_symm, prodContinuousLinearEquiv_apply,
      TestFunction.prodSMulCLM_apply, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.id_apply, mul_one]
    ring
  · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hq]
    rcases not_and_or.1 (by simpa using hq : ¬(q.1 ∈ c.source ∧ q.2 ∈ d.source)) with hq' | hq'
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hq', zero_mul]
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hq', mul_zero]

/-- **Microlocal smoothness of a tensor product, read in a product chart.** `S ⊠ T`, read with the
Euclidean product model, is microlocally smooth at a covector `ζ` at `(x, y)` exactly when, for
every `v`, the Euclidean tensor product of the components of `S` along `v` in `c` and of `T` along
`1` in `d` is microlocally smooth at `(c x, d y)` in the direction of the pair of the readings of
`ζ ∘ ι₁` in `c` and of `ζ ∘ ι₂` in `d`. -/
theorem isMicrolocallySmoothAt_tensorProductWithLp_iff (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hd : ContMDiffOn J 𝓘(ℝ, E') ∞ d d.source)
    (hds : ContMDiffOn 𝓘(ℝ, E') J ∞ d.symm d.target)
    {t₁ : Trivialization ℝ (π ℝ (Trivial M ℝ))} [MemTrivializationAtlas t₁]
    {t₂ : Trivialization ℝ (π ℝ (Trivial N ℝ))} [MemTrivializationAtlas t₂]
    (hct₁ : c.source ⊆ t₁.baseSet) (hct₂ : d.source ⊆ t₂.baseSet) {x : M} {y : N}
    (hx : x ∈ c.source) (hy : y ∈ d.source)
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] 𝕜)
    (ζ : TangentSpace (I.prodWithLp J) (x, y) →L[ℝ] ℝ) :
    IsMicrolocallySmoothAt (tensorProductWithLp S T) (x, y) ζ ↔
      ∀ v, (Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
        (Ω' := ⟨(c.prodWithLp d).target, (c.prodWithLp d).open_target⟩)
        (V := ⟨c.target ×ˢ d.target, c.open_target.prod d.open_target⟩)
        (mapsTo_prodWithLp_target c d)
        ((t₁.chartComponent c hc hct₁ S v).tensorProduct
          (t₂.chartComponent d hd hct₂ T 1) subset_rfl)).IsMicrolocallySmoothAt
        (toLp 2 (c x, d y))
        (toLp 2 ((toDual ℝ E).symm ((ζ ∘L inlL2 ℝ E E') ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x)),
          (toDual ℝ E').symm ((ζ ∘L inrL2 ℝ E E') ∘L mfderiv 𝓘(ℝ, E') J d.symm (d y)))) := by
  have hq : (x, y) ∈ (c.prodWithLp d).source := by simp [hx, hy]
  have hPt : (c.prodWithLp d).source ⊆ (Trivial.trivialization (M × N) ℝ).baseSet := by simp
  rw [isMicrolocallySmoothAt_iff _ (contMDiffOn_prodWithLp hc hd)
    (contMDiffOn_prodWithLp_symm hcs hds) hPt hq]
  refine forall_congr' fun v ↦ ?_
  rw [chartComponent_tensorProductWithLp hc hd hPt hct₁ hct₂ S T v,
    toDual_symm_comp_mfderiv_prodWithLp_symm hcs hds hq ζ, prodWithLp_apply]

/-- **The wave front set of a tensor product on manifolds** (Hörmander I, Theorem 8.2.9). Read with
the Euclidean product model, a covector `ζ` at `(x, y)` in the wave front set of `S ⊠ T` has its
restriction `ξ = ζ ∘ ι₁` to `T_x M` in `WF(S)`, or `ξ = 0` with `x ∈ supp S`, and its restriction
`η = ζ ∘ ι₂` to `T_y N` in `WF(T)`, or `η = 0` with `y ∈ supp T`. Since wave front covectors are
nonzero, this is the bound
`WF(S ⊠ T) ⊆ (WF(S) × WF(T)) ∪ ((supp S × {0}) × WF(T)) ∪ (WF(S) × (supp T × {0}))`. -/
theorem waveFrontSet_tensorProductWithLp_subset
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] 𝕜) :
    waveFrontSet (I.prodWithLp J) (tensorProductWithLp S T) ⊆
      {p | (TotalSpace.mk p.proj.1 (p.snd ∘L inlL2 ℝ E E') ∈ waveFrontSet I S ∨
          p.snd ∘L inlL2 ℝ E E' = 0 ∧ p.proj.1 ∈ BundleTest.dsupport S) ∧
        (TotalSpace.mk p.proj.2 (p.snd ∘L inrL2 ℝ E E') ∈ waveFrontSet J T ∨
          p.snd ∘L inrL2 ℝ E E' = 0 ∧ p.proj.2 ∈ BundleTest.dsupport T)} := by
  rintro ⟨⟨x, y⟩, ζ⟩ hp
  obtain ⟨hζ, hns⟩ := mem_waveFrontSet_iff.1 hp
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet ℝ I (Trivial M ℝ) (n := ∞) x
  obtain ⟨d, hd, hds, hdt, hyd⟩ := exists_chart_source_subset_baseSet ℝ J (Trivial N ℝ) (n := ∞) y
  have hq : (x, y) ∈ (c.prodWithLp d).source := by simp [hxc, hyd]
  -- Some component of `S ⊠ T` in the product chart is not microlocally smooth at `ζ` read there.
  obtain ⟨v, hv⟩ := not_forall.1 (mt (isMicrolocallySmoothAt_tensorProductWithLp_iff hc hcs hd hds
    hct hdt hxc hyd S T ζ).2 hns)
  have hne := mt ((c.prodWithLp d).toDual_symm_comp_mfderiv_symm_eq_zero_iff
    (contMDiffOn_prodWithLp hc hd) (contMDiffOn_prodWithLp_symm hcs hds) hq).1 hζ
  rw [toDual_symm_comp_mfderiv_prodWithLp_symm hcs hds hq ζ] at hne
  -- Apply the Euclidean bound to the tensor product of the components of `S` and `T`.
  have hmem := Distribution.waveFrontSet_transportCLM_tensorProduct_subset _ _ rfl _
    (Distribution.mem_waveFrontSet_iff.2
      ⟨by simpa using (c.prodWithLp d).map_source hq, hne, hv⟩)
  simp only [mem_ofPred_eq, toLp_fst, toLp_snd] at hmem
  exact ⟨mem_waveFrontSet_or_of_mem_chartComponent hc hcs hct hxc hmem.1,
    mem_waveFrontSet_or_of_mem_chartComponent hd hds hdt hyd hmem.2⟩

/-- A covector at `(x, y)` vanishing on `T_y N` whose restriction to `T_x M` lies in `WF(S)`, over
a point `y ∈ supp T`, lies in `WF(S ⊠ T)`. -/
private theorem mem_waveFrontSet_tensorProductWithLp_of_comp_inrL2_eq_zero
    {S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜} {T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] 𝕜}
    {p : CotangentBundle (I.prodWithLp J) (M × N)} (hη : p.snd ∘L inrL2 ℝ E E' = 0)
    (hS : TotalSpace.mk p.proj.1 (p.snd ∘L inlL2 ℝ E E') ∈ waveFrontSet I S)
    (hT : p.proj.2 ∈ BundleTest.dsupport T) :
    p ∈ waveFrontSet (I.prodWithLp J) (tensorProductWithLp S T) := by
  obtain ⟨⟨x, y⟩, ζ⟩ := p
  obtain ⟨hξ, hSns⟩ := mem_waveFrontSet_iff.1 hS
  dsimp only at hη hξ hT
  refine mem_waveFrontSet_iff.2 ⟨fun hζ ↦ hξ ?_, fun hU ↦ hSns ?_⟩
  · dsimp only at hζ
    rw [hζ]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet ℝ I (Trivial M ℝ) (n := ∞) x
  obtain ⟨d, hd, hds, hdt, hyd⟩ := exists_chart_source_subset_baseSet ℝ J (Trivial N ℝ) (n := ∞) y
  have hy := Trivialization.exists_mem_dsupport_chartComponent _ hd hdt
    (Module.Basis.singleton (Fin 1) ℝ) hds hyd hT
  -- By the Euclidean converse, the component of `S` along `1` is microlocally smooth at `ζ ∘ ι₁`.
  have h := ((isMicrolocallySmoothAt_tensorProductWithLp_iff hc hcs hd hds hct hdt hxc hyd S T
    ζ).1 hU 1).of_transportCLM_tensorProduct_left rfl (mapsTo_prodWithLp_target c d)
    (by
      rw [toLp_snd, hη]
      exact (congrArg (toDual ℝ E').symm (ContinuousLinearMap.zero_comp _)).trans (map_zero _))
    (by simpa using hy)
  refine (isMicrolocallySmoothAt_iff S hc hcs hct hxc _).2 fun v ↦ ?_
  rw [Trivialization.chartComponent_eq_smul_chartComponent_one]
  exact h.smul _

/-- A covector at `(x, y)` vanishing on `T_x M` whose restriction to `T_y N` lies in `WF(T)`, over
a point `x ∈ supp S`, lies in `WF(S ⊠ T)`. -/
private theorem mem_waveFrontSet_tensorProductWithLp_of_comp_inlL2_eq_zero
    {S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜} {T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] 𝕜}
    {p : CotangentBundle (I.prodWithLp J) (M × N)} (hξ : p.snd ∘L inlL2 ℝ E E' = 0)
    (hS : p.proj.1 ∈ BundleTest.dsupport S)
    (hT : TotalSpace.mk p.proj.2 (p.snd ∘L inrL2 ℝ E E') ∈ waveFrontSet J T) :
    p ∈ waveFrontSet (I.prodWithLp J) (tensorProductWithLp S T) := by
  obtain ⟨⟨x, y⟩, ζ⟩ := p
  obtain ⟨hη, hTns⟩ := mem_waveFrontSet_iff.1 hT
  dsimp only at hξ hη hS
  refine mem_waveFrontSet_iff.2 ⟨fun hζ ↦ hη ?_, fun hU ↦ hTns ?_⟩
  · dsimp only at hζ
    rw [hζ]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet ℝ I (Trivial M ℝ) (n := ∞) x
  obtain ⟨d, hd, hds, hdt, hyd⟩ := exists_chart_source_subset_baseSet ℝ J (Trivial N ℝ) (n := ∞) y
  have hx := Trivialization.exists_mem_dsupport_chartComponent _ hc hct
    (Module.Basis.singleton (Fin 1) ℝ) hcs hxc hS
  -- By the Euclidean converse, the component of `T` along `1` is microlocally smooth at `ζ ∘ ι₂`.
  have h := ((isMicrolocallySmoothAt_tensorProductWithLp_iff hc hcs hd hds hct hdt hxc hyd S T
    ζ).1 hU 1).of_transportCLM_tensorProduct_right rfl (mapsTo_prodWithLp_target c d)
    (by
      rw [toLp_fst, hξ]
      exact (congrArg (toDual ℝ E).symm (ContinuousLinearMap.zero_comp _)).trans (map_zero _))
    (by simpa using hx)
  refine (isMicrolocallySmoothAt_iff T hd hds hdt hyd _).2 fun v ↦ ?_
  rw [Trivialization.chartComponent_eq_smul_chartComponent_one]
  exact h.smul _

/-- **The wave front set of a tensor product over covectors vanishing on the second factor.** A
covector `ζ` at `(x, y)` with `ζ ∘ ι₂ = 0` lies in `WF(S ⊠ T)` exactly when `(x, ζ ∘ ι₁)` lies in
`WF(S)` and `y ∈ supp T`. -/
theorem mem_waveFrontSet_tensorProductWithLp_iff_of_comp_inrL2_eq_zero
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] 𝕜)
    {p : CotangentBundle (I.prodWithLp J) (M × N)} (hη : p.snd ∘L inrL2 ℝ E E' = 0) :
    p ∈ waveFrontSet (I.prodWithLp J) (tensorProductWithLp S T) ↔
      TotalSpace.mk p.proj.1 (p.snd ∘L inlL2 ℝ E E') ∈ waveFrontSet I S ∧
        p.proj.2 ∈ BundleTest.dsupport T := by
  refine ⟨fun hp ↦ ?_, fun h ↦
    mem_waveFrontSet_tensorProductWithLp_of_comp_inrL2_eq_zero hη h.1 h.2⟩
  obtain ⟨hS, hT⟩ := waveFrontSet_tensorProductWithLp_subset S T hp
  refine ⟨hS.resolve_right fun h ↦ (mem_waveFrontSet_iff.1 hp).1
    (ContinuousLinearMap.ext_inlL2_inrL2 (h.1.trans (ContinuousLinearMap.zero_comp _).symm)
      (hη.trans (ContinuousLinearMap.zero_comp _).symm)), hT.elim (fun h ↦ ?_) (·.2)⟩
  exact absurd hη (mem_waveFrontSet_iff.1 h).1

/-- **The wave front set of a tensor product over covectors vanishing on the first factor.** A
covector `ζ` at `(x, y)` with `ζ ∘ ι₁ = 0` lies in `WF(S ⊠ T)` exactly when `x ∈ supp S` and
`(y, ζ ∘ ι₂)` lies in `WF(T)`. -/
theorem mem_waveFrontSet_tensorProductWithLp_iff_of_comp_inlL2_eq_zero
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] 𝕜)
    {p : CotangentBundle (I.prodWithLp J) (M × N)} (hξ : p.snd ∘L inlL2 ℝ E E' = 0) :
    p ∈ waveFrontSet (I.prodWithLp J) (tensorProductWithLp S T) ↔
      p.proj.1 ∈ BundleTest.dsupport S ∧
        TotalSpace.mk p.proj.2 (p.snd ∘L inrL2 ℝ E E') ∈ waveFrontSet J T := by
  refine ⟨fun hp ↦ ?_, fun h ↦
    mem_waveFrontSet_tensorProductWithLp_of_comp_inlL2_eq_zero hξ h.1 h.2⟩
  obtain ⟨hS, hT⟩ := waveFrontSet_tensorProductWithLp_subset S T hp
  refine ⟨hS.elim (fun h ↦ ?_) (·.2), hT.resolve_right fun h ↦ (mem_waveFrontSet_iff.1 hp).1
    (ContinuousLinearMap.ext_inlL2_inrL2 (hξ.trans (ContinuousLinearMap.zero_comp _).symm)
      (h.1.trans (ContinuousLinearMap.zero_comp _).symm))⟩
  exact absurd hξ (mem_waveFrontSet_iff.1 h).1

/-- **Tensoring with a distribution density without wave front set.** If `WF(T) = ∅`, for instance
if `T` is a smooth density, then `WF(S ⊠ T)` consists of the covectors `ζ` at `(x, y)` vanishing on
`T_y N` with `(x, ζ ∘ ι₁) ∈ WF(S)` and `y ∈ supp T`. -/
theorem waveFrontSet_tensorProductWithLp_of_waveFrontSet_right_eq_empty
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜) {T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] 𝕜}
    (hT : waveFrontSet J T = ∅) :
    waveFrontSet (I.prodWithLp J) (tensorProductWithLp S T) =
      {p : CotangentBundle (I.prodWithLp J) (M × N) | p.snd ∘L inrL2 ℝ E E' = 0 ∧
        TotalSpace.mk p.proj.1 (p.snd ∘L inlL2 ℝ E E') ∈ waveFrontSet I S ∧
          p.proj.2 ∈ BundleTest.dsupport T} := by
  ext p
  refine ⟨fun hp ↦ ?_, fun h ↦
    (mem_waveFrontSet_tensorProductWithLp_iff_of_comp_inrL2_eq_zero S T h.1).2 h.2⟩
  have hη := ((waveFrontSet_tensorProductWithLp_subset S T hp).2.resolve_left (by simp [hT])).1
  exact ⟨hη, (mem_waveFrontSet_tensorProductWithLp_iff_of_comp_inrL2_eq_zero S T hη).1 hp⟩

/-- **Tensoring with a distribution density without wave front set, on the left.** If
`WF(S) = ∅`, then `WF(S ⊠ T)` consists of the covectors `ζ` at `(x, y)` vanishing on `T_x M` with
`x ∈ supp S` and `(y, ζ ∘ ι₂) ∈ WF(T)`. -/
theorem waveFrontSet_tensorProductWithLp_of_waveFrontSet_left_eq_empty
    {S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] 𝕜} (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] 𝕜)
    (hS : waveFrontSet I S = ∅) :
    waveFrontSet (I.prodWithLp J) (tensorProductWithLp S T) =
      {p : CotangentBundle (I.prodWithLp J) (M × N) | p.snd ∘L inlL2 ℝ E E' = 0 ∧
        p.proj.1 ∈ BundleTest.dsupport S ∧
          TotalSpace.mk p.proj.2 (p.snd ∘L inrL2 ℝ E E') ∈ waveFrontSet J T} := by
  ext p
  refine ⟨fun hp ↦ ?_, fun h ↦
    (mem_waveFrontSet_tensorProductWithLp_iff_of_comp_inlL2_eq_zero S T h.1).2 h.2⟩
  have hξ := ((waveFrontSet_tensorProductWithLp_subset S T hp).1.resolve_left (by simp [hS])).1
  exact ⟨hξ, (mem_waveFrontSet_tensorProductWithLp_iff_of_comp_inlL2_eq_zero S T hξ).1 hp⟩

end TauCeti.BundleTest
