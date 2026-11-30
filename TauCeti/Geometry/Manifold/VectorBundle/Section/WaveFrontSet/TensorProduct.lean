/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.TensorProduct
public import TauCeti.Geometry.Manifold.ModelWithCorners.LinearEquiv
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Topology.FiberBundle.Trivial

/-!
# The wave front set of an external tensor product on manifolds

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds modelled on
finite-dimensional real inner product spaces `E` and `E'`, and let `S` and `T` be real distribution
densities on `M` and `N`: continuous linear functionals on their scalar tests. Their external
tensor product `S ⊠ T` (`TauCeti.BundleTest.tensorProduct`) is a distribution density on `M × N`.
This file proves Hörmander's bound for its wave front set (Hörmander I, Theorem 8.2.9, on
manifolds):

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
the model `(I.prod J).transContinuousLinearEquiv (WithLp.prodContinuousLinearEquiv 2 ℝ E E').symm`
on the Euclidean product `WithLp 2 (E × E')`, with the same charts followed by the identification
`E × E' ≃ WithLp 2 (E × E')`. The identity of `M × N` is a diffeomorphism from the first model to
the second (`ContinuousLinearEquiv.toTransContinuousLinearEquiv`), and `S ⊠ T` is pushed forward
along it (`TauCeti.BundleTest.pushforwardCLM`) to a functional on the tests of the second model,
whose wave front set is described here. A covector `ζ` at `(x, y)` is then a linear form on
`WithLp 2 (E × E')`, and its restrictions to the two factors are `ζ ∘ ι₁` and `ζ ∘ ι₂`, for the
inclusions `ι₁ : E → WithLp 2 (E × E')` and `ι₂ : E' → WithLp 2 (E × E')`.

## The argument

Charts `c` of `M` and `d` of `N` give the chart `(x, y) ↦ (c x, d y)` of `M × N` with values in
the Euclidean product (`OpenPartialHomeomorph.prodWithLp`). In it, the components of `S ⊠ T` are
the Euclidean tensor products of the components of `S` in `c` and of `T` in `d`
(`TauCeti.BundleTest.chartComponent_pushforwardCLM_tensorProduct`), since both sides take the value
`S φ * T ψ` on the product test functions `φ ⊗ ψ`, which determine a distribution on a product
(`Distribution.tensorProduct_eq`). A covector `ζ` at `(x, y)` is read in this chart as the pair of
the readings of `ζ ∘ ι₁` in `c` and of `ζ ∘ ι₂` in `d`
(`OpenPartialHomeomorph.toDual_symm_comp_mfderiv_prodWithLp_symm`). So the Euclidean bound
`Distribution.waveFrontSet_transportCLM_tensorProduct_subset` and its converse for zero covectors
`Distribution.IsMicrolocallySmoothAt.of_transportCLM_tensorProduct_left` transfer to the manifold.

## Main results

* `OpenPartialHomeomorph.prodWithLp`: the product of two charts, with values in the Euclidean
  product; it is smooth with smooth inverse for the Euclidean product model
  (`OpenPartialHomeomorph.contMDiffOn_prodWithLp`,
  `OpenPartialHomeomorph.contMDiffOn_prodWithLp_symm`).
* `TauCeti.BundleTest.chartComponent_pushforwardCLM_tensorProduct`: the components of `S ⊠ T` in a
  product chart are the Euclidean tensor products of the components of `S` and `T`.
* `TauCeti.BundleTest.waveFrontSet_pushforwardCLM_tensorProduct_subset`: the wave front set bound
  for `S ⊠ T`.
* `TauCeti.BundleTest.mem_waveFrontSet_pushforwardCLM_tensorProduct_iff_of_comp_inr_eq_zero`,
  `TauCeti.BundleTest.mem_waveFrontSet_pushforwardCLM_tensorProduct_iff_of_comp_inl_eq_zero`: the
  exact description of the covectors of `WF(S ⊠ T)` vanishing on one factor.
* `TauCeti.BundleTest.waveFrontSet_pushforwardCLM_tensorProduct_of_waveFrontSet_right_eq_empty`,
  `TauCeti.BundleTest.waveFrontSet_pushforwardCLM_tensorProduct_of_waveFrontSet_left_eq_empty`:
  the wave front set of a tensor product with a factor that has none.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product) and §8.2 (the wave front
  set on a manifold, after Theorem 8.2.4).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 4.6.
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace WithLp InnerProductSpace
open scoped ContDiff Manifold Topology CompactConvergenceCLM RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-! ### Product charts with values in the Euclidean product -/

namespace OpenPartialHomeomorph

/-- The product `(x, y) ↦ (c x, d y)` of a chart `c` of `M` and a chart `d` of `N`, a chart of
`M × N` with values in the Euclidean product `WithLp 2 (E × E')`. -/
def prodWithLp (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N E') :
    OpenPartialHomeomorph (M × N) (WithLp 2 (E × E')) :=
  (c.prod d).transHomeomorph (prodContinuousLinearEquiv 2 ℝ E E').symm.toHomeomorph

variable (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N E')

@[simp]
theorem prodWithLp_source : (c.prodWithLp d).source = c.source ×ˢ d.source := by
  simp [prodWithLp]

theorem prodWithLp_target : (c.prodWithLp d).target = ofLp ⁻¹' (c.target ×ˢ d.target) := by
  ext z
  simp [prodWithLp]

@[simp]
theorem prodWithLp_apply (q : M × N) : c.prodWithLp d q = toLp 2 (c q.1, d q.2) := by
  simp [prodWithLp]

@[simp]
theorem prodWithLp_symm_apply (z : WithLp 2 (E × E')) :
    (c.prodWithLp d).symm z = (c.symm z.fst, d.symm z.snd) := by
  simp [prodWithLp]

/-- The identification `WithLp 2 (E × E') ≃ E × E'` maps the target of `c.prodWithLp d` into the
product of the targets of `c` and `d`. -/
theorem mapsTo_prodWithLp_target :
    MapsTo (prodContinuousLinearEquiv 2 ℝ E E') (c.prodWithLp d).target
      (c.target ×ˢ d.target) := fun z hz ↦ by
  simpa [prodWithLp_target] using hz

variable {c d} {n : ℕ∞ω}

/-- The product of two `C^n` charts is `C^n` for the Euclidean product model. -/
theorem contMDiffOn_prodWithLp (hc : ContMDiffOn I 𝓘(ℝ, E) n c c.source)
    (hd : ContMDiffOn J 𝓘(ℝ, E') n d d.source) :
    ContMDiffOn ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm)
      𝓘(ℝ, WithLp 2 (E × E')) n (c.prodWithLp d) (c.prodWithLp d).source := by
  rw [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_left, prodWithLp_source]
  have h : ContMDiffOn (I.prod J) 𝓘(ℝ, E × E') n (fun q : M × N ↦ (c q.1, d q.2))
      (c.source ×ˢ d.source) :=
    (hc.comp (contMDiffOn_fst (s := c.source ×ˢ d.source)) fun _ hq ↦ hq.1).prodMk_space
      (hd.comp (contMDiffOn_snd (s := c.source ×ˢ d.source)) fun _ hq ↦ hq.2)
  exact ((prodContinuousLinearEquiv 2 ℝ E E').symm.contDiff.contMDiff.comp_contMDiffOn h).congr
    fun q _ ↦ by simp

/-- The inverse of the product of two charts with `C^n` inverses is `C^n` for the Euclidean product
model. -/
theorem contMDiffOn_prodWithLp_symm (hcs : ContMDiffOn 𝓘(ℝ, E) I n c.symm c.target)
    (hds : ContMDiffOn 𝓘(ℝ, E') J n d.symm d.target) :
    ContMDiffOn 𝓘(ℝ, WithLp 2 (E × E'))
      ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm) n
      (c.prodWithLp d).symm (c.prodWithLp d).target := by
  rw [ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right, prodWithLp_target]
  have h₁ : ContMDiffOn 𝓘(ℝ, WithLp 2 (E × E')) I n (fun z : WithLp 2 (E × E') ↦ c.symm z.fst)
      (ofLp ⁻¹' (c.target ×ˢ d.target)) :=
    hcs.comp (fstL 2 ℝ E E').contDiff.contMDiff.contMDiffOn fun _ hz ↦ hz.1
  have h₂ : ContMDiffOn 𝓘(ℝ, WithLp 2 (E × E')) J n (fun z : WithLp 2 (E × E') ↦ d.symm z.snd)
      (ofLp ⁻¹' (c.target ×ˢ d.target)) :=
    hds.comp (sndL 2 ℝ E E').contDiff.contMDiff.contMDiffOn fun _ hz ↦ hz.2
  exact (h₁.prodMk h₂).congr fun z _ ↦ prodWithLp_symm_apply c d z

/-- **Covectors read in a product chart.** In the product `c.prodWithLp d` of two charts with
smooth inverses, a covector `ζ` at `q = (x, y)` for the Euclidean product model is read as the pair
of the readings, in `c` and in `d`, of its restrictions `ζ ∘ ι₁` to `T_x M` and `ζ ∘ ι₂` to
`T_y N`. -/
theorem toDual_symm_comp_mfderiv_prodWithLp_symm [CompleteSpace E] [CompleteSpace E']
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hds : ContMDiffOn 𝓘(ℝ, E') J ∞ d.symm d.target) {q : M × N}
    (hq : q ∈ (c.prodWithLp d).source)
    (ζ : TangentSpace ((I.prod J).transContinuousLinearEquiv
      (prodContinuousLinearEquiv 2 ℝ E E').symm) q →L[ℝ] ℝ) :
    (toDual ℝ (WithLp 2 (E × E'))).symm (ζ ∘L mfderiv 𝓘(ℝ, WithLp 2 (E × E'))
        ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm)
        (c.prodWithLp d).symm (c.prodWithLp d q)) =
      toLp 2
        ((toDual ℝ E).symm ((ζ ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inl ℝ E E') ∘L mfderiv 𝓘(ℝ, E) I c.symm (c q.1)),
          (toDual ℝ E').symm ((ζ ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inr ℝ E E') ∘L mfderiv 𝓘(ℝ, E') J d.symm (d q.2))) := by
  rw [prodWithLp_source] at hq
  have hc : MDifferentiableAt 𝓘(ℝ, E) I c.symm (c q.1) :=
    (hcs.contMDiffAt (c.open_target.mem_nhds (c.map_source hq.1))).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ, E') J d.symm (d q.2) :=
    (hds.contMDiffAt (d.open_target.mem_nhds (d.map_source hq.2))).mdifferentiableAt (by simp)
  have hfst : fstL 2 ℝ E E' (c.prodWithLp d q) = c q.1 := by simp
  have hsnd : sndL 2 ℝ E E' (c.prodWithLp d q) = d q.2 := by simp
  -- The inverse chart is `z ↦ (c⁻¹ z.1, d⁻¹ z.2)`; differentiate it componentwise.
  rw [ModelWithCorners.mfderiv_transContinuousLinearEquiv_right,
    show ⇑(c.prodWithLp d).symm = fun z ↦ ((c.symm ∘ fstL 2 ℝ E E') z, (d.symm ∘ sndL 2 ℝ E E') z)
      from funext (prodWithLp_symm_apply c d),
    mfderiv_prodMk ((hfst ▸ hc).comp _ (fstL 2 ℝ E E').mdifferentiableAt)
      ((hsnd ▸ hd).comp _ (sndL 2 ℝ E E').mdifferentiableAt),
    mfderiv_comp _ (hfst ▸ hc) (fstL 2 ℝ E E').mdifferentiableAt,
    mfderiv_comp _ (hsnd ▸ hd) (sndL 2 ℝ E E').mdifferentiableAt,
    ContinuousLinearMap.mfderiv_eq, ContinuousLinearMap.mfderiv_eq, hfst, hsnd]
  let ζ' : WithLp 2 (E × E') →L[ℝ] ℝ := ζ
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [toDual_symm_apply, prod_inner_apply, ofLp_toLp, toDual_symm_apply, toDual_symm_apply]
  -- Both sides apply `ζ` to vectors of `WithLp 2 (E × E')`, the tangent space at every point for
  -- the Euclidean product model; `ζ'` is `ζ` with this domain.
  change ζ' ((prodContinuousLinearEquiv 2 ℝ E E').symm (mfderiv 𝓘(ℝ, E) I c.symm (c q.1) w.fst,
      mfderiv 𝓘(ℝ, E') J d.symm (d q.2) w.snd)) =
    ζ' ((prodContinuousLinearEquiv 2 ℝ E E').symm (mfderiv 𝓘(ℝ, E) I c.symm (c q.1) w.fst, 0)) +
      ζ' ((prodContinuousLinearEquiv 2 ℝ E E').symm (0, mfderiv 𝓘(ℝ, E') J d.symm (d q.2) w.snd))
  rw [← map_add, ← map_add]
  exact congrArg (ζ' ∘ (prodContinuousLinearEquiv 2 ℝ E E').symm)
    (Prod.ext (add_zero _).symm (zero_add _).symm)

end OpenPartialHomeomorph

/-! ### The wave front set of a tensor product -/

namespace TauCeti.BundleTest

open OpenPartialHomeomorph

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- A wave front covector of a chart component of `T`, or a zero covector over its support,
read in the chart, is a wave front covector of `T` or a zero covector over the support of `T`. -/
private theorem mem_waveFrontSet_or_of_mem_chartComponent [IsManifold I ∞ M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {T : BundleTest I F V →L_c[ℝ] ℝ} {t : Trivialization F (π F V)} [MemTrivializationAtlas t]
    {c : OpenPartialHomeomorph M E} (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet) {x : M}
    (hx : x ∈ c.source) {ξ : TangentSpace I x →L[ℝ] ℝ} {v : F}
    (h : (c x, (toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x))) ∈
      (t.chartComponent c hc hct T v).waveFrontSet ∪
        Distribution.dsupport (t.chartComponent c hc hct T v) ×ˢ {0}) :
    TotalSpace.mk x ξ ∈ waveFrontSet I T ∨ (ξ = 0 ∧ x ∈ BundleTest.dsupport T) := by
  rcases h with h | ⟨hS, h0⟩
  · obtain ⟨-, hne, hns⟩ := Distribution.mem_waveFrontSet_iff.1 h
    exact Or.inl (mem_waveFrontSet_iff.2 ⟨mt (c.toDual_symm_comp_mfderiv_symm_eq_zero_iff
      hc hcs hx).2 hne, fun hs ↦ hns ((isMicrolocallySmoothAt_iff T hc hcs hct hx ξ).1 hs v)⟩)
  · refine Or.inr ⟨(c.toDual_symm_comp_mfderiv_symm_eq_zero_iff hc hcs hx).1 h0, ?_⟩
    simpa [c.left_inv hx] using
      t.dsupport_chartComponent_inter_target_subset c hc hct T v ⟨hS, c.map_source hx⟩

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [J.Boundaryless] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
  {c : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N E'}

/-- **The components of a tensor product in a product chart.** Read with the Euclidean product
model, the component along `v` of `S ⊠ T` in the product chart `c.prodWithLp d` is the Euclidean
tensor product of the component of `S` along `v` in `c` and the component of `T` along `1` in `d`,
moved to the Euclidean product. -/
theorem chartComponent_pushforwardCLM_tensorProduct (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hd : ContMDiffOn J 𝓘(ℝ, E') ∞ d d.source)
    {t : Trivialization ℝ (π ℝ (Trivial (M × N) ℝ))} [MemTrivializationAtlas t]
    {t₁ : Trivialization ℝ (π ℝ (Trivial M ℝ))} [MemTrivializationAtlas t₁]
    {t₂ : Trivialization ℝ (π ℝ (Trivial N ℝ))} [MemTrivializationAtlas t₂]
    (hct : (c.prodWithLp d).source ⊆ t.baseSet) (hct₁ : c.source ⊆ t₁.baseSet)
    (hct₂ : d.source ⊆ t₂.baseSet)
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] ℝ)
    (v : ℝ) :
    t.chartComponent (c.prodWithLp d) (contMDiffOn_prodWithLp hc hd) hct
        (pushforwardCLM ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
          (I.prod J) (M × N)).toContMDiffMap
          ((prodContinuousLinearEquiv 2 ℝ E E').symm.isProperMap_toTransContinuousLinearEquiv
            (I.prod J) (M × N)) (tensorProduct S T)) v =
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
    pushforwardCLM_apply]
  rw [← Complex.ofReal_mul, ← tensorProduct_tensor]
  congr 2
  -- The test of `M × N` extended from `φ ⊗ ψ` through the product chart is the tensor product of
  -- the tests extended from `φ` and `ψ`.
  refine BundleTest.ext fun q ↦ ?_
  rw [compCLM_apply, tensor_apply, Diffeomorph.coe_coe,
    ContinuousLinearEquiv.coe_toTransContinuousLinearEquiv, id]
  by_cases hq : q ∈ (c.prodWithLp d).source
  · have hq' : q.1 ∈ c.source ∧ q.2 ∈ d.source := by simpa using hq
    rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hq,
      Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hq'.1,
      Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hq'.2]
    simp [TestFunction.prodSMulCLM_apply]
    ring
  · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hq]
    rcases not_and_or.1 (by simpa using hq : ¬(q.1 ∈ c.source ∧ q.2 ∈ d.source)) with hq' | hq'
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hq', zero_mul]
    · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hq', mul_zero]

/-- **The wave front set of a tensor product on manifolds** (Hörmander I, Theorem 8.2.9). Read with
the Euclidean product model, a covector `ζ` at `(x, y)` in the wave front set of `S ⊠ T` has its
restriction `ξ = ζ ∘ ι₁` to `T_x M` in `WF(S)`, or `ξ = 0` with `x ∈ supp S`, and its restriction
`η = ζ ∘ ι₂` to `T_y N` in `WF(T)`, or `η = 0` with `y ∈ supp T`. Since wave front covectors are
nonzero, this is the bound
`WF(S ⊠ T) ⊆ (WF(S) × WF(T)) ∪ ((supp S × {0}) × WF(T)) ∪ (WF(S) × (supp T × {0}))`. -/
theorem waveFrontSet_pushforwardCLM_tensorProduct_subset
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] ℝ) :
    waveFrontSet ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm)
        (pushforwardCLM ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
          (I.prod J) (M × N)).toContMDiffMap
          ((prodContinuousLinearEquiv 2 ℝ E E').symm.isProperMap_toTransContinuousLinearEquiv
            (I.prod J) (M × N)) (tensorProduct S T)) ⊆
      {p | (TotalSpace.mk p.proj.1 (p.snd ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inl ℝ E E') ∈
              waveFrontSet I S ∨
          p.snd ∘L (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.inl ℝ E E' = 0 ∧
              p.proj.1 ∈ BundleTest.dsupport S) ∧
        (TotalSpace.mk p.proj.2 (p.snd ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inr ℝ E E') ∈
              waveFrontSet J T ∨
          p.snd ∘L (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.inr ℝ E E' = 0 ∧
              p.proj.2 ∈ BundleTest.dsupport T)} := by
  rintro ⟨⟨x, y⟩, ζ⟩ hp
  obtain ⟨hζ, hns⟩ := mem_waveFrontSet_iff.1 hp
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet ℝ I (Trivial M ℝ) (n := ∞) x
  obtain ⟨d, hd, hds, hdt, hyd⟩ := exists_chart_source_subset_baseSet ℝ J (Trivial N ℝ) (n := ∞) y
  have hq : (x, y) ∈ (c.prodWithLp d).source := by simp [hxc, hyd]
  have hPt : (c.prodWithLp d).source ⊆ (Trivial.trivialization (M × N) ℝ).baseSet := by simp
  -- Some component of `S ⊠ T` in the product chart is not microlocally smooth at `ζ` read there.
  rw [isMicrolocallySmoothAt_iff _ (contMDiffOn_prodWithLp hc hd)
    (contMDiffOn_prodWithLp_symm hcs hds) hPt hq] at hns
  obtain ⟨v, hv⟩ := not_forall.1 hns
  rw [chartComponent_pushforwardCLM_tensorProduct hc hd hPt hct hdt S T v] at hv
  have hne := mt ((c.prodWithLp d).toDual_symm_comp_mfderiv_symm_eq_zero_iff
    (contMDiffOn_prodWithLp hc hd) (contMDiffOn_prodWithLp_symm hcs hds) hq).1 hζ
  dsimp only at hv hne
  rw [toDual_symm_comp_mfderiv_prodWithLp_symm hcs hds hq ζ] at hv hne
  -- Apply the Euclidean bound to the tensor product of the components of `S` and `T`.
  have hmem := Distribution.waveFrontSet_transportCLM_tensorProduct_subset _ _ rfl _
    (Distribution.mem_waveFrontSet_iff.2 ⟨(c.prodWithLp d).map_source hq, hne, hv⟩)
  simp only [prodWithLp_apply, mem_ofPred_eq, toLp_fst, toLp_snd] at hmem
  exact ⟨mem_waveFrontSet_or_of_mem_chartComponent hc hcs hct hxc hmem.1,
    mem_waveFrontSet_or_of_mem_chartComponent hd hds hdt hyd hmem.2⟩

/-- A covector at `(x, y)` vanishing on `T_y N` whose restriction to `T_x M` lies in `WF(S)`, over
a point `y ∈ supp T`, lies in `WF(S ⊠ T)`. -/
private theorem mem_waveFrontSet_pushforwardCLM_tensorProduct_of_comp_inr_eq_zero
    {S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ} {T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] ℝ}
    {p : CotangentBundle
      ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm) (M × N)}
    (hη : p.snd ∘L (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.inr ℝ E E' = 0)
    (hS : TotalSpace.mk p.proj.1 (p.snd ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inl ℝ E E') ∈ waveFrontSet I S)
    (hT : p.proj.2 ∈ BundleTest.dsupport T) :
    p ∈ waveFrontSet ((I.prod J).transContinuousLinearEquiv
      (prodContinuousLinearEquiv 2 ℝ E E').symm)
        (pushforwardCLM ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
          (I.prod J) (M × N)).toContMDiffMap
          ((prodContinuousLinearEquiv 2 ℝ E E').symm.isProperMap_toTransContinuousLinearEquiv
            (I.prod J) (M × N)) (tensorProduct S T)) := by
  obtain ⟨⟨x, y⟩, ζ⟩ := p
  obtain ⟨hξ, hSns⟩ := mem_waveFrontSet_iff.1 hS
  refine mem_waveFrontSet_iff.2 ⟨fun hζ ↦ hξ ?_, fun hU ↦ hSns ?_⟩
  · dsimp only at hζ ⊢
    rw [hζ, ContinuousLinearMap.zero_comp]
    rfl
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet ℝ I (Trivial M ℝ) (n := ∞) x
  obtain ⟨d, hd, hds, hdt, hyd⟩ := exists_chart_source_subset_baseSet ℝ J (Trivial N ℝ) (n := ∞) y
  have hq : (x, y) ∈ (c.prodWithLp d).source := by simp [hxc, hyd]
  have hPt : (c.prodWithLp d).source ⊆ (Trivial.trivialization (M × N) ℝ).baseSet := by simp
  -- The component of `S ⊠ T` along `1` in the product chart is microlocally smooth at `ζ`.
  have h₁ := (isMicrolocallySmoothAt_iff _ (contMDiffOn_prodWithLp hc hd)
    (contMDiffOn_prodWithLp_symm hcs hds) hPt hq _).1 hU 1
  rw [chartComponent_pushforwardCLM_tensorProduct hc hd hPt hct hdt S T 1] at h₁
  dsimp only at h₁ hη
  rw [toDual_symm_comp_mfderiv_prodWithLp_symm hcs hds hq ζ] at h₁
  -- By the Euclidean converse, so is the component of `S` along `1` at `ζ ∘ ι₁`.
  have h₂ := h₁.of_transportCLM_tensorProduct_left rfl (mapsTo_prodWithLp_target c d)
    (by
      rw [toLp_snd, hη]
      exact (congrArg (toDual ℝ E').symm (ContinuousLinearMap.zero_comp _)).trans (map_zero _))
    (by simpa using Trivialization.mem_dsupport_chartComponent_one _ hd hdt hds hyd hT)
  simp only [prodWithLp_apply, toLp_fst] at h₂
  refine (isMicrolocallySmoothAt_iff S hc hcs hct hxc _).2 fun v ↦ ?_
  rw [Trivialization.chartComponent_eq_smul_chartComponent_one]
  exact h₂.smul _

/-- A covector at `(x, y)` vanishing on `T_x M` whose restriction to `T_y N` lies in `WF(T)`, over
a point `x ∈ supp S`, lies in `WF(S ⊠ T)`. -/
private theorem mem_waveFrontSet_pushforwardCLM_tensorProduct_of_comp_inl_eq_zero
    {S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ} {T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] ℝ}
    {p : CotangentBundle
      ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm) (M × N)}
    (hξ : p.snd ∘L (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.inl ℝ E E' = 0)
    (hS : p.proj.1 ∈ BundleTest.dsupport S)
    (hT : TotalSpace.mk p.proj.2 (p.snd ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inr ℝ E E') ∈ waveFrontSet J T) :
    p ∈ waveFrontSet ((I.prod J).transContinuousLinearEquiv
      (prodContinuousLinearEquiv 2 ℝ E E').symm)
        (pushforwardCLM ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
          (I.prod J) (M × N)).toContMDiffMap
          ((prodContinuousLinearEquiv 2 ℝ E E').symm.isProperMap_toTransContinuousLinearEquiv
            (I.prod J) (M × N)) (tensorProduct S T)) := by
  obtain ⟨⟨x, y⟩, ζ⟩ := p
  obtain ⟨hη, hTns⟩ := mem_waveFrontSet_iff.1 hT
  refine mem_waveFrontSet_iff.2 ⟨fun hζ ↦ hη ?_, fun hU ↦ hTns ?_⟩
  · dsimp only at hζ ⊢
    rw [hζ, ContinuousLinearMap.zero_comp]
    rfl
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet ℝ I (Trivial M ℝ) (n := ∞) x
  obtain ⟨d, hd, hds, hdt, hyd⟩ := exists_chart_source_subset_baseSet ℝ J (Trivial N ℝ) (n := ∞) y
  have hq : (x, y) ∈ (c.prodWithLp d).source := by simp [hxc, hyd]
  have hPt : (c.prodWithLp d).source ⊆ (Trivial.trivialization (M × N) ℝ).baseSet := by simp
  -- The component of `S ⊠ T` along `1` in the product chart is microlocally smooth at `ζ`.
  have h₁ := (isMicrolocallySmoothAt_iff _ (contMDiffOn_prodWithLp hc hd)
    (contMDiffOn_prodWithLp_symm hcs hds) hPt hq _).1 hU 1
  rw [chartComponent_pushforwardCLM_tensorProduct hc hd hPt hct hdt S T 1] at h₁
  dsimp only at h₁ hξ
  rw [toDual_symm_comp_mfderiv_prodWithLp_symm hcs hds hq ζ] at h₁
  -- By the Euclidean converse, so is the component of `T` along `1` at `ζ ∘ ι₂`.
  have h₂ := h₁.of_transportCLM_tensorProduct_right rfl (mapsTo_prodWithLp_target c d)
    (by
      rw [toLp_fst, hξ]
      exact (congrArg (toDual ℝ E).symm (ContinuousLinearMap.zero_comp _)).trans (map_zero _))
    (by simpa using Trivialization.mem_dsupport_chartComponent_one _ hc hct hcs hxc hS)
  simp only [prodWithLp_apply, toLp_snd] at h₂
  refine (isMicrolocallySmoothAt_iff T hd hds hdt hyd _).2 fun v ↦ ?_
  rw [Trivialization.chartComponent_eq_smul_chartComponent_one]
  exact h₂.smul _

/-- **The wave front set of a tensor product over covectors vanishing on the second factor.** A
covector `ζ` at `(x, y)` with `ζ ∘ ι₂ = 0` lies in `WF(S ⊠ T)` exactly when `(x, ζ ∘ ι₁)` lies in
`WF(S)` and `y ∈ supp T`. -/
theorem mem_waveFrontSet_pushforwardCLM_tensorProduct_iff_of_comp_inr_eq_zero
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] ℝ)
    {p : CotangentBundle
      ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm) (M × N)}
    (hη : p.snd ∘L (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.inr ℝ E E' = 0) :
    p ∈ waveFrontSet ((I.prod J).transContinuousLinearEquiv
      (prodContinuousLinearEquiv 2 ℝ E E').symm)
        (pushforwardCLM ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
          (I.prod J) (M × N)).toContMDiffMap
          ((prodContinuousLinearEquiv 2 ℝ E E').symm.isProperMap_toTransContinuousLinearEquiv
            (I.prod J) (M × N)) (tensorProduct S T)) ↔
      TotalSpace.mk p.proj.1 (p.snd ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inl ℝ E E') ∈ waveFrontSet I S ∧
        p.proj.2 ∈ BundleTest.dsupport T := by
  refine ⟨fun hp ↦ ?_, fun h ↦
    mem_waveFrontSet_pushforwardCLM_tensorProduct_of_comp_inr_eq_zero hη h.1 h.2⟩
  obtain ⟨hS, hT⟩ := waveFrontSet_pushforwardCLM_tensorProduct_subset S T hp
  refine ⟨hS.resolve_right fun h ↦ (mem_waveFrontSet_iff.1 hp).1
    (ContinuousLinearMap.withLpProd_ext (h.1.trans (ContinuousLinearMap.zero_comp _).symm)
      (hη.trans (ContinuousLinearMap.zero_comp _).symm)), hT.elim (fun h ↦ ?_) (·.2)⟩
  exact absurd hη (mem_waveFrontSet_iff.1 h).1

/-- **The wave front set of a tensor product over covectors vanishing on the first factor.** A
covector `ζ` at `(x, y)` with `ζ ∘ ι₁ = 0` lies in `WF(S ⊠ T)` exactly when `x ∈ supp S` and
`(y, ζ ∘ ι₂)` lies in `WF(T)`. -/
theorem mem_waveFrontSet_pushforwardCLM_tensorProduct_iff_of_comp_inl_eq_zero
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] ℝ)
    {p : CotangentBundle
      ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm) (M × N)}
    (hξ : p.snd ∘L (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.inl ℝ E E' = 0) :
    p ∈ waveFrontSet ((I.prod J).transContinuousLinearEquiv
      (prodContinuousLinearEquiv 2 ℝ E E').symm)
        (pushforwardCLM ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
          (I.prod J) (M × N)).toContMDiffMap
          ((prodContinuousLinearEquiv 2 ℝ E E').symm.isProperMap_toTransContinuousLinearEquiv
            (I.prod J) (M × N)) (tensorProduct S T)) ↔
      p.proj.1 ∈ BundleTest.dsupport S ∧
        TotalSpace.mk p.proj.2 (p.snd ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inr ℝ E E') ∈
            waveFrontSet J T := by
  refine ⟨fun hp ↦ ?_, fun h ↦
    mem_waveFrontSet_pushforwardCLM_tensorProduct_of_comp_inl_eq_zero hξ h.1 h.2⟩
  obtain ⟨hS, hT⟩ := waveFrontSet_pushforwardCLM_tensorProduct_subset S T hp
  refine ⟨hS.elim (fun h ↦ ?_) (·.2), hT.resolve_right fun h ↦ (mem_waveFrontSet_iff.1 hp).1
    (ContinuousLinearMap.withLpProd_ext (hξ.trans (ContinuousLinearMap.zero_comp _).symm)
      (h.1.trans (ContinuousLinearMap.zero_comp _).symm))⟩
  exact absurd hξ (mem_waveFrontSet_iff.1 h).1

/-- **Tensoring with a distribution density without wave front set.** If `WF(T) = ∅`, for instance
if `T` is a smooth density, then `WF(S ⊠ T)` consists of the covectors `ζ` at `(x, y)` vanishing on
`T_y N` with `(x, ζ ∘ ι₁) ∈ WF(S)` and `y ∈ supp T`. -/
theorem waveFrontSet_pushforwardCLM_tensorProduct_of_waveFrontSet_right_eq_empty
    (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) {T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] ℝ}
    (hT : waveFrontSet J T = ∅) :
    waveFrontSet ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm)
        (pushforwardCLM ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
          (I.prod J) (M × N)).toContMDiffMap
          ((prodContinuousLinearEquiv 2 ℝ E E').symm.isProperMap_toTransContinuousLinearEquiv
            (I.prod J) (M × N)) (tensorProduct S T)) =
      {p : CotangentBundle ((I.prod J).transContinuousLinearEquiv
          (prodContinuousLinearEquiv 2 ℝ E E').symm) (M × N) |
        p.snd ∘L (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.inr ℝ E E' = 0 ∧
        TotalSpace.mk p.proj.1 (p.snd ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inl ℝ E E') ∈ waveFrontSet I S ∧
          p.proj.2 ∈ BundleTest.dsupport T} := by
  ext p
  refine ⟨fun hp ↦ ?_, fun h ↦
    (mem_waveFrontSet_pushforwardCLM_tensorProduct_iff_of_comp_inr_eq_zero S T h.1).2 h.2⟩
  have hη := ((waveFrontSet_pushforwardCLM_tensorProduct_subset S T hp).2.resolve_left
    (by simp [hT])).1
  exact ⟨hη, (mem_waveFrontSet_pushforwardCLM_tensorProduct_iff_of_comp_inr_eq_zero S T hη).1 hp⟩

/-- **Tensoring with a distribution density without wave front set, on the left.** If
`WF(S) = ∅`, then `WF(S ⊠ T)` consists of the covectors `ζ` at `(x, y)` vanishing on `T_x M` with
`x ∈ supp S` and `(y, ζ ∘ ι₂) ∈ WF(T)`. -/
theorem waveFrontSet_pushforwardCLM_tensorProduct_of_waveFrontSet_left_eq_empty
    {S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ} (T : BundleTest J ℝ (Trivial N ℝ) →L_c[ℝ] ℝ)
    (hS : waveFrontSet I S = ∅) :
    waveFrontSet ((I.prod J).transContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm)
        (pushforwardCLM ((prodContinuousLinearEquiv 2 ℝ E E').symm.toTransContinuousLinearEquiv
          (I.prod J) (M × N)).toContMDiffMap
          ((prodContinuousLinearEquiv 2 ℝ E E').symm.isProperMap_toTransContinuousLinearEquiv
            (I.prod J) (M × N)) (tensorProduct S T)) =
      {p : CotangentBundle ((I.prod J).transContinuousLinearEquiv
          (prodContinuousLinearEquiv 2 ℝ E E').symm) (M × N) |
        p.snd ∘L (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.inl ℝ E E' = 0 ∧
        p.proj.1 ∈ BundleTest.dsupport S ∧
          TotalSpace.mk p.proj.2 (p.snd ∘L
            (prodContinuousLinearEquiv 2 ℝ E E').symm.toContinuousLinearMap ∘L
              ContinuousLinearMap.inr ℝ E E') ∈
              waveFrontSet J T} := by
  ext p
  refine ⟨fun hp ↦ ?_, fun h ↦
    (mem_waveFrontSet_pushforwardCLM_tensorProduct_iff_of_comp_inl_eq_zero S T h.1).2 h.2⟩
  have hξ := ((waveFrontSet_pushforwardCLM_tensorProduct_subset S T hp).1.resolve_left
    (by simp [hS])).1
  exact ⟨hξ, (mem_waveFrontSet_pushforwardCLM_tensorProduct_iff_of_comp_inl_eq_zero S T hξ).1 hp⟩

end TauCeti.BundleTest
