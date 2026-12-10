/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
public import TauCeti.Geometry.Manifold.ContMDiffMap.Prod
import TauCeti.Topology.Algebra.Support

/-!
# Product charts and product cutoffs on a product of manifolds

Let `M` and `N` be manifolds modelled on `𝕜ⁿ` and `𝕜ᵐ`, and chart `M × N` on `𝕜ⁿ⁺ᵐ` by
`TauCeti.prodEuclideanChartedSpace`. A chart `e` of `M` and a chart `e'` of `N` give the
**product chart** `e.prodEuclidean e'` of `M × N`, `(x, y) ↦ Φ (e x, e' y)` with `Φ` the
identification `EuclideanSpace.finAddEquivProd.symm` of `𝕜ⁿ × 𝕜ᵐ` with `𝕜ⁿ⁺ᵐ`. The preferred charts
of `TauCeti.prodEuclideanChartedSpace` are such products
(`TauCeti.prodEuclideanChartedSpace_chartAt_eq_prodEuclidean`), and the product of charts of the
maximal atlases of `C^r` manifolds lies in the maximal atlas of `M × N`
(`OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas`).

For real manifolds, cutoffs `ψ` on the target of `e` and `φ` on the target of `e'` give the
**product cutoff** `e.prodEuclideanCutoff e' ψ φ`, the test function `z ↦ ψ z₁ φ z₂` on the target
of the product chart, where `(z₁, z₂) = Φ⁻¹ z`. Pulled back to `M × N` it is the product of the
pullbacks of `ψ` and `φ` (`OpenPartialHomeomorph.cutoffPullback_prodEuclideanCutoff_one_apply`).
So families of cutoffs whose pullbacks add up to `1` on `M` and on `N` give, indexed by pairs, a
family of product cutoffs whose pullbacks add up to `1` on `M × N`
(`OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply`), and the chart reading
`z ↦ θ z · u (e.prodEuclidean e')⁻¹ z` of a product function `u (x, y) = f x g y` through a
product cutoff is the tensor product of the readings of `f` and `g`, read through `Φ⁻¹`
(`OpenPartialHomeomorph.cutoffPushforwardSchwartz_prodEuclideanCutoff_apply`).

These are the chart data, cutoffs and readings in which operators on `M` and on `N`, read in
charts of the factors, are compared with operators on `M × N`, such as the external products
`P ⊗ 1` and `1 ⊗ Q`.

## Main definitions

* `OpenPartialHomeomorph.prodEuclidean`: the product chart `(x, y) ↦ Φ (e x, e' y)`.
* `OpenPartialHomeomorph.prodEuclideanCutoff`: the product cutoff `z ↦ ψ z₁ φ z₂`.
* `ContMDiffMap.prodEuclideanMul`: the smooth function `(x, y) ↦ f x g y` on `M × N` for the
  charts `TauCeti.prodEuclideanChartedSpace`.
-/

public section

noncomputable section

open Set Function TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap

namespace OpenPartialHomeomorph

section Chart

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The **product chart** of charts `e` of `M` and `e'` of `N`: the chart `(x, y) ↦ Φ (e x, e' y)`
of `M × N` on `𝕜ⁿ⁺ᵐ`, for the identification `Φ = EuclideanSpace.finAddEquivProd.symm` of
`𝕜ⁿ × 𝕜ᵐ` with `𝕜ⁿ⁺ᵐ`. -/
def prodEuclidean (e : OpenPartialHomeomorph M (EuclideanSpace 𝕜 (Fin n)))
    (e' : OpenPartialHomeomorph N (EuclideanSpace 𝕜 (Fin m))) :
    OpenPartialHomeomorph (M × N) (EuclideanSpace 𝕜 (Fin (n + m))) :=
  (e.prod e').trans
    (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toHomeomorph.toOpenPartialHomeomorph

variable (e : OpenPartialHomeomorph M (EuclideanSpace 𝕜 (Fin n)))
  (e' : OpenPartialHomeomorph N (EuclideanSpace 𝕜 (Fin m)))

@[simp]
theorem prodEuclidean_apply (p : M × N) :
    e.prodEuclidean e' p = (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm (e p.1, e' p.2) :=
  (rfl)

@[simp]
theorem prodEuclidean_symm_apply (z : EuclideanSpace 𝕜 (Fin (n + m))) :
    (e.prodEuclidean e').symm z =
      (e.symm (EuclideanSpace.finAddEquivProd z).1, e'.symm (EuclideanSpace.finAddEquivProd z).2) :=
  (rfl)

@[simp]
theorem prodEuclidean_source : (e.prodEuclidean e').source = e.source ×ˢ e'.source := by
  simp [prodEuclidean]

@[simp]
theorem prodEuclidean_target :
    (e.prodEuclidean e').target =
      EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) ⁻¹' (e.target ×ˢ e'.target) := by
  ext z
  simp [prodEuclidean]

/-- The preferred chart at `p` of `TauCeti.prodEuclideanChartedSpace` is the product of the
preferred charts of the factors at `p.1` and `p.2`. -/
theorem _root_.TauCeti.prodEuclideanChartedSpace_chartAt_eq_prodEuclidean
    [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]
    (p : M × N) :
    @chartAt _ _ _ _ (prodEuclideanChartedSpace (𝕜 := 𝕜)) p =
      (chartAt (EuclideanSpace 𝕜 (Fin n)) p.1).prodEuclidean
        (chartAt (EuclideanSpace 𝕜 (Fin m)) p.2) :=
  prodEuclideanChartedSpace_chartAt p

variable [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]

attribute [local instance] prodEuclideanChartedSpace

variable {r : ℕ∞ω} [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r M]
  [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r N]

/-- The product of charts of the maximal atlases of `C^r` manifolds `M` and `N` is a chart of the
maximal atlas of `M × N`, charted on `𝕜ⁿ⁺ᵐ` by `TauCeti.prodEuclideanChartedSpace`. -/
theorem prodEuclidean_mem_maximalAtlas {e : OpenPartialHomeomorph M (EuclideanSpace 𝕜 (Fin n))}
    {e' : OpenPartialHomeomorph N (EuclideanSpace 𝕜 (Fin m))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r N) :
    e.prodEuclidean e' ∈
      IsManifold.maximalAtlas 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (M × N) := by
  have : IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (M × N) :=
    isManifold_prodEuclideanChartedSpace r
  -- Read through the identity diffeomorphism `D` with the product charted space, the product
  -- chart is the product of charts followed by the diffeomorphism of models `Φ`.
  let D := prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r
  let Φ := finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r
  have hp := IsManifold.mem_maximalAtlas_prod he he'
  refine (e.prodEuclidean e').mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · rw [prodEuclidean, coe_trans]
    refine (Φ.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hp).comp
      (s := (e.prodEuclidean e').source) D.contMDiff.contMDiffOn
      fun p hp ↦ by simpa [D] using hp)).congr fun p _ ↦ ?_
    -- The product chart lands in `ModelProd`, where `prod_apply` does not fire syntactically.
    simp only [D, Φ, comp_apply, coe_prodEuclideanDiffeomorph, id_eq,
      coe_finAddEquivProdSymmDiffeomorph]
    rfl
  · rw [prodEuclidean, coe_trans_symm]
    refine (D.symm.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hp).comp
      (s := (e.prodEuclidean e').target) Φ.symm.contMDiff.contMDiffOn
      fun z hz ↦ ?_)).congr fun z _ ↦ ?_
    · rw [prodEuclidean_target] at hz
      simpa only [Φ, coe_finAddEquivProdSymmDiffeomorph_symm, mem_preimage, prod_target] using hz
    · simp only [D, Φ, comp_apply, coe_prodEuclideanDiffeomorph_symm, id_eq,
        coe_finAddEquivProdSymmDiffeomorph_symm]
      rfl

end Chart

section Cutoff

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  (e : OpenPartialHomeomorph M (CoordinateSpace n))
  (e' : OpenPartialHomeomorph N (CoordinateSpace m))

/-- The function `z ↦ f z₁ g z₂` on `ℝⁿ⁺ᵐ`, for `(z₁, z₂) = EuclideanSpace.finAddEquivProd z`, is
supported in `Φ⁻¹ (tsupport f ×ˢ tsupport g)`. -/
private theorem tsupport_mul_finAddEquivProd_subset (f : CoordinateSpace n → ℝ)
    (g : CoordinateSpace m → ℝ) :
    tsupport (fun z : CoordinateSpace (n + m) ↦
        f (EuclideanSpace.finAddEquivProd z).1 * g (EuclideanSpace.finAddEquivProd z).2) ⊆
      EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ⁻¹' (tsupport f ×ˢ tsupport g) := by
  have h : (fun z : CoordinateSpace (n + m) ↦
        f (EuclideanSpace.finAddEquivProd z).1 * g (EuclideanSpace.finAddEquivProd z).2) =
      (fun p : CoordinateSpace n × CoordinateSpace m ↦ g p.2 • f p.1) ∘
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).toHomeomorph := by
    ext z
    simp [mul_comm]
  rw [h, tsupport_comp_eq_preimage]
  exact preimage_mono (tsupport_snd_smul_fst_subset _ _)

/-- The **product cutoff** of cutoffs `ψ` on the target of the chart `e` of `M` and `φ` on the
target of the chart `e'` of `N`: the test function `z ↦ ψ z₁ φ z₂` on the target of the product
chart `e.prodEuclidean e'`, where `(z₁, z₂) = EuclideanSpace.finAddEquivProd z`. -/
def prodEuclideanCutoff (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ) where
  toFun z := ψ (EuclideanSpace.finAddEquivProd z).1 * φ (EuclideanSpace.finAddEquivProd z).2
  contDiff' := by
    have hΦ := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).contDiff (n := ∞)
    exact (ψ.contDiff.comp (contDiff_fst.comp hΦ)).mul (φ.contDiff.comp (contDiff_snd.comp hΦ))
  hasCompactSupport' := by
    refine IsCompact.of_isClosed_subset ?_ (isClosed_tsupport _)
      (tsupport_mul_finAddEquivProd_subset ψ φ)
    rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
    exact (ψ.hasCompactSupport.prod φ.hasCompactSupport).image
      EuclideanSpace.finAddEquivProd.symm.continuous
  tsupport_subset' := (tsupport_mul_finAddEquivProd_subset ψ φ).trans fun z hz ↦ by
    rw [SetLike.mem_coe, TopologicalSpace.Opens.mem_mk, prodEuclidean_target]
    exact ⟨ψ.tsupport_subset hz.1, φ.tsupport_subset hz.2⟩

variable {e e'}

@[simp]
theorem prodEuclideanCutoff_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) (z : CoordinateSpace (n + m)) :
    e.prodEuclideanCutoff e' ψ φ z =
      ψ (EuclideanSpace.finAddEquivProd z).1 * φ (EuclideanSpace.finAddEquivProd z).2 :=
  (rfl)

/-- The product cutoff is supported in `Φ⁻¹ (tsupport ψ ×ˢ tsupport φ)`. -/
theorem tsupport_prodEuclideanCutoff_subset (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    tsupport (e.prodEuclideanCutoff e' ψ φ) ⊆
      EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ⁻¹' (tsupport ψ ×ˢ tsupport φ) :=
  tsupport_mul_finAddEquivProd_subset ψ φ

variable [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]

attribute [local instance] prodEuclideanChartedSpace

variable [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)

/-- **Pulled back to `M × N`, a product cutoff is the product of the pulled back cutoffs.** -/
theorem cutoffPullback_prodEuclideanCutoff_one_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) (p : M × N) :
    (e.prodEuclidean e').cutoffPullback (prodEuclidean_mem_maximalAtlas he he')
        (e.prodEuclideanCutoff e' ψ φ) 1 p =
      e.cutoffPullback he ψ 1 p.1 * e'.cutoffPullback he' φ 1 p.2 := by
  by_cases hp : p ∈ e.source ×ˢ e'.source
  · rw [cutoffPullback_one_apply_of_mem _ _ (by simpa using hp),
      cutoffPullback_one_apply_of_mem he _ hp.1, cutoffPullback_one_apply_of_mem he' _ hp.2]
    simp
  · rw [cutoffPullback_apply_of_notMem _ _ _ (by simpa using hp)]
    rcases not_and_or.1 (mem_prod.not.1 hp) with h | h
    · rw [cutoffPullback_apply_of_notMem he _ _ h, zero_mul]
    · rw [cutoffPullback_apply_of_notMem he' _ _ h, mul_zero]

/-- **Products of partitions of unity.** If the pullbacks of the cutoffs `ψ i` in charts `e i` of
`M` add up to `1`, and those of the cutoffs `φ j` in charts `e' j` of `N` do too, then the
pullbacks of the product cutoffs in the product charts add up to `1` on `M × N`. -/
theorem sum_cutoffPullback_prodEuclideanCutoff_one_apply {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace m)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)
    {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hφ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 y = 1) (p : M × N) :
    ∑ ij : ι × ι', ((e ij.1).prodEuclidean (e' ij.2)).cutoffPullback
        (prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
        ((e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2)) 1 p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [cutoffPullback_prodEuclideanCutoff_one_apply (he _) (he' _)]
  rw [← Finset.sum_mul_sum, hψ, hφ, mul_one]

omit [T2Space M] [T2Space N] in
/-- **The chart reading of a product function.** Read through a product cutoff in a product
chart, the function `(x, y) ↦ f x g y` on `M × N` is the tensor product of the readings of `f`
through `ψ` in `e` and of `g` through `φ` in `e'`, composed with
`EuclideanSpace.finAddEquivProd`. -/
theorem cutoffPushforwardSchwartz_prodEuclideanCutoff_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; 𝓘(ℝ, ℂ), ℂ⟯)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace (n + m)), M × N; 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : ∀ p, u p = f p.1 * g p.2) (z : CoordinateSpace (n + m)) :
    (e.prodEuclidean e').cutoffPushforwardSchwartz (prodEuclidean_mem_maximalAtlas he he')
        (e.prodEuclideanCutoff e' ψ φ) u z =
      SchwartzMap.prodSMul (e.cutoffPushforwardSchwartz he ψ f)
        (e'.cutoffPushforwardSchwartz he' φ g) (EuclideanSpace.finAddEquivProd z) := by
  simp only [cutoffPushforwardSchwartz_apply, prodEuclideanCutoff_apply, prodEuclidean_symm_apply,
    hu, SchwartzMap.prodSMul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

end Cutoff

end OpenPartialHomeomorph

namespace ContMDiffMap

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]

attribute [local instance] prodEuclideanChartedSpace

/-- The **product** `(x, y) ↦ f x g y` of smooth real functions `f` on `M` and `g` on `N`, as a
smooth function on `M × N` for the charts `TauCeti.prodEuclideanChartedSpace`: the product
`ContMDiffMap.mulProd`, smooth for the product model, read through the identity diffeomorphism
`TauCeti.prodEuclideanDiffeomorph` between the two charted spaces. -/
def prodEuclideanMul (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯) : C^∞⟮𝓘(ℝ, CoordinateSpace (n + m)), M × N; ℝ⟯ :=
  ⟨f.mulProd g, by
    simpa only [coe_prodEuclideanDiffeomorph, Function.comp_id] using (f.mulProd g).contMDiff.comp
      (prodEuclideanDiffeomorph (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N) ∞).contMDiff⟩

/-- As a function, `f.prodEuclideanMul g` is `f.mulProd g`; only the charts of `M × N` differ. -/
theorem coe_prodEuclideanMul (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯) : ⇑(f.prodEuclideanMul g) = ⇑(f.mulProd g) :=
  (rfl)

@[simp]
theorem prodEuclideanMul_apply (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯) (p : M × N) :
    f.prodEuclideanMul g p = f p.1 * g p.2 := by
  rw [coe_prodEuclideanMul, mulProd_apply]

/-- The product `(x, y) ↦ f x g y` is supported in `tsupport f ×ˢ tsupport g`. -/
theorem tsupport_prodEuclideanMul_subset (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯) :
    tsupport (f.prodEuclideanMul g) ⊆ tsupport f ×ˢ tsupport g := by
  rw [coe_prodEuclideanMul]
  exact tsupport_mulProd_subset f g

/-- If `f = 1` on the support of the cutoff `ψ` read through the chart `e`, and `g = 1` on that of
`φ` read through `e'`, then `(x, y) ↦ f x g y` is `1` on the support of the product cutoff read
through the product chart. -/
theorem prodEuclideanMul_prodEuclidean_symm_eq_one {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯} {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace m)} {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hfψ : ∀ y ∈ tsupport ψ, f (e.symm y) = 1)
    (hgφ : ∀ y ∈ tsupport φ, g (e'.symm y) = 1) :
    ∀ z ∈ tsupport (e.prodEuclideanCutoff e' ψ φ),
      f.prodEuclideanMul g ((e.prodEuclidean e').symm z) = 1 := fun z hz ↦ by
  have h := OpenPartialHomeomorph.tsupport_prodEuclideanCutoff_subset ψ φ hz
  rw [prodEuclideanMul_apply, OpenPartialHomeomorph.prodEuclidean_symm_apply, hfψ _ h.1,
    hgφ _ h.2, mul_one]

end ContMDiffMap
