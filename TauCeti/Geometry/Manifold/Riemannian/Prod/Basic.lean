/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Products of Riemannian manifolds

The product `M × N` of two Riemannian manifolds carries the product Riemannian metric, in which
the inner product of tangent vectors `(v₁, v₂)` and `(w₁, w₂)` at `(x, y)` is
`⟪v₁, w₁⟫ + ⟪v₂, w₂⟫`: the two factors are orthogonal and each carries its own metric. This is
the warped product (`TauCeti.Geometry.Manifold.Riemannian.WarpedProd`) with constant warping
function `1`. This file constructs that metric as that case and shows that it is `C^n`,
respectively continuous, when the metrics of both factors are. Products such as `S² × ℝ` and
`ℍ² × ℝ` are among Thurston's model geometries, and isometries of products are in
`TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic`.

## Main definitions

* `Bundle.RiemannianMetric.prodTangentSpace`: the product of two Riemannian metrics.
* `Bundle.ContMDiffRiemannianMetric.prodTangentSpace`: the product of two `C^n` Riemannian
  metrics, as a `C^n` Riemannian metric.
* `Bundle.ContMDiffRiemannianMetric.cylinder`: the product of a smooth metric with the standard
  metric of the real line.
* `TauCeti.Manifold.instRiemannianBundleProd`,
  `TauCeti.Manifold.instIsContinuousRiemannianBundleProd`, and
  `TauCeti.Manifold.instIsContMDiffRiemannianBundleProd`: the corresponding instances, in the
  `TauCeti` scope; use `open scoped TauCeti` to install them.

## Main results

* `TauCeti.Manifold.inner_tangentSpace_prod`: the inner product of the product metric is the sum
  of the inner products of the components.
* `TauCeti.Manifold.isWarpedProduct_one`: the product metric is the warped product with warping
  function `1`.
* `TauCeti.Manifold.inner_tangentSpace_prod_mk_zero` and
  `TauCeti.Manifold.inner_tangentSpace_prod_zero_mk`: tangent vectors supported in one factor
  have that factor's inner product.
* `TauCeti.Manifold.tangentSpaceProdLinearIsometryEquiv`: in the product metric, the tangent space
  of `M × N` is isometric to the `L²` product of the tangent spaces of the factors.
* `TauCeti.Manifold.tangentSpaceProdInl`, `TauCeti.Manifold.tangentSpaceProdInr`: the factor
  inclusions `v ↦ (v, 0)` and `w ↦ (0, w)` are linear isometries with orthogonal ranges
  (`TauCeti.Manifold.inner_tangentSpaceProdInl_tangentSpaceProdInr`); they are continuous on total
  spaces by `TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Inclusion`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, Chapter 2
  (product metrics).
-/

public section

open Bundle Bornology Manifold Set
open scoped Bundle ContDiff Manifold

noncomputable section

namespace Bundle.RiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The product of Riemannian metrics `g₁` on `M` and `g₂` on `N`: the Riemannian metric on
`M × N` whose inner product of tangent vectors `(v₁, v₂)` and `(w₁, w₂)` at `(x, y)` is
`g₁ x v₁ w₁ + g₂ y v₂ w₂`. This is the warped product `warpedProdTangentSpace` with warping
function `1`. -/
def prodTangentSpace (g₁ : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (g₂ : RiemannianMetric (fun y : N ↦ TangentSpace J y)) :
    RiemannianMetric (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
  g₁.warpedProdTangentSpace (fun _ ↦ 1) (fun _ ↦ one_ne_zero) g₂

/-- The product metric pairs tangent vectors factor by factor. -/
@[simp]
theorem prodTangentSpace_inner (g₁ : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (g₂ : RiemannianMetric (fun y : N ↦ TangentSpace J y)) (p : M × N)
    (v w : TangentSpace (I.prod J) p) :
    (g₁.prodTangentSpace g₂).inner p v w =
      g₁.inner p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 +
        g₂.inner p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [prodTangentSpace, warpedProdTangentSpace_inner, one_pow, one_mul]

end Bundle.RiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N] {n : ℕ∞ω}

/-- The product of `C^n` Riemannian metrics on `M` and `N` is a `C^n` Riemannian metric on
`M × N`. -/
def prodTangentSpace (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) :
    ContMDiffRiemannianMetric (I.prod J) n (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
  g₁.warpedProdTangentSpace (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) g₂

/-- The product of `C^n` Riemannian metrics pairs tangent vectors factor by factor. -/
@[simp]
theorem prodTangentSpace_inner
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (p : M × N)
    (v w : TangentSpace (I.prod J) p) :
    (g₁.prodTangentSpace g₂).inner p v w =
      g₁.inner p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 +
        g₂.inner p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [ContMDiffRiemannianMetric.prodTangentSpace, warpedProdTangentSpace_inner, one_pow, one_mul]

/-- Pairing with a lifted first-factor field in the product metric uses only the first factor. -/
theorem prodTangentSpace_inner_prodVectorField_zero
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (B : ∀ q : M, TangentSpace I q) (p : M × N) (v : TangentSpace (I.prod J) p) :
    (g₁.prodTangentSpace g₂).inner p v
        (TauCeti.Manifold.prodVectorField B (0 : ∀ q : N, TangentSpace J q) p) =
      g₁.inner p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 (B p.1) := by
  rw [prodTangentSpace_inner, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, map_zero, add_zero]

/-- Forgetting smoothness after taking the product of two `C^n` Riemannian metrics gives the
product of the underlying Riemannian metrics. -/
@[simp]
theorem prodTangentSpace_toRiemannianMetric
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) :
    (g₁.prodTangentSpace g₂).toRiemannianMetric =
      g₁.toRiemannianMetric.prodTangentSpace g₂.toRiemannianMetric := by
  rw [ContMDiffRiemannianMetric.prodTangentSpace, RiemannianMetric.prodTangentSpace,
    warpedProdTangentSpace_toRiemannianMetric]

end Bundle.ContMDiffRiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold (tangentSpaceProdEquiv)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- The cylinder metric `g + dt²` on `M × ℝ`: the product of `g` with the standard metric of
`ℝ`. -/
def cylinder : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
    (fun p : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) p) :=
  g.prodTangentSpace ((riemannianMetricVectorSpace ℝ).ofLE le_top)

/-- The cylinder metric is the product of `g` with the standard metric of `ℝ`. -/
theorem cylinder_eq_prodTangentSpace :
    g.cylinder = g.prodTangentSpace ((riemannianMetricVectorSpace ℝ).ofLE le_top) :=
  (rfl)

/-- The cylinder metric `g + dt²` pairs the `M`-components with `g` and multiplies the
`ℝ`-components. -/
@[simp]
theorem cylinder_inner (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    g.cylinder.inner p v w =
      g.inner p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 *
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2 := by
  rw [cylinder_eq_prodTangentSpace, prodTangentSpace_inner, ofLE_inner,
    TauCeti.riemannianMetricVectorSpace_inner, Real.inner_apply]

/-- The cylinder metric `g + dt²` at `(x, s)` and at `(x, t)` is the same bilinear form. -/
theorem cylinder_inner_mk (x : M) (s t : ℝ) :
    g.cylinder.inner (x, s) = g.cylinder.inner (x, t) := by
  ext v w
  refine (cylinder_inner g (x, s) v w).trans (Eq.trans ?_ (cylinder_inner g (x, t) v w).symm)
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply (x, s) v,
    TauCeti.Manifold.tangentSpaceProdEquiv_apply (x, s) w,
    TauCeti.Manifold.tangentSpaceProdEquiv_apply (x, t) v,
    TauCeti.Manifold.tangentSpaceProdEquiv_apply (x, t) w]
  -- `NormedSpace.fromTangentSpace` is the identity of `ℝ` at every point.
  rfl

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A product of Riemannian manifolds carries the product Riemannian metric. -/
@[instance_reducible]
noncomputable def instRiemannianBundleProd :
    RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
  ⟨RiemannianBundle.g.prodTangentSpace RiemannianBundle.g⟩

scoped[TauCeti] attribute [instance] Manifold.instRiemannianBundleProd

/-- The metric installed on a product is the product of the metrics of the factors. -/
@[simp]
theorem riemannianBundleProd_g :
    RiemannianBundle.g (E := fun p : M × N ↦ TangentSpace (I.prod J) p) =
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).prodTangentSpace
        (RiemannianBundle.g (E := fun y : N ↦ TangentSpace J y)) :=
  (rfl)

/-- In the product metric, the inner product of two tangent vectors is the sum of the inner
products of their components. -/
@[simp]
theorem inner_tangentSpace_prod (p : M × N) (v w : TangentSpace (I.prod J) p) :
    inner ℝ v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 :=
  RiemannianMetric.prodTangentSpace_inner _ _ p v w

/-- The product metric is the warped product with the constant warping function `1`. -/
theorem isWarpedProduct_one : IsWarpedProduct I J N (fun _ : M ↦ (1 : ℝ)) :=
  ⟨fun p v w ↦ by rw [inner_tangentSpace_prod, one_pow, one_mul]⟩

/-- The product metric is continuous when the metrics of both factors are. -/
theorem instIsContinuousRiemannianBundleProd [IsManifold I 1 M] [IsManifold J 1 N]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] :
    IsContinuousRiemannianBundle (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p) := by
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let _ : IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have := (isWarpedProduct_one (I := I) (J := J) (M := M) (N := N)).isContMDiffRiemannianBundle
    (n := 0) contMDiff_const
  exact IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I.prod J) (n := 0)

scoped[TauCeti] attribute [instance] Manifold.instIsContinuousRiemannianBundleProd

/-- The product metric is `C^n` when the metrics of both factors are. -/
theorem instIsContMDiffRiemannianBundleProd {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold J 1 N]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y)] :
    IsContMDiffRiemannianBundle (I.prod J) n (E × F)
      (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
  isWarpedProduct_one.isContMDiffRiemannianBundle contMDiff_const

scoped[TauCeti] attribute [instance] Manifold.instIsContMDiffRiemannianBundleProd

/-- Tangent vectors supported in the first factor have that factor's inner product. -/
@[simp]
theorem inner_tangentSpace_prod_mk_zero (p : M × N) (v w : TangentSpace I p.1) :
    inner ℝ (E := TangentSpace (I.prod J) p)
      ((v, 0) : TangentSpace I p.1 × TangentSpace J p.2)
      ((w, 0) : TangentSpace I p.1 × TangentSpace J p.2) = inner ℝ v w := by
  have h := inner_tangentSpace_prod p
    ((tangentSpaceProdEquiv (I := I) (J := J) p).symm (v, 0))
    ((tangentSpaceProdEquiv (I := I) (J := J) p).symm (w, 0))
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero] at h
  simpa only [tangentSpaceProdEquiv_symm_apply] using h

/-- Tangent vectors supported in the second factor have that factor's inner product. -/
@[simp]
theorem inner_tangentSpace_prod_zero_mk (p : M × N) (v w : TangentSpace J p.2) :
    inner ℝ (E := TangentSpace (I.prod J) p)
      ((0, v) : TangentSpace I p.1 × TangentSpace J p.2)
      ((0, w) : TangentSpace I p.1 × TangentSpace J p.2) = inner ℝ v w := by
  have h := inner_tangentSpace_prod p
    ((tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, v))
    ((tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, w))
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add] at h
  simpa only [tangentSpaceProdEquiv_symm_apply] using h

/-- In the product metric, the tangent space of `M × N` at `p` is isometric to the `L²` product of
the tangent spaces of the factors, via the canonical identification `tangentSpaceProdEquiv`.
Orthonormal bases of the two factors therefore combine into an orthonormal basis of the product
(`OrthonormalBasis.prod`). -/
def tangentSpaceProdLinearIsometryEquiv (p : M × N) :
    TangentSpace (I.prod J) p ≃ₗᵢ[ℝ] WithLp 2 (TangentSpace I p.1 × TangentSpace J p.2) :=
  ((tangentSpaceProdEquiv p).toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (TangentSpace I p.1 × TangentSpace J p.2)).symm).isometryOfInner
    fun v w ↦ by simp [WithLp.coe_symm_linearEquiv]

@[simp]
theorem tangentSpaceProdLinearIsometryEquiv_apply (p : M × N) (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdLinearIsometryEquiv p v = WithLp.toLp 2 (tangentSpaceProdEquiv p v) :=
  (rfl)

@[simp]
theorem tangentSpaceProdLinearIsometryEquiv_symm_apply (p : M × N)
    (v : WithLp 2 (TangentSpace I p.1 × TangentSpace J p.2)) :
    (tangentSpaceProdLinearIsometryEquiv p).symm v = (tangentSpaceProdEquiv p).symm v.ofLp :=
  (rfl)

/-- The first component of a product tangent vector has norm at most its product norm. -/
theorem norm_tangentSpaceProdEquiv_fst_le (p : M × N) (v : TangentSpace (I.prod J) p) :
    ‖(tangentSpaceProdEquiv p v).1‖ ≤ ‖v‖ := by
  have h := WithLp.norm_fst_le _ (tangentSpaceProdLinearIsometryEquiv p v)
  rw [LinearIsometryEquiv.norm_map] at h
  simpa only [tangentSpaceProdLinearIsometryEquiv_apply, WithLp.toLp_fst] using h

/-- The second component of a product tangent vector has norm at most its product norm. -/
theorem norm_tangentSpaceProdEquiv_snd_le (p : M × N) (v : TangentSpace (I.prod J) p) :
    ‖(tangentSpaceProdEquiv p v).2‖ ≤ ‖v‖ := by
  have h := WithLp.norm_snd_le _ (tangentSpaceProdLinearIsometryEquiv p v)
  rw [LinearIsometryEquiv.norm_map] at h
  simpa only [tangentSpaceProdLinearIsometryEquiv_apply, WithLp.toLp_snd] using h

/-- Inserting a vector into the first factor preserves its norm. -/
@[simp↓]
theorem norm_tangentSpaceProdEquiv_symm_mk_zero (p : M × N) (v : TangentSpace I p.1) :
    ‖(tangentSpaceProdEquiv (I := I) (J := J) p).symm (v, 0)‖ = ‖v‖ := by
  simpa only [tangentSpaceProdLinearIsometryEquiv_symm_apply, WithLp.ofLp_toLp,
    WithLp.norm_toLp_fst] using
    (tangentSpaceProdLinearIsometryEquiv (I := I) (J := J) p).symm.norm_map
      (WithLp.toLp 2 (v, 0))

/-- Inserting a vector into the second factor preserves its norm. -/
@[simp↓]
theorem norm_tangentSpaceProdEquiv_symm_zero_mk (p : M × N) (v : TangentSpace J p.2) :
    ‖(tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, v)‖ = ‖v‖ := by
  simpa only [tangentSpaceProdLinearIsometryEquiv_symm_apply, WithLp.ofLp_toLp,
    WithLp.norm_toLp_snd] using
    (tangentSpaceProdLinearIsometryEquiv (I := I) (J := J) p).symm.norm_map
      (WithLp.toLp 2 (0, v))

/-- The inclusion `v ↦ (v, 0)` of the tangent space of the first factor into the tangent space of
the product, a linear isometry for the product metric. -/
def tangentSpaceProdInl (p : M × N) : TangentSpace I p.1 →ₗᵢ[ℝ] TangentSpace (I.prod J) p where
  toLinearMap := (tangentSpaceProdEquiv p).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  norm_map' := norm_tangentSpaceProdEquiv_symm_mk_zero p

/-- The inclusion `w ↦ (0, w)` of the tangent space of the second factor into the tangent space of
the product, a linear isometry for the product metric. -/
def tangentSpaceProdInr (p : M × N) : TangentSpace J p.2 →ₗᵢ[ℝ] TangentSpace (I.prod J) p where
  toLinearMap := (tangentSpaceProdEquiv p).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  norm_map' := norm_tangentSpaceProdEquiv_symm_zero_mk p

@[simp]
theorem tangentSpaceProdInl_apply (p : M × N) (v : TangentSpace I p.1) :
    tangentSpaceProdInl (J := J) p v = (tangentSpaceProdEquiv p).symm (v, 0) :=
  (rfl)

@[simp]
theorem tangentSpaceProdInr_apply (p : M × N) (w : TangentSpace J p.2) :
    tangentSpaceProdInr (I := I) p w = (tangentSpaceProdEquiv p).symm (0, w) :=
  (rfl)

/-- The two factors are orthogonal in the product metric. -/
theorem inner_tangentSpaceProdInl_tangentSpaceProdInr (p : M × N) (v : TangentSpace I p.1)
    (w : TangentSpace J p.2) :
    inner ℝ (tangentSpaceProdInl p v) (tangentSpaceProdInr p w) = 0 := by
  simp [inner_tangentSpace_prod, -tangentSpaceProdEquiv_symm_apply]

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N] {n : ℕ∞ω}

/-- The bundle induced by the product metric of `g₁` and `g₂` is the product of the bundles
induced by the two factors. -/
theorem prodTangentSpace_riemannianBundle_eq_instRiemannianBundleProd
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
    (⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩ :
      RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)) =
      TauCeti.Manifold.instRiemannianBundleProd := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  rw [prodTangentSpace_toRiemannianMetric]
  exact congrArg RiemannianBundle.mk TauCeti.Manifold.riemannianBundleProd_g.symm

end Bundle.ContMDiffRiemannianMetric
