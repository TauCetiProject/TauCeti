/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Map
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# The metric `dt² + g` on the mapping torus of an isometry

Let `Φ` be a smooth isometry of a Riemannian manifold `(M, g)`. On the cover `ℝ × M` of the smooth
mapping torus `Y = (ℝ × M) / ((t, x) ∼ (t + 1, Φ⁻¹ x))` (`TauCeti.SmoothMappingTorus`), the product
metric `dt² + g` is invariant under the deck transformations `(t, x) ↦ (t + k, Φ^(-k) x)`, since
these translate `t` and act on `M` by the isometries `Φ^(-k)`. So it descends to a metric on `Y`
(`TauCeti.SmoothMappingTorus.productMetric`), for which the quotient map `ℝ × M → Y`,
`(t, x) ↦ [t, x]`, is a local Riemannian isometry
(`TauCeti.SmoothMappingTorus.isLocalRiemannianIsometry_uncurry_mk`). It is the only metric on `Y`
with this property (`TauCeti.SmoothMappingTorus.eq_productMetric`).

**Gradients of invariant functions.** Let `h` be a `C¹` function on `M` with `h ∘ Φ = h`, and `h_Y`
the function `[t, x] ↦ h x` it induces on `Y` (`TauCeti.SmoothMappingTorus.liftOfInvariant`). For
any metric on `Y` making the quotient map a local isometry from `dt² + g`, such as `productMetric`,
the gradient of `h_Y` at `[t, x]` is the image of `(0, grad h x)` under the differential of the
quotient map (`TauCeti.SmoothMappingTorus.mfderiv_uncurry_mk_mgradient`): it has no component
along `∂_t`.
Hence

* for every negative gradient trajectory `γ` of `h` on `M` (over any time set) and every `t`, the
  curve `σ ↦ [t, γ σ]` is a negative gradient trajectory of `h_Y` on `Y`
  (`TauCeti.SmoothMappingTorus.isMIntegralCurveOn_mk_neg_mgradient_liftOfInvariant`);
* every negative gradient trajectory of `h_Y` over an open preconnected time set stays in one fibre
  of the projection `Y → ℝ / ℤ`: its coordinate `t` is constant
  (`TauCeti.SmoothMappingTorus.proj_eq_of_isMIntegralCurveOn_neg_mgradient_liftOfInvariant`).

These are the trajectory computations of Morse–Bott functions on mapping tori, such as `cos θ` on
the Klein bottle, the mapping torus of complex conjugation of the circle, and `z + ε cos θ` on the
mapping torus of `S² × S¹` under a reflection: there the trajectories between critical circles are
read fibrewise from trajectories on `M`.

## Main definitions

* `TauCeti.SmoothMappingTorus.productMetric Φ`: the metric `dt² + g` on the mapping torus of an
  isometry `Φ`.

## Main results

* `TauCeti.SmoothMappingTorus.productMetric_inner_mfderiv_uncurry_mk`: the metric `productMetric`
  pairs the images of tangent vectors `(s, v)` and `(s', v')` at `(t, x)` to `s s' + ⟪v, v'⟫`.
* `TauCeti.SmoothMappingTorus.isLocalRiemannianIsometry_uncurry_mk`: the quotient map is a local
  Riemannian isometry from `dt² + g` to `productMetric`.
* `TauCeti.SmoothMappingTorus.eq_productMetric`: `productMetric` is the only metric with this
  property.
* `TauCeti.SmoothMappingTorus.mfderiv_uncurry_mk_mgradient`: the gradient of an induced function.
* `TauCeti.SmoothMappingTorus.mfderiv_proj_mgradient_liftOfInvariant`: it is vertical.
* `TauCeti.SmoothMappingTorus.isMIntegralCurveOn_mk_neg_mgradient_liftOfInvariant`,
  `TauCeti.SmoothMappingTorus.proj_eq_of_isMIntegralCurveOn_neg_mgradient_liftOfInvariant`, and
  their global versions for curves defined for all time: negative gradient trajectories on the
  fibres.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (product metrics and quotients by isometric group actions).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6 (Morse–Bott functions and their trajectories).
-/

public section

noncomputable section

open Bundle Function Set TauCeti.Manifold
open scoped ContDiff Manifold TauCeti

namespace TauCeti.SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The metric `dt² + g` -/

section Metric

variable [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (Φ : Isom I M)

/-- The product metric `dt² + g` on the cover `ℝ × M` of the mapping torus, as a smooth Riemannian
metric. -/
private def prodMetric : ContMDiffRiemannianMetric (𝓘(ℝ).prod I) ∞ (ℝ × E)
    (fun z : Cover Φ.toDiffeomorph ↦ TangentSpace (𝓘(ℝ).prod I) z) :=
  ((riemannianMetricVectorSpace ℝ).ofLE le_top).prodTangentSpace
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

omit [T2Space M] [LocallyCompactSpace M] in
/-- The smooth metric `prodMetric Φ` is the product metric installed on `ℝ × M`. -/
private theorem prodMetric_inner (p : ℝ × M) (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (prodMetric Φ).inner (p : Cover Φ.toDiffeomorph) v w = inner ℝ v w := by
  refine (ContMDiffRiemannianMetric.prodTangentSpace_inner (M := ℝ) (N := M) _ _ p v w).trans ?_
  rw [ContMDiffRiemannianMetric.ofLE_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner, inner_tangentSpace_prod]
  -- Mathlib's metric on the tangent spaces of `ℝ` is defined as `riemannianMetricVectorSpace ℝ`.
  rfl

omit [T2Space M] [LocallyCompactSpace M] in
/-- The deck transformations `k • (t, x) = (t + k, Φ^(-k) x)` are isometries of `dt² + g`: they
translate `t` and act on `M` by the isometries `Φ^(-k)`. -/
private theorem prodMetric_inner_mfderiv_smul (k : Multiplicative ℤ) (z : Cover Φ.toDiffeomorph)
    (v w : TangentSpace (𝓘(ℝ).prod I) z) :
    (prodMetric Φ).inner (k • z) (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (k • ·) z v)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (k • ·) z w) =
      (prodMetric Φ).inner z v w := by
  let ψ : Isom (𝓘(ℝ).prod I) (ℝ × M) :=
    ((AffineIsometryEquiv.vaddConst ℝ (k.toAdd : ℝ)).toRiemannianIsometry).prodCongr
      (Φ ^ (-k.toAdd))
  -- `Cover Φ.toDiffeomorph` is `ℝ × M`, on which `k` acts by the isometry `ψ`.
  have hψ : (fun z : Cover Φ.toDiffeomorph ↦ k • z) = ⇑ψ := by
    funext z
    obtain ⟨⟨t, x⟩, rfl⟩ := (Cover.ofProd Φ.toDiffeomorph).surjective z
    rw [Cover.smul_ofProd, Cover.ofProd_apply, Cover.ofProd_apply]
    simp only [ψ, RiemannianIsometry.prodCongr_apply, AffineIsometryEquiv.coe_toRiemannianIsometry,
      AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, ← RiemannianIsometry.toDiffeomorph_zpow,
      RiemannianIsometry.coe_toDiffeomorph]
    -- Both sides are the pair `(t + k, Φ^(-k) x)`; the equation is stated in
    -- `Cover Φ.toDiffeomorph`, the type synonym of `ℝ × M` that `simp` does not unfold.
    rfl
  have h := (prodMetric_inner Φ (ψ z) _ _).trans
    ((ψ.inner_mfderiv z v w).trans (prodMetric_inner Φ z v w).symm)
  rw [← hψ] at h
  exact h

/-- **The metric `dt² + g` on the mapping torus of an isometry `Φ` of `(M, g)`**, the quotient of
the product metric on `ℝ × M` by the deck transformations `(t, x) ↦ (t + k, Φ^(-k) x)`, which are
isometries of `dt² + g`. -/
def productMetric : ContMDiffRiemannianMetric (𝓘(ℝ).prod I) ∞ (ℝ × E)
    (fun z : SmoothMappingTorus Φ.toDiffeomorph ↦ TangentSpace (𝓘(ℝ).prod I) z) :=
  (prodMetric Φ).quotient (prodMetric_inner_mfderiv_smul Φ)

/-- The metric `dt² + g` pairs the images of two tangent vectors of `ℝ × M` under the quotient map
`ℝ × M → Y` as the product metric does: `(s, v)` and `(s', v')` at `(t, x)` pair to
`s s' + ⟪v, v'⟫`. -/
theorem productMetric_inner_mfderiv_uncurry_mk (t : ℝ) (x : M)
    (v w : TangentSpace (𝓘(ℝ).prod I) (t, x)) :
    (productMetric Φ).inner (mk Φ.toDiffeomorph t x)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk Φ.toDiffeomorph)) (t, x) v)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk Φ.toDiffeomorph)) (t, x) w) =
      inner ℝ v w := by
  -- The quotient map `ℝ × M → Y` is the orbit projection of the cover, read through `ofProd`.
  have h : uncurry (mk Φ.toDiffeomorph) =
      Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (Cover Φ.toDiffeomorph)) :=
    funext fun (t, x) ↦ by rw [uncurry_apply_pair, mk_def, Cover.ofProd_apply]
  rw [h, mk_def, Cover.ofProd_apply]
  exact ((prodMetric Φ).quotient_inner_mfderiv _ (t, x) v w).trans (prodMetric_inner Φ _ v w)

/-- **The quotient map is a local Riemannian isometry** from the product metric `dt² + g` on
`ℝ × M` to the metric `productMetric Φ` on the mapping torus. -/
theorem isLocalRiemannianIsometry_uncurry_mk :
    letI : RiemannianBundle
        (fun z : SmoothMappingTorus Φ.toDiffeomorph ↦ TangentSpace (𝓘(ℝ).prod I) z) :=
      ⟨(productMetric Φ).toRiemannianMetric⟩
    IsLocalRiemannianIsometry (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk Φ.toDiffeomorph)) := by
  let : RiemannianBundle
      (fun z : SmoothMappingTorus Φ.toDiffeomorph ↦ TangentSpace (𝓘(ℝ).prod I) z) :=
    ⟨(productMetric Φ).toRiemannianMetric⟩
  exact ⟨contMDiff_uncurry_mk _,
    (isLocalDiffeomorph_uncurry_mk _).isInvertible_mfderiv (by simp),
    fun p v w ↦ productMetric_inner_mfderiv_uncurry_mk Φ p.1 p.2 v w⟩

/-- **Uniqueness of the metric `dt² + g`.** A metric on the mapping torus for which the quotient
map `ℝ × M → Y` preserves the inner products of the product metric is `productMetric Φ`. -/
theorem eq_productMetric
    (g : ContMDiffRiemannianMetric (𝓘(ℝ).prod I) ∞ (ℝ × E)
      (fun z : SmoothMappingTorus Φ.toDiffeomorph ↦ TangentSpace (𝓘(ℝ).prod I) z))
    (hg : ∀ (t : ℝ) (x : M) (v w : TangentSpace (𝓘(ℝ).prod I) (t, x)),
      g.inner (mk Φ.toDiffeomorph t x)
          (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk Φ.toDiffeomorph)) (t, x) v)
          (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk Φ.toDiffeomorph)) (t, x) w) =
        inner ℝ v w) :
    g = productMetric Φ := by
  ext z v w
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective Φ.toDiffeomorph z
  have hsurj := ((isLocalDiffeomorph_uncurry_mk (n := ∞) Φ.toDiffeomorph).isInvertible_mfderiv
    (by simp) (t, x)).surjective
  obtain ⟨v, rfl⟩ := hsurj v
  obtain ⟨w, rfl⟩ := hsurj w
  exact (hg t x v w).trans (productMetric_inner_mfderiv_uncurry_mk Φ t x v w).symm

end Metric

/-! ### Gradients of invariant functions -/

section Gradient

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {φ : M ≃ₘ^∞⟮I, I⟯ M}
  [RiemannianBundle (fun z : SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod I) z)]
  {h : M → ℝ} (hh : ∀ x, h (φ x) = h x)

/-- **The gradient of an induced function.** Let the quotient map `ℝ × M → Y` be a local
Riemannian isometry from `dt² + g`, as it is for `TauCeti.SmoothMappingTorus.productMetric`, and
let `h` be a `C¹` function on `M` with `h ∘ φ = h`. The gradient of the function `[t, x] ↦ h x` at
`[t, x]` is the image of `(0, grad h x)` under the differential of the quotient map. -/
theorem mfderiv_uncurry_mk_mgradient
    (hY : IsLocalRiemannianIsometry (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)))
    (hd : ContMDiff I 𝓘(ℝ) 1 h) (t : ℝ) (x : M) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((tangentSpaceProdEquiv (t, x)).symm (0, mgradient I h x)) =
      mgradient (𝓘(ℝ).prod I) (liftOfInvariant φ h hh) (mk φ t x) := by
  have hl := contMDiff_liftOfInvariant φ (by simp) hh hd
  have hgrad := hY.mfderiv_mgradient_comp (hl.mdifferentiableAt one_ne_zero) (x := (t, x))
  rw [liftOfInvariant_comp_uncurry_mk] at hgrad
  -- The function `(t, x) ↦ h x` is `0 ∘ fst + h ∘ snd`, whose gradient for the product metric is
  -- `(0, grad h)`.
  have hsum : h ∘ Prod.snd = (fun _ : ℝ ↦ (0 : ℝ)) ∘ Prod.fst + h ∘ (Prod.snd : ℝ × M → M) := by
    funext ⟨a, b⟩
    simp
  rw [hsum, mgradient_comp_fst_add_comp_snd mdifferentiable_const (hd.mdifferentiable one_ne_zero),
    mgradient_const] at hgrad
  have hv : prodVectorField (I := 𝓘(ℝ)) (J := I) 0 (mgradient I h) (t, x) =
      (tangentSpaceProdEquiv (t, x)).symm (0, mgradient I h x) := by
    apply (tangentSpaceProdEquiv (t, x)).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply,
      Pi.zero_apply]
  rw [hv] at hgrad
  exact hgrad

/-- **The gradient of an induced function is vertical.** Its image under the differential of the
projection `Y → ℝ / ℤ` vanishes. -/
theorem mfderiv_proj_mgradient_liftOfInvariant
    (hY : IsLocalRiemannianIsometry (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)))
    (hd : ContMDiff I 𝓘(ℝ) 1 h) (z : SmoothMappingTorus φ) :
    mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) z
      (mgradient (𝓘(ℝ).prod I) (liftOfInvariant φ h hh) z) = 0 := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  rw [uncurry_apply_pair, ← mfderiv_uncurry_mk_mgradient hh hY hd]
  exact mfderiv_proj_mfderiv_uncurry_mk φ t x 0 _

/-- **Negative gradient trajectories in the fibres.** For every negative gradient trajectory `γ` of
`h` on `M` over a time set `s` and every `t`, the curve `σ ↦ [t, γ σ]` is a negative gradient
trajectory over `s` of the induced function `[t, x] ↦ h x` on the mapping torus. -/
theorem isMIntegralCurveOn_mk_neg_mgradient_liftOfInvariant
    (hY : IsLocalRiemannianIsometry (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)))
    (hd : ContMDiff I 𝓘(ℝ) 1 h) (t : ℝ) {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I h) s) :
    IsMIntegralCurveOn (fun σ ↦ mk φ t (γ σ))
      (-mgradient (𝓘(ℝ).prod I) (liftOfInvariant φ h hh)) s := by
  refine hγ.map_of_mfderiv_eq (f := mk φ t)
    (fun σ _ ↦ (contMDiff_mk φ t (γ σ)).mdifferentiableAt (by simp)) fun σ _ ↦ ?_
  rw [Pi.neg_apply, map_neg, mfderiv_mk_apply φ (by simp), Pi.neg_apply,
    mfderiv_uncurry_mk_mgradient hh hY hd]

/-- **Negative gradient trajectories in the fibres.** For every negative gradient trajectory `γ` of
`h` on `M` and every `t`, the curve `σ ↦ [t, γ σ]` is a negative gradient trajectory of the induced
function `[t, x] ↦ h x` on the mapping torus. -/
theorem isMIntegralCurve_mk_neg_mgradient_liftOfInvariant
    (hY : IsLocalRiemannianIsometry (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)))
    (hd : ContMDiff I 𝓘(ℝ) 1 h) (t : ℝ) {γ : ℝ → M} (hγ : IsMIntegralCurve γ (-mgradient I h)) :
    IsMIntegralCurve (fun σ ↦ mk φ t (γ σ))
      (-mgradient (𝓘(ℝ).prod I) (liftOfInvariant φ h hh)) :=
  isMIntegralCurve_iff_isMIntegralCurveOn.2 <|
    isMIntegralCurveOn_mk_neg_mgradient_liftOfInvariant hh hY hd t
      (isMIntegralCurve_iff_isMIntegralCurveOn.1 hγ)

/-- **Negative gradient trajectories keep `t` constant.** Every negative gradient trajectory of
the induced function `[t, x] ↦ h x` on the mapping torus over an open preconnected time set `s`
stays in one fibre of the projection `Y → ℝ / ℤ`. -/
theorem proj_eq_of_isMIntegralCurveOn_neg_mgradient_liftOfInvariant
    (hY : IsLocalRiemannianIsometry (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)))
    (hd : ContMDiff I 𝓘(ℝ) 1 h) {Γ : ℝ → SmoothMappingTorus φ} {s : Set ℝ}
    (hΓ : IsMIntegralCurveOn Γ (-mgradient (𝓘(ℝ).prod I) (liftOfInvariant φ h hh)) s)
    (hs : IsOpen s) (hs' : IsPreconnected s) {σ σ' : ℝ} (hσ : σ ∈ s) (hσ' : σ' ∈ s) :
    proj φ (Γ σ) = proj φ (Γ σ') :=
  hΓ.apply_eq_of_mfderiv_apply_eq_zero hs hs'
    (fun r _ ↦ (contMDiff_proj φ (Γ r)).mdifferentiableAt (by simp))
    (fun r _ ↦ by
      rw [Pi.neg_apply, map_neg, mfderiv_proj_mgradient_liftOfInvariant hh hY hd, neg_zero])
    hσ' hσ

/-- **Negative gradient trajectories keep `t` constant.** Every negative gradient trajectory of
the induced function `[t, x] ↦ h x` on the mapping torus stays in one fibre of the projection
`Y → ℝ / ℤ`. -/
theorem proj_eq_of_isMIntegralCurve_neg_mgradient_liftOfInvariant
    (hY : IsLocalRiemannianIsometry (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)))
    (hd : ContMDiff I 𝓘(ℝ) 1 h) {Γ : ℝ → SmoothMappingTorus φ}
    (hΓ : IsMIntegralCurve Γ (-mgradient (𝓘(ℝ).prod I) (liftOfInvariant φ h hh)))
    (σ σ' : ℝ) : proj φ (Γ σ) = proj φ (Γ σ') :=
  proj_eq_of_isMIntegralCurveOn_neg_mgradient_liftOfInvariant hh hY hd
    (isMIntegralCurve_iff_isMIntegralCurveOn.1 hΓ) isOpen_univ isPreconnected_univ
    (mem_univ σ) (mem_univ σ')

end Gradient

end TauCeti.SmoothMappingTorus
