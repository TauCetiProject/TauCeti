/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Trajectory
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# The product metric on the Klein bottle and the negative gradient flow of `cos θ`

On the Klein bottle `K = (ℝ × S¹) / ((t + 1, z) ∼ (t, conj z))` (`TauCeti.KleinBottle`), write
`[t, θ]` for the point `[t, e^{iθ}]` (`TauCeti.KleinBottle.mkAngle`). The height function
`[t, θ] ↦ cos θ` (`TauCeti.KleinBottle.height`) is Morse–Bott, with the maximum circle
`C₁ = {θ = 0}`, whose negative normal line is the Möbius line, and the minimum circle
`C₀ = {θ = π}`. This file equips `K` itself with the product metric

`g = h(θ) dθ² + dt²`

for a `C^n` profile `h > 0` which is even and `2π`-periodic, and identifies the negative gradient
flow of the height for `g` on `K` with the flow of the field `(sin θ / h θ) ∂_θ` on the plane of
angular coordinates, whose trajectories are described in
`TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Trajectory`.

* **The angular cover.** The map `(θ, t) ↦ [t, e^{iθ}]` (`TauCeti.KleinBottle.angleCover`) is a
  surjective smooth local diffeomorphism from the plane onto `K`
  (`TauCeti.KleinBottle.isLocalDiffeomorph_angleCover`). Its fibres are the orbits of the
  deck transformations `(θ, t) ↦ ((-1) ^ k (θ + 2πm), t + k)`, `k m : ℤ`
  (`TauCeti.KleinBottle.angleCover_eq_angleCover_iff`): moving `t` across the seam
  `[t + 1, θ] = [t, -θ]` reflects the angle.
* **The metric.** On the plane, `g` is the sheared metric of the torus without shear
  (`TauCeti.shearedPlaneRiemannianMetric` with `a = 0`). It has no `dθ dt` term, and the deck
  transformations act on tangent vectors by `(v_θ, v_t) ↦ (±v_θ, v_t)`, so `g` is invariant under
  them exactly because `h` is even and `2π`-periodic. Hence `g` descends to a `C^n` metric on `K`
  (`TauCeti.KleinBottle.productRiemannianMetric`), which in the angular coordinates is `g` again
  (`TauCeti.KleinBottle.productRiemannianMetric_inner_mfderiv`).
* **The gradient.** At `[t, θ]`, the negative gradient of the height for this metric is the image
  of `(sin θ / h θ) ∂_θ` under the angular cover
  (`TauCeti.KleinBottle.mgradient_height_angleCover`); it vanishes exactly on the two critical
  circles (`TauCeti.KleinBottle.mgradient_height_angleCover_eq_zero_iff`).
* **The trajectories.** Integral curves on the plane project to negative gradient trajectories on
  `K`, and for `n ≥ 1` the flow on `K` is complete and every trajectory is such a projection
  (`TauCeti.KleinBottle.exists_isMIntegralCurve_neg_mgradient_height`,
  `TauCeti.KleinBottle.eq_angleCover_comp_of_isMIntegralCurve`). Trajectories keep `t` constant:
  the projection of `K` to its base circle is constant along each of them
  (`TauCeti.KleinBottle.proj_eq_of_isMIntegralCurve`). A trajectory through a point off the
  critical circles runs from `[t, 0] ∈ C₁` to `[t, π] ∈ C₀` over a single base point `[t]`
  (`TauCeti.KleinBottle.exists_tendsto_of_isMIntegralCurve_of_height_mem_Ioo`), so both endpoint
  maps of the trajectory space are the double cover `ℝ / 2ℤ → ℝ / ℤ` of
  `TauCeti.KleinBottle.existsUnique_mkAngle_eq_of_height_mem_Ioo`.

The coefficient `TauCeti.shearedTorusCoeff` is smooth, positive, even and `2π`-periodic, and for
it `g` is the Euclidean metric in the signed Morse coordinates of the two critical circles
(`TauCeti.shearedTorusMetric_shearedTorusCoeff_of_le_cos`,
`TauCeti.shearedTorusMetric_shearedTorusCoeff_of_cos_le`), so it is an instance of this
construction. The transversality of the stable and unstable manifolds of the critical circles,
and the signs of the trajectory correspondence, are not treated here.

## Main definitions

* `TauCeti.KleinBottle.angleCover`: the angular cover `(θ, t) ↦ [t, e^{iθ}]`.
* `TauCeti.KleinBottle.productRiemannianMetric`: the product metric `h(θ) dθ² + dt²` on `K`.

## Main results

* `TauCeti.KleinBottle.isLocalDiffeomorph_angleCover`,
  `TauCeti.KleinBottle.angleCover_eq_angleCover_iff`: the angular cover and its fibres.
* `TauCeti.KleinBottle.mgradient_height_angleCover`: the gradient of the height.
* `TauCeti.KleinBottle.exists_isMIntegralCurve_neg_mgradient_height`: the flow is complete.
* `TauCeti.KleinBottle.proj_eq_of_isMIntegralCurve`: trajectories keep `t` constant.
* `TauCeti.KleinBottle.exists_tendsto_of_isMIntegralCurve_of_height_mem_Ioo`: the endpoints of the
  trajectories from `C₁` to `C₀`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott homology and its orientation local systems).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings and quotients by isometric group actions).
-/

public section

noncomputable section

open Real Set Filter Topology Function Metric Bundle
open scoped Manifold ContDiff

namespace TauCeti

open TauCeti.Manifold

namespace KleinBottle

attribute [local instance] finrank_real_complex_fact'

/-! ### The angular cover -/

/-- **The angular cover of the Klein bottle**: the map `(θ, t) ↦ [t, e^{iθ}]` from the plane of
angular coordinates. -/
def angleCover (x : ℝ × ℝ) : KleinBottle :=
  mkAngle x.2 x.1

@[simp]
theorem angleCover_apply (x : ℝ × ℝ) : angleCover x = mkAngle x.2 x.1 :=
  (rfl)

/-- The angular cover is a smooth local diffeomorphism: it is the swap `(θ, t) ↦ (t, θ)`, followed
by `Circle.exp` on the second factor and the quotient map of the mapping torus. -/
theorem isLocalDiffeomorph_angleCover :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) ∞ angleCover := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  intro x
  -- `Circle.homeomorphSphere` is the identity on underlying complex numbers, and the circle is a
  -- manifold through the charts of the unit sphere of `ℂ`.
  have hexp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (fun θ ↦ Circle.homeomorphSphere (Circle.exp θ)) x.1 := by
    rw [show (fun θ ↦ Circle.homeomorphSphere (Circle.exp θ)) =
        fun θ ↦ (⟨Circle.exp θ, (Circle.exp θ).property⟩ : sphere (0 : ℂ) 1) from
      funext fun θ ↦ Subtype.ext (Circle.coe_homeomorphSphere_apply _)]
    exact isLocalDiffeomorphAt_circleExp x.1
  have h₁ := (Diffeomorph.prodComm 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞).isLocalDiffeomorph x
  have h₂ := ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph x.2).prodMap hexp
  have h₃ := SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk (n := ∞) conjCircleDiffeomorph
    (x.2, Circle.homeomorphSphere (Circle.exp x.1))
  have hp : angleCover = uncurry (SmoothMappingTorus.mk conjCircleDiffeomorph) ∘
      (Prod.map (Diffeomorph.refl 𝓘(ℝ) ℝ ∞) fun θ ↦ Circle.homeomorphSphere (Circle.exp θ)) ∘
        Diffeomorph.prodComm 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ :=
    funext fun y ↦ mkAngle_def y.2 y.1
  rw [hp]
  exact IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂))
    (hg := h₃)

/-- Every point of the Klein bottle is in the image of the angular cover. -/
theorem angleCover_surjective : Surjective angleCover := fun y ↦ by
  obtain ⟨t, θ, -, rfl⟩ := exists_mkAngle_eq y
  exact ⟨(θ, t), rfl⟩

/-- The deck transformations of the angular cover: `(θ, t) ↦ ((-1) ^ k (θ + 2πm), t + k)` for
integers `k` and `m`. -/
theorem angleCover_deck (k m : ℤ) (x : ℝ × ℝ) :
    angleCover ((-1) ^ k * (x.1 + m * (2 * π)), x.2 + k) = angleCover x := by
  rw [angleCover_apply, angleCover_apply, mkAngle_add_intCast, ← mul_assoc, ← zpow_add₀ (by simp),
    Even.neg_one_zpow ⟨k, rfl⟩, one_mul, mkAngle_add_intCast_mul_two_pi]

/-- **The fibres of the angular cover** are the orbits of its deck transformations:
`[t, θ] = [t', θ']` exactly when `(θ', t') = ((-1) ^ k (θ + 2πm), t + k)` for some integers `k` and
`m`. -/
theorem angleCover_eq_angleCover_iff {x y : ℝ × ℝ} :
    angleCover x = angleCover y ↔
      ∃ k m : ℤ, y = ((-1) ^ k * (x.1 + m * (2 * π)), x.2 + k) := by
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · have hproj := congrArg (SmoothMappingTorus.proj conjCircleDiffeomorph) hxy
    simp only [angleCover_apply, proj_mkAngle] at hproj
    obtain ⟨k, hk⟩ :=
      AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hproj.symm)
    rw [zsmul_eq_mul, mul_one] at hk
    have hy : y.2 = x.2 + k := by linarith
    rw [angleCover_apply, angleCover_apply, hy, mkAngle_add_intCast, mkAngle_def,
      mkAngle_def] at hxy
    have hexp := Circle.homeomorphSphere.injective
      (SmoothMappingTorus.mk_injective conjCircleDiffeomorph x.2 hxy)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp.symm
    refine ⟨k, m, Prod.ext ?_ hy⟩
    calc y.1 = (-1) ^ k * ((-1) ^ k * y.1) := by
          rw [← mul_assoc, ← zpow_add₀ (by simp), Even.neg_one_zpow ⟨k, rfl⟩, one_mul]
      _ = (-1) ^ k * (x.1 + m * (2 * π)) := by rw [hm]
  · rintro ⟨k, m, rfl⟩
    exact (angleCover_deck k m x).symm

/-- The differential of the angular cover is invariant under maps `σ` of the plane that commute
with it: at `σ x`, precomposed with the derivative of `σ` at `x`, it is the differential at `x`.
-/
private theorem mfderiv_angleCover_of_comp_eq {σ : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    {x : ℝ × ℝ} (hσ : HasFDerivAt σ L x) (hpσ : ∀ z, angleCover (σ z) = angleCover z)
    (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover (σ x) (L v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x v := by
  have hp := (isLocalDiffeomorph_angleCover (σ x)).mdifferentiableAt (by simp)
  have h := mfderiv_comp x hp hσ.differentiableAt.mdifferentiableAt
  rw [show angleCover ∘ σ = angleCover from funext hpσ, mfderiv_eq_fderiv, hσ.fderiv] at h
  exact (DFunLike.congr_fun h v).symm

/-- A deck transformation `(θ, t) ↦ ((-1) ^ k (θ + 2πm), t + k)` of the angular cover has
derivative `(v_θ, v_t) ↦ ((-1) ^ k v_θ, v_t)`. -/
private theorem hasFDerivAt_deck (k m : ℤ) (x : ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ ↦ ((-1) ^ k * (y.1 + m * (2 * π)), y.2 + k))
      (((-1 : ℝ) ^ k • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  have h := (((-1 : ℝ) ^ k • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt (x := x) |>.add_const
      ((-1) ^ k * (m * (2 * π)), (k : ℝ))
  convert h using 1
  ext y <;> simp; ring

/-! ### The product metric -/

variable {n : ℕ∞} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) (hpos : ∀ θ, 0 < h θ) (heven : h.Even)
  (hhp : Periodic h (2 * π))

include heven hhp in
/-- The deck transformations preserve the product metric `h(θ) dθ² + dt²`. -/
private theorem shearedTorusMetric_zero_deck (k m : ℤ) (θ : ℝ) (v w : ℝ × ℝ) :
    shearedTorusMetric h 0 ((-1) ^ k * (θ + m * (2 * π)))
        ((((-1 : ℝ) ^ k • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) v)
        ((((-1 : ℝ) ^ k • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) w) =
      shearedTorusMetric h 0 θ v w := by
  have hθ : h ((-1) ^ k * (θ + m * (2 * π))) = h θ := by
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_one_zpow, one_mul, hhp.int_mul m θ]
    · rw [hk.neg_one_zpow, neg_one_mul, heven, hhp.int_mul m θ]
  simp only [shearedTorusMetric_apply, hθ]
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.zero_apply,
    zero_mul, sub_zero]
  have hsq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
    rw [← zpow_add₀ (by simp), Even.neg_one_zpow ⟨k, rfl⟩]
  linear_combination (h θ * v.1 * w.1) * hsq

include heven hhp in
/-- The product metric `h(θ) dθ² + dt²` on the plane is compatible with the angular cover:
tangent vectors at two points of one fibre with the same images in the Klein bottle have the same
inner products. The deck transformations act on tangent vectors by `(v_θ, v_t) ↦ (±v_θ, v_t)`,
which preserves the metric since `h` is even and `2π`-periodic. -/
private theorem shearedPlaneRiemannianMetric_compatible (x x' : ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (v' w' : TangentSpace 𝓘(ℝ, ℝ × ℝ) x')
    (hxx' : angleCover x = angleCover x')
    (hv : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x' v')
    (hw : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x w =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x' w') :
    (shearedPlaneRiemannianMetric hh contDiff_zero_fun hpos).inner x v w =
      (shearedPlaneRiemannianMetric hh contDiff_zero_fun hpos).inner x' v' w' := by
  obtain ⟨k, m, hx'⟩ := angleCover_eq_angleCover_iff.1 hxx'
  set L := ((-1 : ℝ) ^ k • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  -- The deck transformation carrying `x` to `x'` carries `v` and `w` to `v'` and `w'`.
  have hinj := (isLocalDiffeomorph_angleCover.isInvertible_mfderiv (by simp) x').injective
  have hL (u : ℝ × ℝ) (u' : TangentSpace 𝓘(ℝ, ℝ × ℝ) x')
      (hu : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x u =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x' u') : u' = L u := by
    have h := mfderiv_angleCover_of_comp_eq (hasFDerivAt_deck k m x) (angleCover_deck k m) u
    rw [← hx'] at h
    exact hinj (hu.symm.trans h.symm)
  calc (shearedPlaneRiemannianMetric hh contDiff_zero_fun hpos).inner x v w
        = shearedTorusMetric h 0 x.1 v w := shearedPlaneRiemannianMetric_inner _ _ _ x v w
    _ = shearedTorusMetric h 0 x'.1 (L v) (L w) := by
        rw [hx']
        exact (shearedTorusMetric_zero_deck heven hhp k m x.1 v w).symm
    _ = (shearedPlaneRiemannianMetric hh contDiff_zero_fun hpos).inner x' (L v) (L w) :=
        (shearedPlaneRiemannianMetric_inner _ _ _ x' (L v) (L w)).symm
    _ = (shearedPlaneRiemannianMetric hh contDiff_zero_fun hpos).inner x' v' w' := by
        rw [hL v v' hv, hL w w' hw]

/-- The angular cover is a `C^(n + 1)` local diffeomorphism, for every `n : ℕ∞`. -/
private theorem isLocalDiffeomorph_angleCover_of_le :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) ((n : ℕ∞ω) + 1) angleCover :=
  isLocalDiffeomorph_angleCover.of_le (by exact_mod_cast le_top)

/-- **The product metric on the Klein bottle.** For a `C^n` profile `h > 0` which is even and
`2π`-periodic, the metric `h(θ) dθ² + dt²` on the plane of angular coordinates `(θ, t)` is
invariant under the deck transformations of the angular cover, so it descends to a `C^n` metric
on the Klein bottle. It is a product metric for the coordinates `(θ, t)`, with no `dθ dt` term,
and it is invariant under the reflection `θ ↦ -θ`, which is what makes it well defined across the
seam `[t + 1, θ] = [t, -θ]`. -/
def productRiemannianMetric :
    ContMDiffRiemannianMetric (𝓘(ℝ).prod (𝓡 1)) n (ℝ × EuclideanSpace ℝ (Fin 1))
      (fun y : KleinBottle ↦ TangentSpace (𝓘(ℝ).prod (𝓡 1)) y) :=
  (shearedPlaneRiemannianMetric hh contDiff_zero_fun hpos).descend
    isLocalDiffeomorph_angleCover_of_le angleCover_surjective
    (shearedPlaneRiemannianMetric_compatible hh hpos heven hhp)

/-- In the angular coordinates, the product metric pairs the images of `v` and `w` at
`[t, e^{iθ}]` to `h(θ) v_θ w_θ + v_t w_t`. -/
@[simp]
theorem productRiemannianMetric_inner_mfderiv (x v w : ℝ × ℝ) :
    (productRiemannianMetric hh hpos heven hhp).inner (angleCover x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x w) =
      h x.1 * v.1 * w.1 + v.2 * w.2 := by
  have hdesc := (shearedPlaneRiemannianMetric hh contDiff_zero_fun hpos).descend_inner_mfderiv
    isLocalDiffeomorph_angleCover_of_le angleCover_surjective
    (shearedPlaneRiemannianMetric_compatible hh hpos heven hhp) x v w
  refine hdesc.trans ?_
  rw [shearedPlaneRiemannianMetric_inner, shearedTorusMetric_apply]
  simp

/-- The tangent bundle of the Klein bottle with the product metric. -/
abbrev productRiemannianBundle :
    RiemannianBundle (fun y : KleinBottle ↦ TangentSpace (𝓘(ℝ).prod (𝓡 1)) y) :=
  ⟨(productRiemannianMetric hh hpos heven hhp).toRiemannianMetric⟩

/-! ### The gradient of the height function -/

/-- The height function read on the plane of angular coordinates is `cos θ`. -/
theorem height_comp_angleCover : height ∘ angleCover = fun x : ℝ × ℝ ↦ cos x.1 :=
  funext fun x ↦ height_mkAngle x.2 x.1

/-- **The negative gradient of the height.** For the product metric `h(θ) dθ² + dt²`, the
negative gradient of `cos θ` at `[t, e^{iθ}]` is the image under the angular cover of the field
`(sin θ / h θ) ∂_θ` (`TauCeti.shearedTorusField h 0`). -/
theorem mgradient_height_angleCover (x : ℝ × ℝ) :
    letI := productRiemannianBundle hh hpos heven hhp
    mgradient (𝓘(ℝ).prod (𝓡 1)) height (angleCover x) =
      -mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x (shearedTorusField h 0 x) := by
  let := productRiemannianBundle hh hpos heven hhp
  have hsurj := (isLocalDiffeomorph_angleCover.isInvertible_mfderiv (by simp) x).surjective
  have hd := (isLocalDiffeomorph_angleCover x).mvfderiv_comp (by simp) height
  rw [height_comp_angleCover] at hd
  refine (eq_mgradient_iff.2 fun v ↦ ?_).symm
  obtain ⟨u, rfl⟩ := hsurj v
  calc _ = -(productRiemannianMetric hh hpos heven hhp).inner (angleCover x)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x (shearedTorusField h 0 x))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover x u) := by
        rw [inner_neg_left]
        exact congrArg Neg.neg
          ((productRiemannianMetric hh hpos heven hhp).inner_eq (angleCover x) _ _)
    _ = -shearedTorusMetric h 0 x.1 (shearedTorusField h 0 x) u := by
        have key (u : ℝ × ℝ) : h x.1 * (shearedTorusField h 0 x).1 * u.1 +
            (shearedTorusField h 0 x).2 * u.2 =
              shearedTorusMetric h 0 x.1 (shearedTorusField h 0 x) u := by
          simp
        exact congrArg Neg.neg
          ((productRiemannianMetric_inner_mfderiv hh hpos heven hhp x _ u).trans (key u))
    _ = fderiv ℝ (fun y : ℝ × ℝ ↦ cos y.1) x u :=
        (congrArg Neg.neg (shearedTorusMetric_shearedTorusField (hpos x.1).ne' u)).trans
          (neg_neg _)
    _ = _ := (mvfderiv_eq_fderiv_apply (fun y : ℝ × ℝ ↦ cos y.1) x u).symm.trans
          (DFunLike.congr_fun hd u)

/-- The gradient of the height vanishes exactly on the two critical circles `sin θ = 0`. -/
theorem mgradient_height_angleCover_eq_zero_iff (x : ℝ × ℝ) :
    letI := productRiemannianBundle hh hpos heven hhp
    mgradient (𝓘(ℝ).prod (𝓡 1)) height (angleCover x) = 0 ↔ sin x.1 = 0 := by
  have hinj := (isLocalDiffeomorph_angleCover.isInvertible_mfderiv (by simp) x).injective
  have key : shearedTorusField h 0 x = 0 ↔ sin x.1 = 0 := by
    rw [shearedTorusField_apply, Prod.mk_eq_zero]
    simp +contextual [(hpos x.1).ne']
  rw [mgradient_height_angleCover, neg_eq_zero]
  exact (map_eq_zero_iff _ hinj).trans key

/-! ### Trajectories -/

/-- **Trajectories descend.** The image in the Klein bottle of an integral curve of
`(sin θ / h θ) ∂_θ` on the plane is a negative gradient trajectory of the height for the product
metric. -/
theorem isMIntegralCurve_angleCover_comp_of_hasDerivAt_shearedTorusField {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h 0 (γ t)) t) :
    letI := productRiemannianBundle hh hpos heven hhp
    IsMIntegralCurve (angleCover ∘ γ) (-mgradient (𝓘(ℝ).prod (𝓡 1)) height) := by
  let := productRiemannianBundle hh hpos heven hhp
  have hγ' : IsMIntegralCurveOn γ
      (fun x : ℝ × ℝ ↦ (shearedTorusField h 0 x : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)) univ :=
    isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t _ ↦ (hγ t).hasDerivWithinAt
  rw [isMIntegralCurve_iff_isMIntegralCurveOn]
  refine hγ'.map_of_mfderiv_eq (fun t _ ↦
    (isLocalDiffeomorph_angleCover (γ t)).mdifferentiableAt (by simp)) fun t _ ↦ ?_
  rw [Pi.neg_apply, mgradient_height_angleCover, neg_neg]

/-- **The flow is complete.** For a `C¹` product metric, through every point of the Klein bottle
passes a negative gradient trajectory of the height defined for all times. -/
theorem exists_isMIntegralCurve_neg_mgradient_height (hn : 1 ≤ n) (y : KleinBottle) :
    letI := productRiemannianBundle hh hpos heven hhp
    ∃ γ : ℝ → KleinBottle, γ 0 = y ∧
      IsMIntegralCurve γ (-mgradient (𝓘(ℝ).prod (𝓡 1)) height) := by
  obtain ⟨x, rfl⟩ := angleCover_surjective y
  obtain ⟨γ, hγ0, hγ⟩ := exists_hasDerivAt_shearedTorusField (hh.of_le (by exact_mod_cast hn))
    hhp hpos continuous_const x
  exact ⟨angleCover ∘ γ, by rw [comp_apply, hγ0],
    isMIntegralCurve_angleCover_comp_of_hasDerivAt_shearedTorusField hh hpos heven hhp hγ⟩

/-- **Lifting trajectories.** For a `C¹` product metric, a negative gradient trajectory `γ` of the
height on the Klein bottle is the image of the integral curve of `(sin θ / h θ) ∂_θ` on the plane
starting at any lift of `γ 0`. -/
theorem eq_angleCover_comp_of_isMIntegralCurve (hn : 1 ≤ n) {γ : ℝ → KleinBottle}
    (hγ : letI := productRiemannianBundle hh hpos heven hhp
      IsMIntegralCurve γ (-mgradient (𝓘(ℝ).prod (𝓡 1)) height))
    {γ' : ℝ → ℝ × ℝ} (hγ' : ∀ t, HasDerivAt γ' (shearedTorusField h 0 (γ' t)) t)
    (h0 : γ 0 = angleCover (γ' 0)) : γ = angleCover ∘ γ' := by
  let := productRiemannianBundle hh hpos heven hhp
  have : IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓡 1)) 1 (ℝ × EuclideanSpace ℝ (Fin 1))
      (fun y : KleinBottle ↦ TangentSpace (𝓘(ℝ).prod (𝓡 1)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := n) (by exact_mod_cast hn)
  exact isMIntegralCurve_eq_of_contMDiff (t₀ := 0) (fun _ ↦ BoundarylessManifold.isInteriorPoint)
    (contMDiff_neg_mgradient_one (contMDiff_height.of_le (by simp))) hγ
    (isMIntegralCurve_angleCover_comp_of_hasDerivAt_shearedTorusField hh hpos heven hhp hγ') h0

/-- **Trajectories keep the base coordinate.** For a `C¹` product metric, the projection
`[t, z] ↦ [t]` of the Klein bottle to its base circle is constant along every negative gradient
trajectory of the height: trajectories have `t` constant. -/
theorem proj_eq_of_isMIntegralCurve (hn : 1 ≤ n) {γ : ℝ → KleinBottle}
    (hγ : letI := productRiemannianBundle hh hpos heven hhp
      IsMIntegralCurve γ (-mgradient (𝓘(ℝ).prod (𝓡 1)) height)) (s : ℝ) :
    SmoothMappingTorus.proj conjCircleDiffeomorph (γ s) =
      SmoothMappingTorus.proj conjCircleDiffeomorph (γ 0) := by
  obtain ⟨x, hx⟩ := angleCover_surjective (γ 0)
  obtain ⟨γ', hγ'0, hγ'⟩ := exists_hasDerivAt_shearedTorusField (hh.of_le (by exact_mod_cast hn))
    hhp hpos continuous_const x
  rw [eq_angleCover_comp_of_isMIntegralCurve hh hpos heven hhp hn hγ hγ' (by rw [hγ'0, hx])]
  simp only [comp_apply, angleCover_apply, proj_mkAngle]
  rw [snd_eq_of_hasDerivAt_shearedTorusField hγ' fun _ _ ↦ rfl]

/-- **Trajectories through the critical circles are constant.** For a `C¹` product metric, a
negative gradient trajectory of the height through a point `[t, e^{iθ}]` with `sin θ = 0`, on the
maximum circle `θ = 0` or the minimum circle `θ = π`, stays at that point. -/
theorem eq_const_of_isMIntegralCurve_of_sin_eq_zero (hn : 1 ≤ n) {γ : ℝ → KleinBottle}
    (hγ : letI := productRiemannianBundle hh hpos heven hhp
      IsMIntegralCurve γ (-mgradient (𝓘(ℝ).prod (𝓡 1)) height))
    {x : ℝ × ℝ} (hx : sin x.1 = 0) (h0 : γ 0 = angleCover x) : γ = fun _ ↦ angleCover x :=
  eq_angleCover_comp_of_isMIntegralCurve hh hpos heven hhp hn hγ (γ' := fun _ ↦ x)
    (fun t ↦ (hasDerivAt_const t x).congr_deriv <| by
      rw [shearedTorusField_apply, hx]
      simp only [zero_div, mul_zero, Prod.mk_zero_zero]) h0

/-- **The trajectories from the maximum circle to the minimum circle.** For a `C¹` product
metric, a negative gradient trajectory of the height through a point `[t, e^{iθ}]` with
`0 < θ < π` comes from `[t, 1]` on the maximum circle `C₁` and goes to `[t, -1]` on the minimum
circle `C₀`, keeping `t`: both endpoints lie over the base point `[t]` of the trajectory. -/
theorem tendsto_of_isMIntegralCurve_of_mem_Ioo_zero_pi (hn : 1 ≤ n) {γ : ℝ → KleinBottle}
    (hγ : letI := productRiemannianBundle hh hpos heven hhp
      IsMIntegralCurve γ (-mgradient (𝓘(ℝ).prod (𝓡 1)) height))
    {t θ : ℝ} (hθ : θ ∈ Ioo 0 π) (h0 : γ 0 = mkAngle t θ) :
    Tendsto γ atBot (𝓝 (criticalCircle 1 (.inl rfl) t)) ∧
      Tendsto γ atTop (𝓝 (criticalCircle (-1) (.inr rfl) t)) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast hn)
  obtain ⟨γ', hγ'0, hγ'⟩ := exists_hasDerivAt_shearedTorusField hh1 hhp hpos continuous_const (θ, t)
  rw [eq_angleCover_comp_of_isMIntegralCurve hh hpos heven hhp hn hγ hγ' (by rw [hγ'0, h0]; rfl)]
  have hmem : (γ' 0).1 ∈ Ioo 0 π := by rw [hγ'0]; exact hθ
  have h1 := tendsto_atBot_mkAngle_of_mem_Ioo_zero_pi hh1 hhp hpos hγ' hmem
  have h2 := tendsto_atTop_mkAngle_of_mem_Ioo_zero_pi hh1 hhp hpos hγ' hmem
  rw [hγ'0] at h1 h2
  exact ⟨h1, h2⟩

/-- **Every nonconstant trajectory runs over a single base point.** For a `C¹` product metric, a
negative gradient trajectory of the height through a point off the two critical circles, that is
with height strictly between `-1` and `1`, runs from `[t, 1] ∈ C₁` to `[t, -1] ∈ C₀` for some `t`,
and its base coordinate stays `[t]`. -/
theorem exists_tendsto_of_isMIntegralCurve_of_height_mem_Ioo (hn : 1 ≤ n)
    {γ : ℝ → KleinBottle}
    (hγ : letI := productRiemannianBundle hh hpos heven hhp
      IsMIntegralCurve γ (-mgradient (𝓘(ℝ).prod (𝓡 1)) height))
    (h0 : height (γ 0) ∈ Ioo (-1) 1) :
    ∃ t : ℝ, Tendsto γ atBot (𝓝 (criticalCircle 1 (.inl rfl) t)) ∧
      Tendsto γ atTop (𝓝 (criticalCircle (-1) (.inr rfl) t)) ∧
      ∀ s, SmoothMappingTorus.proj conjCircleDiffeomorph (γ s) = t := by
  obtain ⟨t, θ, hθ, ht⟩ := exists_mkAngle_eq (γ 0)
  rw [← ht, height_mkAngle] at h0
  have hθ' : θ ∈ Ioo 0 π := by
    refine ⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩
    · rintro rfl
      simp at h0
    · rintro rfl
      simp at h0
  obtain ⟨hbot, htop⟩ :=
    tendsto_of_isMIntegralCurve_of_mem_Ioo_zero_pi hh hpos heven hhp hn hγ hθ' ht.symm
  refine ⟨t, hbot, htop, fun s ↦ ?_⟩
  rw [proj_eq_of_isMIntegralCurve hh hpos heven hhp hn hγ s, ← ht, proj_mkAngle]

end KleinBottle

end TauCeti
