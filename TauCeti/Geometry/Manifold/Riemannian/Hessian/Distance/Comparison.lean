/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.Radial
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

/-!
# Lower distance-Hessian bounds from upper radial sectional curvature

On a metric normal ball centered at `p` with radial sectional curvature at most `κ`, write
`r = dist p q` and `ct_κ = curvatureCotangent κ`. At noncentral points, with `r < π / √κ`
when `κ > 0`, this file proves:

* `ct_κ(r) * ‖X‖² ≤ Hess r(X, X)` for `X` perpendicular to the distance gradient;
* `ct_κ(r) * (‖X‖² - dr(X)²) ≤ Hess r(X, X)` for every tangent vector;
* `(n - 1) * ct_κ(r) ≤ Δr`, where `n` is the manifold dimension.

These estimates control the second derivatives and Laplacian of distance for geometric
comparison arguments.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 10–12. The comparison uses the Jacobi-field pairing form of Rauch's theorem.
* Adapted from Riccardo Brasca's
  [ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/e72c7041e99bf60f2c8a6616a4dc06f43f7afd18)
  formalization.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Metric Set
open scoped ContDiff InnerProductSpace Manifold Real Topology

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p : M} {U : Set (TangentSpace I p)} {R t κ : ℝ}

private theorem curvatureTensor_radial_le
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hK : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun x ↦ dist p x) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun x ↦ dist p x) q) ≤ κ)
    {v : TangentSpace I p} (hv : ‖v‖ = 1) (ht : 0 < t) (htR : t < R)
    (X : TangentSpace I (riemannianExp I M p (t • v)))
    (hX : ⟪X, curveVelocity I (fun u : ℝ ↦ riemannianExp I M p (u • v)) t⟫_ℝ = 0) :
    let γ := fun u : ℝ ↦ riemannianExp I M p (u • v)
    ⟪(leviCivitaConnection I M).curvatureTensor (γ t) X
      (curveVelocity I γ t) (curveVelocity I γ t), X⟫_ℝ ≤ κ * ‖X‖ ^ 2 := by
  let q := riemannianExp I M p (t • v)
  have he : t • v ∈ Metric.ball 0 R := by
    simpa [mem_ball_zero_iff, norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht] using htR
  have hd : dist p q = t := by
    simpa [q, norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht] using
      h.dist_riemannianExp_eq_of_mem_ball hU he
  have hq : q ∈ Metric.ball p R := by rwa [mem_ball', hd]
  have hne : q ≠ p := by
    intro heq
    rw [heq, dist_self] at hd
    exact ht.ne' hd.symm
  have hvel := h.curveVelocity_riemannianExp_smul_eq_mgradient_dist hU hv ht htR
  dsimp only
  rw [hvel] at hX ⊢
  -- Fold the exponential endpoint into `q` so the orthogonality hypothesis matches `hc` below.
  change ⟪X, mgradient I (fun x ↦ dist p x) q⟫_ℝ = 0 at hX
  have hnorm := h.norm_mgradient_dist hU hq hne
  have hc := ((leviCivitaConnection I M).forall_sectionalCurvature_le_fixed_iff
    (isMetricCompatible_leviCivitaConnection I) q (mgradient I (fun x ↦ dist p x) q) κ).mp
    (hK q hq hne) X
  simpa only [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one,
    hX, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] using hc

/-- Upper radial sectional curvature gives the model lower distance-Hessian bound on every
transverse exponential Jacobi field. -/
private theorem curvatureCotangent_mul_norm_radialJacobi_sq_le_hessian_dist
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hK : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun x ↦ dist p x) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun x ↦ dist p x) q) ≤ κ)
    {v w : TangentSpace I p} (hv : ‖v‖ = 1) (hw : ⟪v, w⟫_ℝ = 0)
    (ht : 0 < t) (htR : t < R) (hmodel : 0 < κ → t < π / √κ) :
    let J := fun u : ℝ ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
      (u • v) (u • w)
    TauCeti.curvatureCotangent κ t * ‖J t‖ ^ 2 ≤
      hessian I (fun x ↦ dist p x) (riemannianExp I M p (t • v)) (J t) (J t) := by
  let γ := fun u : ℝ ↦ riemannianExp I M p (u • v)
  let J := fun u : ℝ ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
    (u • v) (u • w)
  let s := geodesicInterval I M p v
  have hJ : IsJacobiFieldOn I γ J s := isJacobiFieldOn_mfderiv_riemannianExp p v w
  have hJ0 : J 0 = 0 := by
    dsimp only [J]
    simp only [zero_smul]
    -- The domain's tangent space is definitionally its model space, with the same zero.
    erw [map_zero]
  have hwithinVel (u : ℝ) (hu : u ∈ s) :
      curveVelocityWithin I γ s u = curveVelocity I γ u :=
    curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds hu)
  have hball (u : ℝ) (hu : u ∈ Ioc 0 t) : u • v ∈ Metric.ball 0 R := by
    rw [mem_ball_zero_iff, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hu.1]
    exact hu.2.trans_lt htR
  have hseg : Ioc 0 t ⊆ s := fun u hu ↦
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr (h.subset_expDomain (hU (hball u hu)))
  have horth : ∀ u ∈ s, ⟪J u, curveVelocityWithin I γ s u⟫_ℝ = 0 := by
    apply (hJ.forall_inner_curveVelocityWithin_eq_zero_iff isPreconnected_geodesicInterval
      zero_mem_geodesicInterval).mpr
    constructor
    · rw [hJ0, inner_zero_left]
    · rw [alongCurveWithin_mfderiv_riemannianExp_zero,
        hwithinVel 0 zero_mem_geodesicInterval, curveVelocity_riemannianExp_smul_zero]
      -- Tangent fibers have underlying type `E`; substituting `q = p` identifies their metrics.
      have hinit (q : M) (hq : q = p) :
          ⟪(show TangentSpace I q from w), (show TangentSpace I q from v)⟫_ℝ = 0 := by
        subst q
        exact (real_inner_comm v w).trans hw
      exact hinit (γ 0) (by simp only [γ, zero_smul, riemannianExp_zero])
  have hIcc : Icc 0 t ⊆ s := by
    rw [← insert_left_Ioc ht.le]
    exact insert_subset zero_mem_geodesicInterval hseg
  have hcomp := hJ.curvatureCotangent_mul_norm_sq_le_inner_alongCurveWithin_self (a := 0) ht.le
    hIcc hJ0 (by simpa only [sub_zero] using hmodel) fun u hu ↦ by
      have hus := hseg (Ioo_subset_Ioc_self hu)
      rw [hwithinVel u hus]
      exact h.curvatureTensor_radial_le hU hK hv hu.1 (hu.2.trans htR) (J u)
        (by simpa only [hwithinVel u hus] using horth u hus)
  rw [sub_zero] at hcomp
  rw [alongCurveWithin_of_mem_nhds _ γ J
    (isOpen_geodesicInterval.mem_nhds (hseg ⟨ht, le_rfl⟩))] at hcomp
  dsimp only [γ, J] at hcomp
  rw [h.inner_alongCurve_mfderiv_riemannianExp_eq_hessian_dist_of_inner_eq_zero
    hU hv hw ht htR] at hcomp
  exact hcomp

/-- On a metric normal ball, an upper radial sectional-curvature bound gives the model lower
Hessian bound for every vector perpendicular to the distance gradient at a noncentral point,
with distance from the center less than `π / √κ` when `κ > 0`. -/
theorem curvatureCotangent_mul_norm_sq_le_hessian_dist
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hK : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun x ↦ dist p x) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun x ↦ dist p x) q) ≤ κ)
    {q : M} (hq : q ∈ Metric.ball p R) (hne : q ≠ p)
    (hmodel : 0 < κ → dist p q < π / √κ)
    (X : TangentSpace I q) (hX : ⟪mgradient I (fun x ↦ dist p x) q, X⟫_ℝ = 0) :
    TauCeti.curvatureCotangent κ (dist p q) * ‖X‖ ^ 2 ≤
      hessian I (fun x ↦ dist p x) q X X := by
  have hq' : q ∈ riemannianExp I M p '' Metric.ball 0 R := by
    rw [h.image_riemannianExp_ball hU, Metric.eball_ofReal]
    exact hq
  obtain ⟨u, hu, rfl⟩ := hq'
  have hu0 : u ≠ 0 := by
    intro hz
    exact hne (by rw [hz, riemannianExp_zero])
  have ht : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hd := h.dist_riemannianExp_eq_of_mem_ball hU hu
  have htR : ‖u‖ < R := mem_ball_zero_iff.mp hu
  let v := ‖u‖⁻¹ • u
  let a : TangentSpace I p := mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
    (riemannianExp I M p u) X
  let w : TangentSpace I p := ‖u‖⁻¹ • a
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ ht.ne']
  have huv : ‖u‖ • v = u := by
    simp only [v, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have huw : ‖u‖ • w = a := by
    simp only [w, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hi : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u a = X := by
    have hh := DFunLike.congr_fun (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog (hU hu)) X
    -- Unfold composition and the identity across the definitionally equal tangent model spaces.
    change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u
      (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
        (riemannianExp I M p u) X) = X at hh
    exact hh
  have hrad : ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u u, X⟫_ℝ = 0 := by
    rw [h.mgradient_dist_riemannianExp hU hu, real_inner_smul_left] at hX
    exact (mul_eq_zero.mp hX).resolve_left (inv_ne_zero ht.ne')
  have hua : ⟪u, a⟫_ℝ = 0 := by
    have hg := inner_mfderiv_riemannianExp_radial (I := I) (M := M) (p := p)
      (h.subset_expDomain (hU hu)) (w := a)
    rw [hi] at hg
    exact hg.symm.trans hrad
  have hw : ⟪v, w⟫_ℝ = 0 := by
    simp only [v, w, real_inner_smul_left, real_inner_smul_right, hua, mul_zero]
  have hcomp := h.curvatureCotangent_mul_norm_radialJacobi_sq_le_hessian_dist
    hU hK hv hw ht htR (fun hκ ↦ by simpa only [hd] using hmodel hκ)
  dsimp only at hcomp
  -- Rewriting the endpoint also changes its tangent fiber; `erw` unfolds its model-space type.
  erw [huv, huw, hi] at hcomp
  rwa [hd]

/-- The full lower Hessian comparison under an upper radial sectional-curvature bound,
with the radial differential term retained for every tangent vector. -/
theorem curvatureCotangent_mul_norm_sq_sub_mvfderiv_sq_le_hessian_dist
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hK : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun x ↦ dist p x) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun x ↦ dist p x) q) ≤ κ)
    {q : M} (hq : q ∈ Metric.ball p R) (hne : q ≠ p)
    (hmodel : 0 < κ → dist p q < π / √κ) (X : TangentSpace I q) :
    TauCeti.curvatureCotangent κ (dist p q) *
      (‖X‖ ^ 2 - mvfderiv I (fun x ↦ dist p x) q X ^ 2) ≤
        hessian I (fun x ↦ dist p x) q X X := by
  let G := mgradient I (fun x ↦ dist p x) q
  let c := ⟪G, X⟫_ℝ
  let Z := X - c • G
  have hGn : ‖G‖ = 1 := h.norm_mgradient_dist hU hq hne
  have hGG : ⟪G, G⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hGn, one_pow]
  have horth : ⟪G, Z⟫_ℝ = 0 := by
    simp only [Z, inner_sub_right, real_inner_smul_right, hGG, mul_one]
    exact sub_self _
  have hnorm : ‖Z‖ ^ 2 = ‖X‖ ^ 2 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Z, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm G X, real_inner_self_eq_norm_sq]
    dsimp only [c]
    simp only [norm_smul, Real.norm_eq_abs, sq_abs, hGn, mul_one]
    ring
  have hGX : hessian I (fun x ↦ dist p x) q G X = 0 := h.hessian_dist_mgradient_eq_zero hU hq X
  have hGG' : hessian I (fun x ↦ dist p x) q G G = 0 := h.hessian_dist_mgradient_eq_zero hU hq G
  have hXG : hessian I (fun x ↦ dist p x) q X G = 0 :=
    (h.hessian_dist_symm hU hq hne X G).trans hGX
  have hHess : hessian I (fun x ↦ dist p x) q Z Z =
      hessian I (fun x ↦ dist p x) q X X := by
    simp only [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient] at hGX hGG' hXG ⊢
    simp only [Z, map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hGX, hGG', hXG, mul_zero,
      sub_zero]
  have hc := h.curvatureCotangent_mul_norm_sq_le_hessian_dist hU hK hq hne hmodel Z horth
  rw [hHess, hnorm] at hc
  dsimp only [c, G] at hc
  rwa [inner_mgradient] at hc

/-- On a metric normal ball with radial sectional curvature at most `κ`, the Laplacian of the
distance from the center is at least `(n - 1) * curvatureCotangent κ r`, where `n` is the manifold
dimension and `r` is the distance from the center. The point must be noncentral, with
`r < π / √κ` when `κ > 0`. -/
theorem finrank_sub_one_mul_curvatureCotangent_le_laplaceBeltrami_dist
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hK : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun x ↦ dist p x) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun x ↦ dist p x) q) ≤ κ)
    {q : M} (hq : q ∈ Metric.ball p R) (hne : q ≠ p)
    (hmodel : 0 < κ → dist p q < π / √κ) :
    (Module.finrank ℝ E - 1 : ℝ) * TauCeti.curvatureCotangent κ (dist p q) ≤
      laplaceBeltrami I (fun x ↦ dist p x) q := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  have hdrsum : ∑ i, mvfderiv I (fun x ↦ dist p x) q (b i) ^ 2 = 1 := by
    simpa only [inner_mgradient, h.norm_mgradient_dist hU hq hne, one_pow] using
      b.sum_sq_inner_left (mgradient I (fun x ↦ dist p x) q)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
    h.curvatureCotangent_mul_norm_sq_sub_mvfderiv_sq_le_hessian_dist hU hK hq hne hmodel (b i))
  have hleft : ∑ i, TauCeti.curvatureCotangent κ (dist p q) *
      (‖b i‖ ^ 2 - mvfderiv I (fun x ↦ dist p x) q (b i) ^ 2) =
        (Module.finrank ℝ E - 1 : ℝ) * TauCeti.curvatureCotangent κ (dist p q) := by
    simp only [b.norm_eq_one, one_pow]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hdrsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [TauCeti.finrank_tangentSpace (I := I) q]
    ring
  rw [laplaceBeltrami_eq_sum_hessian I (fun x ↦ dist p x) q b, ← hleft]
  exact hsum

end TauCeti.Manifold.IsNormalDomain
