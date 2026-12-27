/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Covering.CartanHadamard
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Topology.MetricSpace.CATZero
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.SquaredComparison
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance
import TauCeti.Topology.MetricSpace.CATZero.Geodesic
import TauCeti.Topology.MetricSpace.CATZero.Midpoint

/-!
# Hadamard manifolds are CAT(0) spaces

A **Hadamard manifold** is a complete simply connected Riemannian manifold of nonpositive sectional
curvature. By the Cartan–Hadamard theorem its exponential maps are diffeomorphisms, so the squared
distance `x ↦ d(p, x)²` from a point is smooth. The Hessian comparison theorem with `κ = 0` bounds
its Hessian below by twice the metric. Along a geodesic `γ` of speed `c`, this says that
`t ↦ d(p, γ t)² - c² t²` is convex, which is the CN inequality of Bruhat and Tits. So a Hadamard
manifold is a CAT(0) space (`TauCeti.IsCATZeroSpace`), and the results on such spaces apply to it.

As in `TauCeti.Geometry.Manifold.Riemannian.Covering.CartanHadamard`, the curvature hypothesis is
an explicit argument `hK`, and the declarations are named after Cartan and Hadamard.

## Main results

In the namespace `TauCeti.Manifold`, for a Hadamard manifold:

* `cartanHadamard_isNormalDomain_univ`: every tangent space is a normal domain.
* `cartanHadamard_dist_riemannianExp`: `d(p, exp_p v) = ‖v‖`.
* `cartanHadamard_isGeodesicCurveOn_iff_isGeodesicSegment`: Riemannian geodesics on `[0, 1]` are
  the geodesic segments of the metric space.
* `cartanHadamard_contMDiff_dist_sq` and `cartanHadamard_two_mul_norm_sq_le_hessian_dist_sq`: the
  squared distance from a point is smooth, with Hessian at least twice the metric.
* `cartanHadamard_isCATZeroSpace`: the manifold is a CAT(0) space.
* `cartanHadamard_strongConvexOn_dist_sq` and `cartanHadamard_convexOn_dist`: along geodesics, the
  squared distance from a point is strongly convex, and the distance between two geodesics is
  convex.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press (1978),
  Chapter I, §13.
-/

public section

open Bundle CovariantDerivative Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-! ### The exponential map -/

/-- On a Hadamard manifold every tangent space is a normal domain: the exponential map is a
diffeomorphism from it onto the manifold. -/
theorem cartanHadamard_isNormalDomain_univ
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p : M) : IsNormalDomain I M p univ where
  isOpen := isOpen_univ
  zero_mem := mem_univ _
  starConvex := starConvex_univ _
  subset_expDomain := (expDomain_eq_univ_of_completeSpace p).ge
  injOn := (cartanHadamard_bijective hK p).injective.injOn
  isLocalDiffeomorphOn := (isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.1
    (isLocalDiffeomorph_riemannianExp_of_sectionalCurvature_nonpos hK p))

variable
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]

/-- **Distances from a point of a Hadamard manifold are lengths of tangent vectors**:
`d(p, exp_p v) = ‖v‖`. -/
theorem cartanHadamard_dist_riemannianExp
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p : M) (v : TangentSpace I p) :
    dist p (riemannianExp I M p v) = ‖v‖ :=
  (cartanHadamard_isNormalDomain_univ hK p).dist_riemannianExp_eq_of_mem_ball (subset_univ _)
    (mem_ball_zero_iff.2 (lt_add_one ‖v‖))

/-- A Riemannian geodesic of a Hadamard manifold on `[0, 1]` is a geodesic segment of the metric
space. -/
private theorem isGeodesicSegment_of_isGeodesicCurveOn
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) {γ : ℝ → M} {p q : M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1)) (h0 : γ 0 = p)
    (h1 : γ 1 = q) : IsGeodesicSegment γ p q := by
  set v := (cartanHadamardDiffeomorph hK p).symm q
  have hv : riemannianExp I M p v = q := riemannianExp_cartanHadamardDiffeomorph_symm hK p q
  have heq := cartanHadamard_eqOn_riemannianExp_smul hK hγ h0 h1
  have hd := cartanHadamard_dist_riemannianExp hK p v
  refine ⟨h0, h1, fun s hs t ht ↦ ?_⟩
  rw [heq hs, heq ht, dist_riemannianExp_smul_riemannianExp_smul hd.ge hs ht, ← hd, hv]

/-- Between two times `x` and `y` of a convex parameter set, a Riemannian geodesic of a Hadamard
manifold is a geodesic segment of the metric space, when it is reparametrized over `[0, 1]`. -/
private theorem isGeodesicSegment_comp_lineMap
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) {γ : ℝ → M} {s : Set ℝ} (hs : Convex ℝ s) (hγ : IsGeodesicCurveOn I γ s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    IsGeodesicSegment (γ ∘ AffineMap.lineMap x y) (γ x) (γ y) := by
  have hmaps := hs.mapsTo_lineMap hx hy
  have hline : ⇑(AffineMap.lineMap x y : ℝ →ᵃ[ℝ] ℝ) = fun t ↦ (y - x) * t + x :=
    funext fun t ↦ by rw [AffineMap.lineMap_apply_ring', mul_comm]
  rw [hline] at hmaps ⊢
  exact isGeodesicSegment_of_isGeodesicCurveOn hK
    (hγ.comp_affine (y - x) x (uniqueDiffOn_Icc zero_lt_one) hmaps) (by simp) (by simp)

/-- On a Hadamard manifold, the distance between two points of a geodesic is its speed times the
elapsed time. -/
private theorem dist_eq_mul_of_isGeodesicCurveOn
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) {γ : ℝ → M} {s : Set ℝ} (hs : Convex ℝ s) (hγ : IsGeodesicCurveOn I γ s)
    {r x y : ℝ} (hr : r ∈ s) (hx : x ∈ s) (hy : y ∈ s) :
    dist (γ x) (γ y) = ‖curveVelocityWithin I γ s r‖ * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, abs_sub_comm, this hy hx (le_of_not_ge hxy)]
  have h := cartanHadamard_pathELength_eq_edist_of_le hK hγ (hs.ordConnected.out hx hy) hxy
  rw [hγ.pathELength_eq hs.isPreconnected hx hy hr] at h
  rw [dist_edist, ← h, ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal (sub_nonneg.2 hxy),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]

/-! ### The squared distance from a point -/

/-- **On a Hadamard manifold the squared distance from a point is smooth.** -/
theorem cartanHadamard_contMDiff_dist_sq
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p : M) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ dist p x ^ 2) := fun q ↦
  ((cartanHadamard_isNormalDomain_univ hK p).contMDiffOn_dist_sq (subset_univ _)).contMDiffAt
    (isOpen_ball.mem_nhds (mem_ball.2 (lt_add_one (dist q p))))

/-- **Hessian comparison on a Hadamard manifold**: the Hessian of the squared distance from a point
is at least twice the metric. -/
theorem cartanHadamard_two_mul_norm_sq_le_hessian_dist_sq
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p q : M) (v : TangentSpace I q) :
    2 * ‖v‖ ^ 2 ≤ hessian I (fun x ↦ dist p x ^ 2) q v v := by
  rcases eq_or_ne q p with rfl | hne
  · rw [hessian_dist_sq_self, real_inner_self_eq_norm_sq]
  · have h := (cartanHadamard_isNormalDomain_univ hK p).min_mul_norm_sq_le_hessian_dist_sq
      (κ := 0) (R := dist q p + 1) (subset_univ _) (fun x _ _ a ↦ hK x a _)
      (mem_ball.2 (lt_add_one _)) hne (fun h ↦ (lt_irrefl _ h).elim) v
    rwa [curvatureCotangent_zero_left, mul_assoc, mul_inv_cancel₀ (dist_ne_zero.2 hne.symm),
      mul_one, min_self] at h

/-- Along a geodesic of a Hadamard manifold defined for all times, `t ↦ d(p, γ t)² - ‖γ'‖² t²` is
convex. -/
private theorem convexOn_dist_sq_sub_mul_sq
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p : M) {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) {c : ℝ}
    (hc : ∀ t, ‖curveVelocity I γ t‖ = c) :
    ConvexOn ℝ univ fun t ↦ dist p (γ t) ^ 2 - c ^ 2 * t ^ 2 := by
  have hf := (cartanHadamard_contMDiff_dist_sq hK p).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  -- The first two derivatives of the squared distance along `γ`.
  have hd (t : ℝ) : DifferentiableAt ℝ (fun t ↦ dist p (γ t) ^ 2) t :=
    ((hf.comp hγ.contMDiff).contDiff.differentiable (by norm_num)) t
  have hq (t : ℝ) : HasDerivAt (fun t : ℝ ↦ c ^ 2 * t ^ 2) (2 * c ^ 2 * t) t := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using (hasDerivAt_pow 2 t).const_mul (c ^ 2)
  have h1 : deriv (fun t ↦ dist p (γ t) ^ 2 - c ^ 2 * t ^ 2) =
      fun t ↦ deriv (fun t ↦ dist p (γ t) ^ 2) t - 2 * c ^ 2 * t :=
    funext fun t ↦ ((hd t).hasDerivAt.sub (hq t)).deriv
  have h2 (t : ℝ) : HasDerivAt (fun t ↦ deriv (fun t ↦ dist p (γ t) ^ 2) t - 2 * c ^ 2 * t)
      (hessian I (fun x ↦ dist p x ^ 2) (γ t) (curveVelocity I γ t) (curveVelocity I γ t) -
        2 * c ^ 2) t := by
    have h := hasDerivAt_deriv_comp_curve (hf (γ t)) (hγ.contMDiff t)
    rw [hγ.acceleration_eq_zero, map_zero, add_zero, Function.comp_def] at h
    simpa only [mul_one] using h.fun_sub ((hasDerivAt_id' t).const_mul (2 * c ^ 2))
  refine convexOn_univ_of_deriv2_nonneg (fun t ↦ ((hd t).sub (hq t).differentiableAt)) ?_
    fun t ↦ ?_
  · rw [h1]
    exact fun t ↦ (h2 t).differentiableAt
  · rw [Function.iterate_succ_apply', Function.iterate_one, h1, (h2 t).deriv]
    have h := cartanHadamard_two_mul_norm_sq_le_hessian_dist_sq hK p (γ t) (curveVelocity I γ t)
    rw [hc] at h
    linarith

/-! ### The CAT(0) property -/

/-- **A Hadamard manifold is a CAT(0) space.** -/
theorem cartanHadamard_isCATZeroSpace
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) : IsCATZeroSpace M := by
  refine .of_exists_dist_sq_le fun x y ↦ ?_
  obtain ⟨γ, hγ, -, rfl, rfl, hspeed⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) zero_lt_one x y
  refine ⟨γ (1 / 2), fun z ↦ ?_⟩
  have h := (convexOn_dist_sq_sub_mul_sq hK z hγ hspeed).2 (mem_univ 0) (mem_univ 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero, div_one] at h
  linarith

/-- **Riemannian geodesics are metric geodesics on a Hadamard manifold.** A curve is a Riemannian
geodesic on `[0, 1]` from `p` to `q` exactly when it is a geodesic segment from `p` to `q` in the
metric space, that is, `d(γ s, γ t) = |s - t| d(p, q)` for `s, t ∈ [0, 1]`. -/
theorem cartanHadamard_isGeodesicCurveOn_iff_isGeodesicSegment
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) {γ : ℝ → M} {p q : M} :
    IsGeodesicCurveOn I γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ↔ IsGeodesicSegment γ p q := by
  refine ⟨fun h ↦ isGeodesicSegment_of_isGeodesicCurveOn hK h.1 h.2.1 h.2.2, fun h ↦ ?_⟩
  have := cartanHadamard_isCATZeroSpace hK
  obtain ⟨γ', hγ', h0, h1, -⟩ := cartanHadamard_exists_geodesic_unique hK p q
  exact ⟨hγ'.congr (h.eqOn_of_isCATZeroSpace
    (isGeodesicSegment_of_isGeodesicCurveOn hK hγ' h0 h1)), h.source, h.target⟩

/-- **The squared distance from a point of a Hadamard manifold is strongly convex along
geodesics**: for a geodesic `γ` of speed `c` on a convex set `s` of parameters, the function
`t ↦ d(z, γ t)²` is `2 c²`-strongly convex, so strictly convex unless `γ` is constant
(`StrongConvexOn.strictConvexOn`). -/
theorem cartanHadamard_strongConvexOn_dist_sq
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) {γ : ℝ → M} {s : Set ℝ} (hs : Convex ℝ s) (hγ : IsGeodesicCurveOn I γ s)
    {c : ℝ} (hc : ∀ t ∈ s, ‖curveVelocityWithin I γ s t‖ = c) (z : M) :
    StrongConvexOn s (2 * c ^ 2) fun t ↦ dist z (γ t) ^ 2 := by
  have := cartanHadamard_isCATZeroSpace hK
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  -- Read from `x` to `y`, the geodesic is a geodesic segment on `[0, 1]` of length `c |x - y|`.
  have h := (isGeodesicSegment_comp_lineMap hK hs hγ hx hy).dist_sq_le z ⟨hb, by linarith⟩
  rw [dist_eq_mul_of_isGeodesicCurveOn hK hs hγ hx hx hy, hc x hx] at h
  simp only [Function.comp_apply, AffineMap.lineMap_apply_module, smul_eq_mul] at h
  simp only [smul_eq_mul, Real.norm_eq_abs]
  linarith

/-- Strong convexity of the squared distance along a geodesic `γ` of a Hadamard manifold on
`[0, 1]`, in terms of its endpoints: `t ↦ d(z, γ t)²` is `2 d(γ 0, γ 1)²`-strongly convex. -/
theorem cartanHadamard_strongConvexOn_dist_sq_Icc
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1)) (z : M) :
    StrongConvexOn (Icc 0 1) (2 * dist (γ 0) (γ 1) ^ 2) fun t ↦ dist z (γ t) ^ 2 :=
  cartanHadamard_strongConvexOn_dist_sq hK (convex_Icc 0 1) hγ (fun t ht ↦ by
    simp [dist_eq_mul_of_isGeodesicCurveOn hK (convex_Icc 0 1) hγ ht
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)]) z

/-- **The distance between two geodesics of a Hadamard manifold is convex.** Each geodesic is
parametrized proportionally to arclength, with its own speed. -/
theorem cartanHadamard_convexOn_dist
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) {γ σ : ℝ → M} {s : Set ℝ} (hs : Convex ℝ s) (hγ : IsGeodesicCurveOn I γ s)
    (hσ : IsGeodesicCurveOn I σ s) : ConvexOn ℝ s fun t ↦ dist (γ t) (σ t) := by
  have := cartanHadamard_isCATZeroSpace hK
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  -- Read from `x` to `y`, both geodesics are geodesic segments on `[0, 1]`.
  have h := (isGeodesicSegment_comp_lineMap hK hs hγ hx hy).dist_le_of_isCATZeroSpace
    (isGeodesicSegment_comp_lineMap hK hs hσ hx hy) (t := b) ⟨hb, by linarith⟩
  simpa only [Function.comp_apply, AffineMap.lineMap_apply_module, smul_eq_mul] using h

end TauCeti.Manifold

end
