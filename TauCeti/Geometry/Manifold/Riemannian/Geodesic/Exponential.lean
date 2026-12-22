/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen, Riccardo Brasca
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Flow.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# The Riemannian exponential map

For a point `p` of a finite-dimensional Riemannian manifold `M`, the exponential map sends
a tangent vector `v ∈ T_p M` to the value of `maximalGeodesic I M p v` at time `1`. Its natural
domain consists of the velocities admitting a geodesic witness from `p` on an open interval
containing `0` and `1`.

Defining the map and its domain only requires a `C²` manifold with a `C¹` metric. The domain
contains `0` and is star-shaped there. At this regularity the map sends the zero vector and all
vectors outside its domain to `p`, even with boundary or without Hausdorffness.

On a Hausdorff `C³` manifold with `C²` metric, homogeneity identifies `exp_p (t • v)` with
the maximal geodesic for every `t`, even at a boundary point. On a boundaryless model the
domain is open in the tangent bundle, the exponential map is jointly C¹, and a time `t` lies in
the maximal interval of `v` exactly when `t • v` lies in the domain. Its differential on the fibre
at zero is the identity of `T_p M`, using `NormedSpace.fromTangentSpace` to identify the tangent
space at zero with the fibre itself. The inverse function theorem gives a local C¹
diffeomorphism on open sets with injective differential. With smooth data the exponential is
smooth on its natural domain and is a smooth local diffeomorphism at zero.

For a `C²` manifold with a `C¹` metric, the domain is all of `T_p M` exactly when each initial
velocity at `p` admits geodesic witnesses covering every time. This condition does not require
a single all-time trajectory or uniqueness. In the boundaryless Hausdorff `C³`/`C²` setting
the chosen maximal geodesic then solves the geodesic equation on the whole real line.

## Main definitions and results

* `TauCeti.Manifold.expDomain`: the natural domain of the exponential map at `p`.
* `TauCeti.Manifold.riemannianExp`: the exponential map at `p`.
* `TauCeti.Manifold.riemannianExp_zero` and `TauCeti.Bundle.riemannianExp_fiberwise_zeroSection`:
  the exponential sends zero to the base point, also after a fibrewise linear map.
* `TauCeti.Manifold.IsGeodesicallyCompleteAt`: for each velocity at `p`, geodesic witnesses
  cover all times.
* `TauCeti.Manifold.IsGeodesicallyCompleteAt.geodesicInterval_eq_univ`: at such a point every
  maximal geodesic interval is the whole real line.
* `TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain`: the maximal interval of `v` is
  the set of times `t` with `t • v` in the domain.
* `TauCeti.Manifold.riemannianExp_smul`,
  `TauCeti.Manifold.isGeodesicCurveOnFrom_riemannianExp_smul_of_zero_mem`,
  `TauCeti.Manifold.isGeodesicCurveOnFrom_riemannianExp_smul`, and
  `TauCeti.Manifold.isGeodesicCurveOn_riemannianExp_smul_Icc`: `exp_p (t • v)` is the maximal
  geodesic at time `t`, on and off its natural interval (where both sides take the junk value), and
  therefore satisfies the geodesic equation on `geodesicInterval` and its closed subintervals.
* `TauCeti.Manifold.mem_expDomain_of_norm_le_dist`: a vector with `‖v‖ ≤ dist p (exp_p v)` lies
  in the domain, since off it `exp_p v` is the junk value `p`.
* `TauCeti.Manifold.starConvex_expDomain`: the domain is star-shaped at `0`.
* `TauCeti.Manifold.mem_expDomain_of_injective_mfderiv_riemannianExp`: an injective differential
  forces membership in the natural domain.
* `TauCeti.Manifold.subset_expDomain_of_injective_mfderiv_riemannianExp`: a set
  on which the exponential differential is injective lies in its natural domain.
* `TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle_of_le` and
  `TauCeti.Manifold.contMDiffOn_riemannianExp_of_le`: joint and fibrewise Cⁿ dependence with a
  C^(n+2) atlas and C^(n+1) metric for any positive finite order or smooth order.
* `TauCeti.Manifold.contMDiffOn_one_riemannianExp_tangentBundle`,
  `TauCeti.Manifold.contMDiffOn_one_riemannianExp` and
  `TauCeti.Manifold.contMDiffAt_one_riemannianExp`: joint and fibrewise C¹ dependence with a
  C³ atlas and C² metric.
* `TauCeti.Manifold.isOpen_setOfPred_mem_expDomain` and
  `TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle`: on the tangent bundle, the domain of
  the exponential map is open and the exponential map is smooth there.
* `TauCeti.Manifold.isOpen_setOfPred_smul_mem_expDomain` gives an open domain for a scaled
  continuous tangent field. The results `TauCeti.Manifold.eventually_forall_smul_mem_expDomain`
  and `IsCompact.eventually_forall_unitInterval_smul_mem_expDomain` give uniform control on a
  compact set of parameters, including all rescalings by factors in `[0, 1]`.
* `IsCompact.isCompact_riemannianExp_image_tangentDisc`: closed tangent discs of uniform
  radius over a compact base have compact exponential image when they lie in the domain.
* `TauCeti.Manifold.isCompact_riemannianExp_image_closedBall`: a closed tangent ball in the
  exponential domain has compact exponential image.
* `TauCeti.Manifold.isCompact_riemannianExp_image_sphere`: a tangent sphere in the exponential
  domain has compact exponential image.
* `TauCeti.Manifold.isOpen_expDomain`: the natural domain is open.
* `TauCeti.Manifold.contMDiffOn_riemannianExp`: the exponential map is smooth on its domain.
* `TauCeti.Manifold.curveVelocity_riemannianExp_add_smul` and
  `TauCeti.Manifold.curveVelocity_riemannianExp_smul`: velocities of affine and radial curves
  through the exponential map.
* `TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero`: the radial curve `s ↦ exp_p (s • v)`
  leaves `p` with velocity `v`.
* `TauCeti.Manifold.hasDerivAt_comp_riemannianExp_smul` and
  `TauCeti.Manifold.eventually_differentiableAt_comp_riemannianExp_smul`: the chain rule along
  a radial exponential curve at zero and differentiability near zero for a `C¹` function.
* `TauCeti.Manifold.mfderiv_riemannianExp_zero`: the differential of the exponential map at `0`
  is the identity.
* `TauCeti.Manifold.exists_pos_maximalGeodesic_eq_iff_of_not_sameRay`: radial geodesics in
  directions on no common ray meet for small nonnegative parameters only at zero parameters.
* `TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_zero`: the exponential map is a local
  diffeomorphism at `0`.
* `TauCeti.Manifold.isLocalDiffeomorphOn_riemannianExp` and
  `IsOpen.isLocalHomeomorph_riemannianExp`: injectivity of the differential gives a local
  diffeomorphism at every point of a set, and a local homeomorphism on an open set.
* `TauCeti.Manifold.isGeodesicCurveOn_riemannianExp_smul`: the geodesic equation on witness
  intervals also applies on manifolds with boundary.
* `TauCeti.Manifold.curveVelocityWithin_riemannianExp_smul_zero`: the initial radial velocity
  on any set with unique derivatives at zero.
* `UniqueDiffWithinAt.eq_of_eqOn_riemannianExp_smul`: agreement of radial curves on
  a set with unique derivatives at zero determines their initial vectors.
* `TauCeti.Manifold.continuousAt_norm_angular_riemannianExp_zero`: continuity at zero of
  the norm of the exponential differential applied to a fixed tangent vector.
* `TauCeti.Manifold.radialVariation_eq_maximalGeodesic`,
  `TauCeti.Manifold.contMDiffAt_radialVariation` and
  `TauCeti.Manifold.eventually_acceleration_radialVariation_eq_zero`: the radial variation
  `exp_p (t • (v + u • w))` is a smooth family of geodesics.
* `TauCeti.Manifold.variationField_radialVariation`: the variation field of the radial variation
  is `t ↦ d(exp_p)_{t v}(t w)`.
* `TauCeti.Manifold.neg_mfderiv_riemannianExp_radial_mem_expDomain` and
  `TauCeti.Manifold.riemannianExp_neg_mfderiv_riemannianExp_radial`: reversing a radial geodesic at
  `exp_p v` lands in the domain of `exp_{exp_p v}` and returns to `p`.
* `TauCeti.Manifold.expDomain_eq_univ_iff`: the exponential domain is all of `T_p M` exactly
  when `M` is geodesically complete at `p`.

The radial differentiation lemmas `TauCeti.Manifold.hasDerivAt_comp_riemannianExp_smul` and
`TauCeti.Manifold.eventually_differentiableAt_comp_riemannianExp_smul` generalize results
of Otis Chodosh from `TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §2, Prop. 2.9.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 5, Prop. 5.19.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### The domain and the map -/

section Definition

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The exponential map at `p` evaluates the chosen curve `maximalGeodesic` at time `1`. -/
def riemannianExp (p : M) (v : TangentSpace I p) : M :=
  maximalGeodesic I M p v 1

/-- The exponential map evaluates `maximalGeodesic` at time `1`. -/
theorem riemannianExp_def (p : M) (v : TangentSpace I p) :
    riemannianExp I M p v = maximalGeodesic I M p v 1 := by
  rfl

/-- The exponential maps at equal base points agree on equal vectors. Both tangent spaces are the
model space, so the vectors are compared there. -/
theorem riemannianExp_congr {q p : M} (h : q = p) {w : TangentSpace I q}
    {v : TangentSpace I p} (hw : (w : E) = v) :
    riemannianExp I M q w = riemannianExp I M p v := by
  subst h hw
  rfl

variable (I M) in
/-- The natural domain of the Riemannian exponential map at `p` consists of velocities whose
geodesic witness intervals cover time `1`. -/
def expDomain (p : M) : Set (TangentSpace I p) :=
  {v | (1 : ℝ) ∈ geodesicInterval I M p v}

/-- A tangent vector lies in the domain of the exponential map exactly when its maximal geodesic
interval contains `1`. -/
@[simp] theorem mem_expDomain_iff {p : M} {v : TangentSpace I p} :
    v ∈ expDomain I M p ↔ (1 : ℝ) ∈ geodesicInterval I M p v :=
  Iff.rfl

/-- The zero vector lies in the domain of the exponential map. -/
theorem zero_mem_expDomain (p : M) : (0 : TangentSpace I p) ∈ expDomain I M p := by
  simp only [mem_expDomain_iff, geodesicInterval_zero, mem_univ]

/-- The domain of the exponential map is star-shaped at the zero vector. -/
theorem starConvex_expDomain (p : M) : StarConvex ℝ (0 : TangentSpace I p) (expDomain I M p) := by
  refine starConvex_zero_iff.2 fun v hv b hb hb₁ ↦ ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [zero_smul]
    exact zero_mem_expDomain p
  · rw [mem_expDomain_iff, mem_geodesicInterval_smul_iff hb0, mul_one]
    have hv1 := mem_expDomain_iff.1 hv
    exact ordConnected_geodesicInterval.out (zero_mem_geodesicInterval_of_mem hv1) hv1
      ⟨hb, hb₁⟩

/-- The exponential map sends the zero vector to the base point. -/
@[simp] theorem riemannianExp_zero (p : M) :
    riemannianExp I M p 0 = p := by
  rw [riemannianExp_def, maximalGeodesic_zero_velocity]

/-- The radial curve through a tangent vector starts at the base point. -/
theorem riemannianExp_zero_smul (p : M) (v : TangentSpace I p) :
    riemannianExp I M p ((0 : ℝ) • v) = p := by
  rw [zero_smul, riemannianExp_zero]

variable {B F : Type*} {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] in
/-- For a map `b` from any base type and fibrewise continuous linear maps `L` into the tangent
spaces over `b`, exponentiating the images of the zero section recovers `b`. -/
theorem _root_.TauCeti.Bundle.riemannianExp_fiberwise_zeroSection {b : B → M}
    (L : ∀ x, V x →L[ℝ] TangentSpace I (b x)) (x : B) :
    riemannianExp I M (b (zeroSection F V x).proj)
      (L (zeroSection F V x).proj (zeroSection F V x).snd) = b x := by
  rw [zeroSection_snd, map_zero, riemannianExp_zero, zeroSection_proj]

/-- Outside its natural domain, the exponential map takes its junk value `p`. -/
@[simp] theorem riemannianExp_of_notMem_expDomain {p : M} {v : TangentSpace I p}
    (hv : v ∉ expDomain I M p) : riemannianExp I M p v = p :=
  maximalGeodesic_eq_of_not_mem (mt mem_expDomain_iff.2 hv)

section Metric

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A tangent vector `v` with `‖v‖ ≤ dist p (exp_p v)` lies in the domain of `exp_p`: off the
domain `exp_p v` is the junk value `p`, which forces `v = 0`. -/
theorem mem_expDomain_of_norm_le_dist {p : M} {v : TangentSpace I p}
    (hmin : ‖v‖ ≤ dist p (riemannianExp I M p v)) : v ∈ expDomain I M p := by
  by_contra hv
  rw [riemannianExp_of_notMem_expDomain hv, dist_self, norm_le_zero_iff] at hmin
  exact hv (hmin ▸ zero_mem_expDomain p)

end Metric

end Definition

section InitialData

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-! ### Homogeneity -/

variable [I.Boundaryless] in
/-- **The domain of the exponential map along a ray.**  A time `t` lies in the maximal geodesic
interval of `v` exactly when `t • v` lies in the domain of the exponential map. -/
theorem mem_geodesicInterval_iff_smul_mem_expDomain {p : M} {v : TangentSpace I p} {t : ℝ} :
    t ∈ geodesicInterval I M p v ↔ t • v ∈ expDomain I M p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [mem_expDomain_iff, mem_geodesicInterval_smul_iff ht, mul_one]

variable [I.Boundaryless] in
/-- The geodesic interval of `v` is the preimage of the domain of the exponential map under
`t ↦ t • v`. -/
theorem geodesicInterval_eq_preimage_expDomain (p : M) (v : TangentSpace I p) :
    geodesicInterval I M p v = (fun t : ℝ ↦ t • v) ⁻¹' expDomain I M p := by
  ext t
  exact mem_geodesicInterval_iff_smul_mem_expDomain

/-! ### Radial curves on witness intervals -/

/-- The exponential of the rescaled velocity is the maximal geodesic at the rescaling time.
This holds even on a manifold with boundary, where zero need not lie in the interval. -/
theorem riemannianExp_smul [T2Space M] (p : M) (v : TangentSpace I p) (t : ℝ) :
    riemannianExp I M p (t • v) = maximalGeodesic I M p v t := by
  rw [riemannianExp_def, maximalGeodesic_smul, mul_one]

/-- The radial exponential is a geodesic on the full open set covered by witnesses.
This set can be empty when the initial point lies on the boundary. -/
theorem isGeodesicCurveOn_riemannianExp_smul [T2Space M] (p : M) (v : TangentSpace I p) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (geodesicInterval I M p v) :=
  (isGeodesicCurveOn_maximalGeodesic p v).congr fun _ _ ↦ riemannianExp_smul _ _ _

/-- The radial exponential solves the geodesic equation near time zero, even with boundary.
When there is no two-sided solution with the prescribed velocity, the curve is constant. -/
theorem exists_isOpen_isGeodesicCurveOn_riemannianExp_smul [T2Space M]
    (p : M) (v : TangentSpace I p) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧
      IsGeodesicCurveOn I (fun t : ℝ ↦ riemannianExp I M p (t • v)) U := by
  by_cases h : 0 ∈ geodesicInterval I M p v
  · exact ⟨_, isOpen_geodesicInterval, h, isGeodesicCurveOn_riemannianExp_smul p v⟩
  refine ⟨univ, isOpen_univ, mem_univ _, (isGeodesicCurveOn_const uniqueDiffOn_univ p).congr ?_⟩
  intro t _
  exact (riemannianExp_smul p v t).trans
    (maximalGeodesic_eq_of_not_mem (mt zero_mem_geodesicInterval_of_mem h))

/-- If the maximal interval contains zero, the radial exponential curve has the prescribed
initial data, even on a manifold with boundary. -/
theorem isGeodesicCurveOnFrom_riemannianExp_smul_of_zero_mem [T2Space M] {p : M}
    {v : TangentSpace I p} (h0 : 0 ∈ geodesicInterval I M p v) :
    IsGeodesicCurveOnFrom I (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (geodesicInterval I M p v) p v :=
  (isGeodesicCurveOnFrom_maximalGeodesic_of_zero_mem h0).congr fun _ _ ↦ riemannianExp_smul _ _ _

/-- The radial exponential curve `t ↦ exp_p (t • v)` is a geodesic on every nondegenerate closed
interval `[a, b]` whose endpoints lie in the maximal geodesic interval. -/
theorem isGeodesicCurveOn_riemannianExp_smul_Icc [T2Space M]
    {p : M} {v : TangentSpace I p} {a b : ℝ} (hab : a < b)
    (ha : a ∈ geodesicInterval I M p v) (hb : b ∈ geodesicInterval I M p v) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc a b) :=
  (isGeodesicCurveOn_riemannianExp_smul p v).mono (uniqueDiffOn_Icc hab)
    (ordConnected_geodesicInterval.out ha hb)

/-- A geodesic is the radial geodesic from any parameter `τ` to any parameter `t` whose
whole connecting segment lies in the interior of its domain. -/
theorem IsGeodesicCurveOn.eq_riemannianExp_sub_smul [T2Space M] {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsGeodesicCurveOn I γ s) {τ t : ℝ} (hsub : uIcc τ t ⊆ interior s) :
    γ t = riemannianExp I M (γ τ) ((t - τ) • curveVelocity I γ τ) := by
  obtain ⟨c, d, hcd, hs⟩ := isOpen_interior.exists_Ioo_subset_of_uIcc_subset hsub
  have h := hγ.mono (uniqueDiffOn_Ioo c d) (hs.trans interior_subset)
  rw [riemannianExp_smul, h.maximalGeodesic_sub_eq (hcd left_mem_uIcc) (hcd right_mem_uIcc)]

/-- An all-time geodesic is the radial geodesic from any of its points. -/
theorem IsGeodesicCurve.eq_riemannianExp_sub_smul [T2Space M] {γ : ℝ → M}
    (hγ : IsGeodesicCurve I γ) (τ t : ℝ) :
    γ t = riemannianExp I M (γ τ) ((t - τ) • curveVelocity I γ τ) :=
  (isGeodesicCurveOn_univ.mpr hγ).eq_riemannianExp_sub_smul (by simp)

end InitialData

/-! ### Recovering membership in the exponential domain from injectivity -/

section Injectivity

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- An injective differential of the totalized exponential map forces the vector to belong
to its natural domain. -/
theorem mem_expDomain_of_injective_mfderiv_riemannianExp {p : M} {v : TangentSpace I p}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    v ∈ expDomain I M p := by
  by_contra hv
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
  have hconst : EqOn γ (fun _ ↦ p) (Ici 1) := by
    intro t ht
    apply riemannianExp_of_notMem_expDomain
    intro htv
    have h := (starConvex_expDomain (I := I) p).smul_mem htv
      (inv_nonneg.mpr (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
    exact hv (by simpa only [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le ht).ne',
      one_smul] using h)
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hdiff : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
      ((fun t : ℝ ↦ t • v) 1) := by
    simpa only [one_smul] using mdifferentiableAt_of_mfderiv_injective hinj
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 1 :=
    hdiff.comp 1 hsmul.differentiableAt.mdifferentiableAt
  have hzero : curveVelocityWithin I γ (Ici 1) 1 = 0 := by
    rw [curveVelocityWithin_apply, mfderivWithin_congr_of_mem hconst (mem_Ici.mpr le_rfl)]
    simp only [mfderivWithin_const, ContinuousLinearMap.comp_zero]
    rfl
  have hfull : curveVelocity I γ 1 = 0 := by
    rw [← curveVelocityWithin_univ, ← curveVelocityWithin_subset (subset_univ (Ici 1))
      (uniqueDiffWithinAt_Ici 1) hγ.mdifferentiableWithinAt]
    exact hzero
  have hdv : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v = 0 := by
    have hvel := (hdiff.curveVelocity_comp_mfderiv hsmul).symm.trans hfull
    exact (congrArg (fun z : TangentSpace I p ↦
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z v : E))
        (one_smul ℝ v)).symm.trans hvel
  have hvzero : v = 0 := hinj (hdv.trans (map_zero _).symm)
  exact hv (hvzero ▸ zero_mem_expDomain p)

/-- Every set on which the exponential has injective differential lies in its domain. -/
theorem subset_expDomain_of_injective_mfderiv_riemannianExp {p : M} {U : Set (TangentSpace I p)}
    (hinj : ∀ v ∈ U,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    U ⊆ expDomain I M p :=
  fun v hv ↦ mem_expDomain_of_injective_mfderiv_riemannianExp (hinj v hv)

/-- A set containing zero on which the exponential is injective lies in its domain.
Any vector outside the domain would have the same exponential image as zero. -/
theorem _root_.Set.InjOn.subset_expDomain {p : M} {U : Set (TangentSpace I p)}
    (hinj : InjOn (riemannianExp I M p) U) (h0 : 0 ∈ U) : U ⊆ expDomain I M p := by
  intro v hv
  by_contra h
  exact h ((hinj hv h0 (by rw [riemannianExp_of_notMem_expDomain h, riemannianExp_zero])) ▸
    zero_mem_expDomain p)

end Injectivity

section Boundaryless

variable [I.Boundaryless]

section

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] {n : ℕ∞} {m k : ℕ∞ω} [IsManifold I m M]
  [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]

/-- Evaluating the Cⁿ geodesic flow at time one gives joint Cⁿ dependence of the exponential. -/
theorem contMDiffOn_riemannianExp_tangentBundle_of_le
    (hn : 1 ≤ n) (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) :
    ContMDiffOn I.tangent I n (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      {z | z.snd ∈ expDomain I M z.proj} :=
  ((contMDiffOn_maximalGeodesic_of_le hn hm hk).comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun _ hz ↦ mem_expDomain_iff.1 hz).congr
      fun z _ ↦ riemannianExp_def z.proj z.snd

/-- Restriction to a tangent fibre preserves Cⁿ regularity of the exponential. -/
theorem contMDiffOn_riemannianExp_of_le
    (hn : 1 ≤ n) (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) (p : M) :
    ContMDiffOn 𝓘(ℝ, TangentSpace I p) I n (riemannianExp I M p) (expDomain I M p) := by
  have hinitial : ContMDiff 𝓘(ℝ, TangentSpace I p) I.tangent n
      (fun v : TangentSpace I p ↦ TotalSpace.mk' E p v) :=
    contMDiff_totalSpaceMk (IB := I) (E := TangentSpace I) (F := E) (n := n) p
  exact (contMDiffOn_riemannianExp_tangentBundle_of_le hn hm hk).comp hinitial.contMDiffOn
    fun _ hv ↦ hv

end

section

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- The radial curve `s ↦ exp_p (s • v)` leaves `p` with velocity `v`. -/
@[simp] theorem curveVelocity_riemannianExp_smul_zero [T2Space M] (p : M) (v : TangentSpace I p) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) 0 = v := by
  rw [funext (riemannianExp_smul p v), curveVelocity_maximalGeodesic_zero]

/-- The radial exponential curve `t ↦ exp_p (t • v)` is a geodesic from `p` with initial velocity
`v` on its maximal geodesic interval. -/
theorem isGeodesicCurveOnFrom_riemannianExp_smul [T2Space M] (p : M) (v : TangentSpace I p) :
    IsGeodesicCurveOnFrom I (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (geodesicInterval I M p v) p v :=
  isGeodesicCurveOnFrom_riemannianExp_smul_of_zero_mem zero_mem_geodesicInterval

/-- The initial velocity of a radial exponential curve can be read on any parameter set
with unique derivatives at zero, even when the set omits zero. -/
@[simp]
theorem curveVelocityWithin_riemannianExp_smul_zero [T2Space M] (p : M) (v : TangentSpace I p)
    {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s 0) :
    curveVelocityWithin I (fun t : ℝ ↦ riemannianExp I M p (t • v)) s 0 = v :=
  curveVelocityWithin_eq_of_hasMFDerivWithinAt
    ((isGeodesicCurveOnFrom_riemannianExp_smul p v).hasMFDerivAt_zero
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).hasMFDerivWithinAt hs

/-- Radial exponential curves that agree on a set with unique derivatives at zero have equal
initial vectors. The set need not contain zero, where the curves have the same base point. -/
theorem _root_.UniqueDiffWithinAt.eq_of_eqOn_riemannianExp_smul [T2Space M]
    {p : M} {v w : TangentSpace I p} {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s 0)
    (h : EqOn (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (fun t : ℝ ↦ riemannianExp I M p (t • w)) s) : v = w := by
  refine (curveVelocityWithin_riemannianExp_smul_zero p v hs).symm.trans
    (Eq.trans ?_ (curveVelocityWithin_riemannianExp_smul_zero p w hs))
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply]
  exact DFunLike.congr_fun
    (mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := I) h (x := 0) (by simp)) 1

section

variable [T2Space M] {x : M} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}

/-- The directional derivative of a normed-space-valued function along the radial exponential
curve at the base point is its differential applied to the initial velocity. -/
theorem hasDerivAt_comp_riemannianExp_smul (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (v : TangentSpace I x) :
    HasDerivAt (fun s : ℝ ↦ f (riemannianExp I M x (s • v))) (mvfderiv I f x v) 0 := by
  have hf' : MDifferentiableAt I 𝓘(ℝ, F) f (riemannianExp I M x ((0 : ℝ) • v)) := by
    rwa [riemannianExp_zero_smul]
  have h := hasDerivAt_comp_curve (γ := fun s : ℝ ↦ riemannianExp I M x (s • v)) (t := 0) hf'
    ((isGeodesicCurveOnFrom_riemannianExp_smul x v).hasMFDerivAt_zero
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval))
  rw [riemannianExp_zero_smul] at h
  exact h

omit [I.Boundaryless] in
/-- A `C¹` function composed with a radial exponential curve is differentiable for parameters
near zero. -/
theorem eventually_differentiableAt_comp_riemannianExp_smul
    (hf : ContMDiffAt I 𝓘(ℝ, F) 1 f x) (v : TangentSpace I x) :
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t ↦ f (riemannianExp I M x (t • v))) s := by
  obtain ⟨_, ho, h0, h⟩ := exists_isOpen_isGeodesicCurveOn_riemannianExp_smul x v
  have hc := h.contMDiffOn.contMDiffAt (ho.mem_nhds h0)
  have hfc : ContMDiffAt I 𝓘(ℝ, F) 1 f (riemannianExp I M x ((0 : ℝ) • v)) := by
    rwa [riemannianExp_zero_smul]
  have h := contMDiffAt_iff_contDiffAt.mp (hfc.comp 0 (hc.of_le (by norm_num)))
  exact h.eventually_differentiableAt le_rfl

end

/-! ### Regularity -/

/-- Each tangent space is a charted space over itself (via the identity chart), so that
smoothness of maps out of a tangent space can be stated in the manifold API. -/
local instance tangentSpaceChartedSpace (p : M) :
    ChartedSpace (TangentSpace I p) (TangentSpace I p) :=
  chartedSpaceSelf (TangentSpace I p)

/-- **The domain of the exponential map in the tangent bundle is open**: the tangent vectors
`z ∈ T_x M` lying in the natural domain of `exp_x` form an open subset of `TM`. -/
theorem isOpen_setOfPred_mem_expDomain [T2Space M] :
    IsOpen {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} := by
  simp only [mem_expDomain_iff]
  exact isOpen_setOfPred_mem_geodesicInterval.preimage (continuous_id.prodMk continuous_const)

section ScaledFields

variable {X : Type*} [TopologicalSpace X] (γ : X → M) (V : ∀ t, TangentSpace I (γ t))

variable [T2Space M]

/-- Over an open parameter set `S` on which the lift of `V` is continuous, the pairs
`(s, t)` with `t ∈ S` and `s • V t` in the exponential domain at `γ t` form an open set. -/
theorem isOpen_setOfPred_smul_mem_expDomain {S : Set X} (hS : IsOpen S)
    (hV : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V t)) S) :
    IsOpen {z : ℝ × X | z.2 ∈ S ∧ z.1 • V z.2 ∈ expDomain I M (γ z.2)} :=
  (continuousOn_fst.smul_totalSpace (hV.comp continuousOn_snd (mapsTo_preimage _ _)))
    |>.isOpen_inter_preimage (hS.preimage continuous_snd) isOpen_setOfPred_mem_expDomain

/-- Compactness gives a common variation interval on which all scaled field values lie in
the domain of the exponential map. -/
theorem eventually_forall_smul_mem_expDomain {K : Set X} (hK : IsCompact K)
    (hV : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V t)) K) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, s • V t ∈ expDomain I M (γ t) :=
  hK.eventually_forall_mem_of_continuousWithinAt
    (F := fun s t ↦ TotalSpace.mk' E (γ t) (s • V t)) (s := K) (Subset.refl K)
    isOpen_setOfPred_mem_expDomain
    (fun _ ht ↦ (continuousOn_fst.smul_totalSpace
      (hV.comp continuousOn_snd (mapsTo_preimage _ _)) _ ht).mono fun _ hz ↦ hz.2)
    fun _ _ ↦ by simp

/-- Uniform domain control near `s = 0` for rescaling by a factor `u ∈ [0, 1]`. -/
theorem _root_.IsCompact.eventually_forall_unitInterval_smul_mem_expDomain {γ : X → M}
    {V : ∀ t, TangentSpace I (γ t)} {K : Set X} (hK : IsCompact K)
    (hV : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V t)) K) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ K,
      (u * s) • V t ∈ expDomain I M (γ t) := by
  filter_upwards [eventually_forall_smul_mem_expDomain γ V hK hV] with s hs u hu t ht
  rw [← smul_smul]
  exact (starConvex_expDomain (I := I) (γ t)).smul_mem (hs t ht) hu.1 hu.2

end ScaledFields

/-- Joint first-order regularity of the exponential in the base point and velocity. -/
theorem contMDiffOn_one_riemannianExp_tangentBundle [T2Space M] :
    ContMDiffOn I.tangent I 1 (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      {z | z.snd ∈ expDomain I M z.proj} :=
  contMDiffOn_riemannianExp_tangentBundle_of_le
    (n := 1) (m := 3) (k := 2) le_rfl (by norm_num) (by norm_num)

/-- The exponential of a C² metric on a C³ manifold is C¹ on each fibre domain. -/
theorem contMDiffOn_one_riemannianExp [T2Space M] (p : M) :
    ContMDiffOn 𝓘(ℝ, TangentSpace I p) I 1 (riemannianExp I M p) (expDomain I M p) :=
  contMDiffOn_riemannianExp_of_le
    (n := 1) (m := 3) (k := 2) le_rfl (by norm_num) (by norm_num) p

/-- The exponential map is continuous on the open subset of the tangent bundle where it is
naturally defined. -/
theorem continuousOn_riemannianExp_tangentBundle [T2Space M] :
    ContinuousOn (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      {z | z.snd ∈ expDomain I M z.proj} :=
  contMDiffOn_one_riemannianExp_tangentBundle.continuousOn

/-- The exponential image of a closed tangent disc over a compact base set is compact whenever
the disc lies in the domain of the exponential map. -/
theorem _root_.IsCompact.isCompact_riemannianExp_image_tangentDisc [T2Space M] {K : Set M}
    (hK : IsCompact K) {r : ℝ}
    (hdom : ∀ p ∈ K, ∀ v : TangentSpace I p, ‖v‖ ≤ r → v ∈ expDomain I M p) :
    IsCompact ((fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) ''
      {z : TangentBundle I M | z.proj ∈ K ∧ ‖z.snd‖ ≤ r}) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 2)
    (F := E) (V := fun p : M ↦ TangentSpace I p)
  exact (hK.norm_le_bundle (F := E) (E := (TangentSpace I : M → Type _)) r).image_of_continuousOn
    ((continuousOn_riemannianExp_tangentBundle (I := I) (M := M)).mono fun z hz ↦
      hdom z.proj hz.1 z.snd hz.2)

/-- The natural domain of the Riemannian exponential map is open. -/
theorem isOpen_expDomain [T2Space M] (p : M) :
    IsOpen (expDomain I M p) :=
  isOpen_setOfPred_mem_expDomain.preimage (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p)

/-- First-order regularity at a velocity in the domain of the exponential. -/
theorem contMDiffAt_one_riemannianExp [T2Space M] {p : M} {v : TangentSpace I p}
    (hv : v ∈ expDomain I M p) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 1 (riemannianExp I M p) v :=
  (contMDiffOn_one_riemannianExp p).contMDiffAt ((isOpen_expDomain p).mem_nhds hv)

/-- The Riemannian exponential map is continuous on its natural domain. -/
theorem continuousOn_riemannianExp [T2Space M] (p : M) :
    ContinuousOn (riemannianExp I M p) (expDomain I M p) :=
  (contMDiffOn_one_riemannianExp p).continuousOn

/-- The exponential image of a closed tangent ball contained in the exponential domain is
compact. -/
theorem isCompact_riemannianExp_image_closedBall
    [T2Space M] (p : M) {r : ℝ} (hr : Metric.closedBall 0 r ⊆ expDomain I M p) :
    IsCompact (riemannianExp I M p '' Metric.closedBall 0 r) := by
  apply (isCompact_closedBall (0 : TangentSpace I p) r).image_of_continuousOn
  exact (continuousOn_riemannianExp (I := I) (M := M) p).mono hr

/-- The exponential image of a tangent sphere contained in the exponential domain is compact. -/
theorem isCompact_riemannianExp_image_sphere
    [T2Space M] (p : M) {r : ℝ} (hr : Metric.sphere 0 r ⊆ expDomain I M p) :
    IsCompact (riemannianExp I M p '' Metric.sphere 0 r) := by
  apply (isCompact_sphere (0 : TangentSpace I p) r).image_of_continuousOn
  exact (continuousOn_riemannianExp (I := I) (M := M) p).mono hr

end

section

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The exponential map is smooth on the tangent bundle.**  The map `z ↦ exp_x z`, for `z` a
tangent vector at `x`, is smooth on the open subset of `TM` where it is naturally defined: it is
the geodesic flow at time `1` followed by the base projection. -/
theorem contMDiffOn_riemannianExp_tangentBundle [T2Space M] :
    ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      {z | z.snd ∈ expDomain I M z.proj} :=
  contMDiffOn_riemannianExp_tangentBundle_of_le
    (n := ⊤) (m := ∞) (k := ∞) (by simp) (by simp) (by simp)

/-- The Riemannian exponential map is smooth on its natural domain. -/
theorem contMDiffOn_riemannianExp [T2Space M] (p : M) :
    ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞
      (riemannianExp I M p) (expDomain I M p) :=
  contMDiffOn_riemannianExp_of_le
    (n := ⊤) (m := ∞) (k := ∞) (by simp) (by simp) (by simp) p

/-- The Riemannian exponential map is smooth at every point of its natural domain. -/
theorem contMDiffAt_riemannianExp [T2Space M] {p : M}
    {v : TangentSpace I p} (hv : v ∈ expDomain I M p) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) v :=
  (contMDiffOn_riemannianExp (I := I) (M := M) p v hv).contMDiffAt
    (isOpen_expDomain (I := I) (M := M) p |>.mem_nhds hv)

omit [I.Boundaryless] in
/-- The radial curve `s ↦ exp_p (s • v)` is smooth at time zero. -/
theorem contMDiffAt_riemannianExp_smul_zero [T2Space M] (p : M) (v : TangentSpace I p) :
    ContMDiffAt 𝓘(ℝ) I ∞ (fun s : ℝ ↦ riemannianExp I M p (s • v)) 0 := by
  obtain ⟨_, ho, h0, h⟩ := exists_isOpen_isGeodesicCurveOn_riemannianExp_smul p v
  exact h.contMDiffAt_infty (ho.mem_nhds h0)

end

section

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- The velocity of the exponential image of a path is the differential of the exponential map
applied to the derivative of the path in the tangent space. -/
theorem curveVelocity_riemannianExp_comp [T2Space M]
    {p : M} {w : ℝ → TangentSpace I p} {w' : TangentSpace I p} {t : ℝ}
    (hw : HasDerivAt w w' t) (hwt : w t ∈ expDomain I M p) :
    curveVelocity I (riemannianExp I M p ∘ w) t =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (w t) w' :=
  ((contMDiffAt_one_riemannianExp hwt).mdifferentiableAt (by simp)).curveVelocity_comp_mfderiv hw

/-- The velocity of an affine curve through the exponential map is its differential in the
affine direction. -/
theorem curveVelocity_riemannianExp_add_smul [T2Space M]
    {p : M} {v w : TangentSpace I p} {u : ℝ} (hu : v + u • w ∈ expDomain I M p) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (v + s • w)) u =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (v + u • w) w := by
  have hg : HasDerivAt (fun s : ℝ ↦ v + s • w) w u := by
    simpa using (hasDerivAt_id u).smul_const w |>.const_add v
  exact curveVelocity_riemannianExp_comp (I := I) (M := M) hg hu

/-- The velocity of a radial curve through the exponential map is its differential in the
radial direction. -/
theorem curveVelocity_riemannianExp_smul [T2Space M]
    {p : M} {v : TangentSpace I p} {t : ℝ} (ht : t • v ∈ expDomain I M p) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v := by
  have h := curveVelocity_riemannianExp_add_smul
    (I := I) (M := M) (v := 0) (w := v) (u := t) (by simpa only [zero_add] using ht)
  have hcurve : (fun s : ℝ ↦ riemannianExp I M p (0 + s • v)) =
      fun s : ℝ ↦ riemannianExp I M p (s • v) := by
    funext s
    rw [zero_add]
  rw [hcurve, zero_add] at h
  exact h

/-- The Riemannian exponential map is continuous at every point of its natural domain. -/
theorem continuousAt_riemannianExp [T2Space M] {p : M}
    {v : TangentSpace I p} (hv : v ∈ expDomain I M p) :
    ContinuousAt (riemannianExp I M p) v :=
  (continuousOn_riemannianExp p).continuousAt ((isOpen_expDomain p).mem_nhds hv)

/-! ### The derivative at the origin -/

/-- **The differential of the exponential map at the origin** sends every tangent vector to
itself. -/
@[simp] theorem mfderiv_riemannianExp_apply_zero [T2Space M] (p : M)
    (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v = v := by
  have h := curveVelocity_riemannianExp_smul (I := I) (M := M) (v := v) (t := 0) (by simp)
  rw [curveVelocity_riemannianExp_smul_zero, zero_smul] at h
  exact h.symm

/-- **The differential of the exponential map at the origin is the identity**, under the
canonical identification `NormedSpace.fromTangentSpace` of the tangent space to `T_p M` at `0`
with `T_p M`. -/
theorem mfderiv_riemannianExp_zero [T2Space M] (p : M) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 =
      (NormedSpace.fromTangentSpace (0 : TangentSpace I p)).toContinuousLinearMap := by
  ext v
  exact mfderiv_riemannianExp_apply_zero (I := I) p v

/-- The exponential map has the identity of `T_p M` as its derivative at the origin. -/
theorem hasMFDerivAt_riemannianExp_zero [T2Space M] (p : M) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0
      (NormedSpace.fromTangentSpace (0 : TangentSpace I p)).toContinuousLinearMap := by
  rw [← mfderiv_riemannianExp_zero]
  exact ((contMDiffAt_one_riemannianExp (zero_mem_expDomain p)).mdifferentiableAt
    (by simp)).hasMFDerivAt

/-- On its domain the exponential is locally invertible at zero with the same regularity
as the exponential itself, provided that regularity is at least C¹. -/
theorem _root_.ContMDiffOn.isLocalDiffeomorphAt_riemannianExp_zero [T2Space M]
    {n : ℕ∞ω} [IsManifold I n M] {p : M}
    (h : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I n (riemannianExp I M p) (expDomain I M p))
    (hn : 1 ≤ n) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I n (riemannianExp I M p) 0 :=
  isLocalDiffeomorphAt_of_mfderiv_eq h (isOpen_expDomain p) (zero_mem_expDomain p)
    BoundarylessManifold.isInteriorPoint hn (mfderiv_riemannianExp_zero (I := I) p).symm

/-- **Radial geodesics in different directions separate.** If the tangent vectors `v` and
`w` at `p` do not lie on a common ray, the radial geodesics from `p` with these initial
velocities meet for small nonnegative parameters exactly when both parameters vanish. -/
theorem exists_pos_maximalGeodesic_eq_iff_of_not_sameRay [T2Space M]
    {p : M} {v w : TangentSpace I p}
    (hvw : ¬ SameRay ℝ v w) :
    ∃ ε > 0, ∀ a ∈ Ico 0 ε, ∀ b ∈ Ico 0 ε,
      maximalGeodesic I M p v a = maximalGeodesic I M p w b ↔ a = 0 ∧ b = 0 := by
  have hd := (contMDiffOn_one_riemannianExp (I := I) p).isLocalDiffeomorphAt_riemannianExp_zero
    le_rfl
  obtain ⟨U, hU, hinj⟩ := hd.exists_mem_nhds_injOn
  have hmem (x : TangentSpace I p) : ∀ᶠ a : ℝ in 𝓝 0, a • x ∈ U :=
    (continuousAt_id.smul continuousAt_const).eventually (by simpa using hU)
  obtain ⟨ε, hε, hsub⟩ := exists_Ico_subset_of_mem_nhds ((hmem v).and (hmem w)) (exists_gt 0)
  refine ⟨ε, hε, fun a ha b hb ↦ ⟨fun hab ↦ ?_, ?_⟩⟩
  · rw [← riemannianExp_smul, ← riemannianExp_smul] at hab
    have heq : a • v = b • w := hinj (hsub ha).1 (hsub hb).2 hab
    have hz : a • v = 0 := by
      by_contra h
      exact hvw ((SameRay.sameRay_nonneg_smul_right v ha.1).trans
        (heq.symm ▸ SameRay.sameRay_nonneg_smul_left w hb.1) (fun h' ↦ (h h').elim))
    have hv : v ≠ 0 := fun h ↦ hvw (by simp [h])
    have hw : w ≠ 0 := fun h ↦ hvw (by simp [h])
    exact ⟨(smul_eq_zero.mp hz).resolve_right hv,
      (smul_eq_zero.mp (heq.symm.trans hz)).resolve_right hw⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The derivative of a function in exponential coordinates at the origin is its
manifold derivative at the base point. -/
theorem hasFDerivAt_comp_riemannianExp_zero [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    HasFDerivAt (f ∘ riemannianExp I M x) (mvfderiv I f x) (0 : TangentSpace I x) := by
  have hf' : MDifferentiableAt I 𝓘(ℝ, F) f (riemannianExp I M x 0) := by
    rwa [riemannianExp_zero]
  have hexp := hasMFDerivAt_riemannianExp_zero (I := I) x
  have h := (hf'.hasMFDerivAt.comp (0 : TangentSpace I x) hexp).hasFDerivAt
  have hderiv : fderiv ℝ (f ∘ riemannianExp I M x) (0 : TangentSpace I x) =
      mvfderiv I f x := by
    ext v
    -- The model tangent space at the origin of TₓM is definitionally TₓM.
    let w : TangentSpace 𝓘(ℝ, TangentSpace I x) (0 : TangentSpace I x) := v
    have hv := mvfderiv_comp_apply_of_eq (0 : TangentSpace I x) hf hexp.mdifferentiableAt
      (riemannianExp_zero x) w
    rw [mfderiv_riemannianExp_apply_zero, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply] at hv
    exact hv
  rw [← hderiv]
  exact h.differentiableAt.hasFDerivAt

/-- In extended coordinates, the exponential map has the canonical identification
`T_p M →L[ℝ] E` as its strict derivative at the origin. -/
theorem hasStrictFDerivAt_riemannianExp_zero [T2Space M] (p : M) :
    HasStrictFDerivAt
      (writtenInExtChartAt 𝓘(ℝ, TangentSpace I p) I 0 (riemannianExp I M p))
      (tangentSpaceCastModel I p).toContinuousLinearMap 0 := by
  have hsmooth := contMDiffAt_one_riemannianExp (I := I) (M := M) (zero_mem_expDomain p)
  have h := hsmooth.contDiffAt_writtenInExtChartAt.hasStrictFDerivAt_fderiv one_ne_zero
  rw [(hsmooth.mdifferentiableAt one_ne_zero).fderiv_writtenInExtChartAt,
    mfderiv_riemannianExp_zero] at h
  exact h

end

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The exponential map is a local diffeomorphism at the origin.** -/
theorem isLocalDiffeomorphAt_riemannianExp_zero [T2Space M] (p : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) 0 :=
  (contMDiffOn_riemannianExp (I := I) p).isLocalDiffeomorphAt_riemannianExp_zero (by simp)

section

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- The exponential is a local C¹ diffeomorphism on any set where its differential
is injective. -/
theorem isLocalDiffeomorphOn_riemannianExp [T2Space M] {p : M}
    {U : Set (TangentSpace I p)}
    (hinj : ∀ v ∈ U,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I 1 (riemannianExp I M p) U := by
  have hdom := subset_expDomain_of_injective_mfderiv_riemannianExp hinj
  intro v
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiffOn_one_riemannianExp (I := I) p) (isOpen_expDomain p)
    (hdom v.property) BoundarylessManifold.isInteriorPoint le_rfl
    (hinj v v.property) (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq

/-- The exponential restricted to an open set with injective differential is a local
homeomorphism. -/
theorem _root_.IsOpen.isLocalHomeomorph_riemannianExp [T2Space M] {p : M}
    {U : Set (TangentSpace I p)} (hU : IsOpen U)
    (hinj : ∀ v ∈ U,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    IsLocalHomeomorph (U.domRestrict (riemannianExp I M p)) :=
  (isLocalDiffeomorphOn_riemannianExp hinj).isLocalHomeomorphOn
    |>.isLocalHomeomorph_domRestrict hU

end

/-! ### Radial variations

The radial variation `F (u, t) = exp_p (t • (v + u • w))` of the geodesic `t ↦ exp_p (t • v)`
is the family of totalized maximal geodesics leaving `p` with initial velocities `v + u • w`.
For smooth data its variation field computes the differential of the exponential map, as used
in the Gauss lemma and the identification of that differential with Jacobi fields.

Each statement takes a function `F` and its defining equation. Rewriting `F u` then also
rewrites the index of the tangent space in which the velocity lives. -/

section RadialVariation

open CovariantDerivative

variable [T2Space M] {p : M} {v w : TangentSpace I p} {F : ℝ → ℝ → M}

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)] in
omit [I.Boundaryless] in
/-- Each radial curve of the variation is the maximal geodesic with the corresponding initial
velocity. -/
theorem radialVariation_eq_maximalGeodesic
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) (u : ℝ) :
    F u = maximalGeodesic I M p (v + u • w) :=
  funext fun t ↦ (hF u t).trans (riemannianExp_smul p (v + u • w) t)

section

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M]

/-- The central curve of the radial variation is the radial exponential curve
`t ↦ exp_p (t • v)`. For the geodesic equation on its interval, see
`TauCeti.Manifold.isGeodesicCurveOnFrom_riemannianExp_smul`. -/
theorem radialVariation_zero (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) :
    F 0 = fun t : ℝ ↦ riemannianExp I M p (t • v) :=
  funext fun t ↦ by rw [hF, zero_smul, add_zero]

/-- Every curve of the radial variation starts at `p`. -/
theorem radialVariation_apply_zero
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) (u : ℝ) : F u 0 = p := by
  rw [hF, riemannianExp_zero_smul]

end

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The radial variation is smooth at every parameter pair whose radial vector lies in the natural
domain of the exponential map. -/
theorem contMDiffAt_radialVariation
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) {u t : ℝ}
    (hut : t • (v + u • w) ∈ expDomain I M p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, t) := by
  have hFfun : (fun z : ℝ × ℝ ↦ F z.1 z.2) =
      fun z : ℝ × ℝ ↦ riemannianExp I M p (z.2 • (v + z.1 • w)) :=
    funext fun z ↦ hF z.1 z.2
  have hinput : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TangentSpace I p) ∞
      (fun z : ℝ × ℝ ↦ z.2 • (v + z.1 • w)) (u, t) :=
    (contMDiff_iff_contDiff.mpr
      (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ z.2 • (v + z.1 • w)))).contMDiffAt
  rw [hFfun]
  exact (contMDiffAt_riemannianExp (I := I) (M := M) hut).comp (u, t) hinput

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- A parameter of the maximal geodesic interval of `v` stays in the maximal geodesic interval of
`v + u • w` for all `u` near `0`. -/
theorem eventually_mem_geodesicInterval_add_smul {t : ℝ} (ht : t ∈ geodesicInterval I M p v) :
    ∀ᶠ u in 𝓝 (0 : ℝ), t ∈ geodesicInterval I M p (v + u • w) := by
  have hcont : ContinuousAt (fun u : ℝ ↦ t • (v + u • w)) 0 := by fun_prop
  have hpre : (fun u : ℝ ↦ t • (v + u • w)) ⁻¹' expDomain I M p ∈ 𝓝 0 :=
    hcont.preimage_mem_nhds ((isOpen_expDomain p).mem_nhds
      (by simpa using mem_geodesicInterval_iff_smul_mem_expDomain.mp ht))
  filter_upwards [hpre] with u hu
  exact mem_geodesicInterval_iff_smul_mem_expDomain.mpr hu

omit [I.Boundaryless] in
/-- The covariant acceleration of a radial curve of the variation vanishes on its maximal
interval. -/
theorem acceleration_radialVariation_eq_zero
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) {u t : ℝ}
    (ht : t ∈ geodesicInterval I M p (v + u • w)) :
    acceleration (leviCivitaConnection I M) (F u) t = 0 := by
  rw [radialVariation_eq_maximalGeodesic hF u]
  exact acceleration_maximalGeodesic_eq_zero ht

/-- At a parameter of the central geodesic, the radial curves of the variation near the central
one have vanishing covariant acceleration. -/
theorem eventually_acceleration_radialVariation_eq_zero
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    ∀ᶠ u in 𝓝 (0 : ℝ), acceleration (leviCivitaConnection I M) (F u) t = 0 :=
  (eventually_mem_geodesicInterval_add_smul ht).mono fun _ hu ↦
    acceleration_radialVariation_eq_zero hF hu

/-- The variation field of the radial variation at a parameter `t` of the central geodesic is the
differential `d(exp_p)_{t v}(t w)` of the exponential map. -/
theorem variationField_radialVariation
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    variationField I F t =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w) := by
  have hcurve : (fun u ↦ F u t) = fun u ↦ riemannianExp I M p (t • v + u • t • w) :=
    funext fun u ↦ by rw [hF, smul_add, smul_comm t u w]
  have hu : t • v + (0 : ℝ) • t • w ∈ expDomain I M p := by
    simpa using mem_geodesicInterval_iff_smul_mem_expDomain.mp ht
  -- The goal is stated in the fibre over `F 0 t`, while the differential lives in the fibre over
  -- `exp_p (t • v)`; both fibres are `E`.
  rw [variationField_apply, hcurve, curveVelocity_riemannianExp_add_smul hu, zero_smul, add_zero]

end RadialVariation

section

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-! ### Regularity of the differential along a fixed direction -/

/-- The Riemannian norm of the differential of the exponential map, applied to a fixed tangent
vector `w` and evaluated along the line `r ↦ r • v`, is continuous at the centre. The norm is the
varying Riemannian tangent norm, rather than a fixed model-space norm. -/
theorem continuousAt_norm_angular_riemannianExp_zero [T2Space M] (p : M)
    (v w : TangentSpace I p) :
    ContinuousAt (fun r : ℝ ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) w‖) 0 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 2) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  have h := (contMDiffOn_one_riemannianExp (I := I) (M := M) p).continuousOn_norm_mfderiv
    (by simp) (isOpen_expDomain p) w
  have hz : (0 : TangentSpace I p) ∈ expDomain I M p := zero_mem_expDomain p
  have h0 := h.continuousAt ((isOpen_expDomain p).mem_nhds hz)
  have h0' : ContinuousAt (fun z : TangentSpace I p ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w‖)
      ((fun r : ℝ ↦ r • v) 0) := by simpa only [zero_smul] using h0
  exact h0'.comp (f := fun r : ℝ ↦ r • v) (x := 0)
    ((continuous_id.smul continuous_const :
    Continuous (fun r : ℝ ↦ r • v)).continuousAt)

/-! ### Restarting and reversing a radial geodesic -/

/-- The velocity of a maximal geodesic at a time in its interval is the radial differential
of the exponential map. -/
theorem curveVelocityWithin_maximalGeodesic_eq_mfderiv_riemannianExp_radial [T2Space M]
    {p : M} {v : TangentSpace I p} {t : ℝ} (ht : t ∈ geodesicInterval I M p v) :
    curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v := by
  have h := curveVelocity_riemannianExp_smul (I := I) (M := M)
    (mem_geodesicInterval_iff_smul_mem_expDomain.mp ht)
  rw [funext (riemannianExp_smul p v)] at h
  exact (curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht)).trans h

/-- The natural domain of the exponential map along a restarted radial geodesic is given
by adding the restart time to the new time. -/
theorem smul_mfderiv_riemannianExp_radial_mem_expDomain_iff [T2Space M]
    {p : M} {v : TangentSpace I p} {t : ℝ} (ht : t • v ∈ expDomain I M p) (s : ℝ) :
    s • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v ∈
        expDomain I M (riemannianExp I M p (t • v)) ↔
      (t + s) • v ∈ expDomain I M p := by
  have ht' := mem_geodesicInterval_iff_smul_mem_expDomain.mpr ht
  let V := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v
  let U := curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t
  have hcast :
      tangentSpaceCast I (riemannianExp I M p (t • v)) (maximalGeodesic I M p v t) V = U :=
    (eq_of_heq (TauCeti.heq_tangentSpaceCast (I := I) (riemannianExp_smul p v t) V)).trans
      (curveVelocityWithin_maximalGeodesic_eq_mfderiv_riemannianExp_radial ht').symm
  have htransport :
      (s • V ∈ expDomain I M (riemannianExp I M p (t • v))) =
        (s • U ∈ expDomain I M (maximalGeodesic I M p v t)) :=
    TauCeti.apply_eq_of_tangentSpaceCast
      (fun q u ↦ s • u ∈ expDomain I M q) (riemannianExp_smul p v t) hcast
  exact (Iff.of_eq htransport).trans <|
    mem_geodesicInterval_iff_smul_mem_expDomain.symm.trans <|
      (mem_geodesicInterval_maximalGeodesic_iff ht').trans
        mem_geodesicInterval_iff_smul_mem_expDomain

/-- Exponentiating a multiple of the velocity at a restart point agrees with the original
exponential at the combined time whenever that time belongs to the original domain. -/
theorem riemannianExp_smul_mfderiv_riemannianExp_radial [T2Space M]
    {p : M} {v : TangentSpace I p} {t s : ℝ} (ht : t • v ∈ expDomain I M p)
    (hts : (t + s) • v ∈ expDomain I M p) :
    riemannianExp I M (riemannianExp I M p (t • v))
      (s • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) =
      riemannianExp I M p ((t + s) • v) := by
  have ht' := mem_geodesicInterval_iff_smul_mem_expDomain.mpr ht
  have hts' := mem_geodesicInterval_iff_smul_mem_expDomain.mpr hts
  let V := curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t
  calc
    _ = riemannianExp I M (maximalGeodesic I M p v t) (s • V) :=
      riemannianExp_congr (riemannianExp_smul p v t)
        (congrArg (fun z : E ↦ s • z)
          (curveVelocityWithin_maximalGeodesic_eq_mfderiv_riemannianExp_radial ht').symm)
    _ = _ := by
      rw [riemannianExp_smul, riemannianExp_smul p v, maximalGeodesic_add ht' hts']

private theorem smul_mfderiv_riemannianExp_radial_mem_expDomain_iff_one [T2Space M]
    {p : M} {v : TangentSpace I p} (hv : v ∈ expDomain I M p) (s : ℝ) :
    s • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v ∈
        expDomain I M (riemannianExp I M p v) ↔
      (1 + s) • v ∈ expDomain I M p := by
  have h := smul_mfderiv_riemannianExp_radial_mem_expDomain_iff (t := 1)
    (by simpa only [one_smul] using hv) s
  rw [one_smul ℝ v] at h
  exact h

private theorem riemannianExp_smul_mfderiv_riemannianExp_radial_one [T2Space M]
    {p : M} {v : TangentSpace I p} {s : ℝ} (hv : v ∈ expDomain I M p)
    (hvs : (1 + s) • v ∈ expDomain I M p) :
    riemannianExp I M (riemannianExp I M p v)
      (s • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v) =
      riemannianExp I M p ((1 + s) • v) := by
  have h := riemannianExp_smul_mfderiv_riemannianExp_radial (t := 1)
    (by simpa only [one_smul] using hv) hvs
  rw [one_smul ℝ v] at h
  exact h

/-- **Reversing a radial geodesic stays in the exponential domain.** For `v` in the natural domain
of `exp_p`, the negated arrival velocity `-d(exp_p)_v v` lies in the natural domain of
`exp_{exp_p v}`. -/
theorem neg_mfderiv_riemannianExp_radial_mem_expDomain [T2Space M] {p : M}
    {v : TangentSpace I p} (hv : v ∈ expDomain I M p) :
    -mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v ∈
      expDomain I M (riemannianExp I M p v) := by
  have hmem := (smul_mfderiv_riemannianExp_radial_mem_expDomain_iff_one hv (-1)).mpr
    (by rw [add_neg_cancel, zero_smul]; exact zero_mem_expDomain p)
  simpa only [neg_one_smul] using hmem

/-- **Reversing a radial geodesic returns to the base point.** For `v` in the natural domain of
`exp_p`, exponentiating the negated arrival velocity `-d(exp_p)_v v` at `exp_p v` recovers `p`. -/
@[simp] theorem riemannianExp_neg_mfderiv_riemannianExp_radial [T2Space M] {p : M}
    {v : TangentSpace I p} (hv : v ∈ expDomain I M p) :
    riemannianExp I M (riemannianExp I M p v)
      (-mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v) = p := by
  have h0 : ((1 : ℝ) + -1) • v ∈ expDomain I M p := by
    rw [add_neg_cancel, zero_smul]
    exact zero_mem_expDomain p
  simpa only [neg_one_smul, add_neg_cancel, zero_smul, riemannianExp_zero] using
    riemannianExp_smul_mfderiv_riemannianExp_radial_one hv h0

/-- At a collision with opposite arrival velocities, the radial geodesic in the first
direction continues to time `2` and returns to the base point. This is the continuation
in Klingenberg's geodesic-loop construction (Cheeger and Ebin, *Comparison Theorems
in Riemannian Geometry*, Lemma 5.6). -/
theorem two_smul_mem_expDomain_and_riemannianExp_eq_of_opposite_radial_velocities
    [T2Space M] {p : M} {v w : TangentSpace I p}
    (hv : v ∈ expDomain I M p) (hw : w ∈ expDomain I M p)
    (heq : riemannianExp I M p v = riemannianExp I M p w)
    (hvel : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v : E) =
      -(mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w w : E)) :
    (2 : ℝ) • v ∈ expDomain I M p ∧ riemannianExp I M p ((2 : ℝ) • v) = p := by
  have hcast : tangentSpaceCast I (riemannianExp I M p v) (riemannianExp I M p w)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v) =
      -mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w w :=
    (eq_of_heq (TauCeti.heq_tangentSpaceCast (I := I) heq _)).trans hvel
  have hback :
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v ∈
          expDomain I M (riemannianExp I M p v) ∧
        riemannianExp I M (riemannianExp I M p v)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v) = p :=
    (TauCeti.apply_eq_of_tangentSpaceCast
      (fun q u ↦ u ∈ expDomain I M q ∧ riemannianExp I M q u = p) heq hcast).mpr
      ⟨neg_mfderiv_riemannianExp_radial_mem_expDomain hw,
        riemannianExp_neg_mfderiv_riemannianExp_radial hw⟩
  have h2 := (smul_mfderiv_riemannianExp_radial_mem_expDomain_iff_one hv 1).mp
    (by simpa only [one_smul] using hback.1)
  have hret := riemannianExp_smul_mfderiv_riemannianExp_radial_one hv h2
  simp only [one_smul, one_add_one_eq_two] at hret
  exact ⟨by simpa only [one_add_one_eq_two] using h2,
    hret.symm.trans hback.2⟩

end

end Boundaryless

/-! ### Completeness at a point -/

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- A Riemannian manifold is **geodesically complete at `p`** if for each initial velocity and
each time `t` there is a geodesic from `p` with that velocity on an open interval containing
both `0` and `t`. -/
def IsGeodesicallyCompleteAt (p : M) : Prop :=
  ∀ v : TangentSpace I p, geodesicInterval I M p v = univ

/-- At a point where the manifold is geodesically complete, every maximal geodesic interval is
the whole real line. -/
theorem IsGeodesicallyCompleteAt.geodesicInterval_eq_univ {p : M}
    (hp : IsGeodesicallyCompleteAt I M p) (v : TangentSpace I p) :
    geodesicInterval I M p v = univ :=
  hp v

/-- **Completeness at a point via the exponential map.**  Every velocity at `p` belongs to the
exponential domain exactly when the geodesic witness intervals for each velocity cover `ℝ`. -/
theorem expDomain_eq_univ_iff {p : M} :
    expDomain I M p = univ ↔ IsGeodesicallyCompleteAt I M p := by
  refine ⟨fun h v ↦ eq_univ_of_forall fun t ↦ ?_, fun h ↦ eq_univ_of_forall fun v ↦ ?_⟩
  · have h1 : ∀ w : TangentSpace I p, (1 : ℝ) ∈ geodesicInterval I M p w := fun w ↦
      mem_expDomain_iff.1 (eq_univ_iff_forall.1 h w)
    rcases eq_or_ne t 0 with rfl | ht
    · exact zero_mem_geodesicInterval_of_mem (h1 v)
    · simpa only [mul_one] using (mem_geodesicInterval_smul_iff ht).1 (h1 (t • v))
  · rw [mem_expDomain_iff, h v]
    exact mem_univ _

/-- Geodesic completeness at a point is equivalent to every initial velocity admitting a
geodesic at time `1`. -/
theorem isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval {p : M} :
    IsGeodesicallyCompleteAt I M p ↔
      ∀ v : TangentSpace I p, (1 : ℝ) ∈ geodesicInterval I M p v := by
  rw [← expDomain_eq_univ_iff, eq_univ_iff_forall]
  simp only [mem_expDomain_iff]

/-- Failure of geodesic completeness supplies an initial velocity with no geodesic witness
covering time `1`. -/
theorem not_isGeodesicallyCompleteAt_iff_exists_one_notMem_geodesicInterval {p : M} :
    ¬ IsGeodesicallyCompleteAt I M p ↔
      ∃ v : TangentSpace I p, (1 : ℝ) ∉ geodesicInterval I M p v := by
  simpa only [not_forall] using
    (isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval (I := I) (M := M)
      (p := p)).not

end TauCeti.Manifold

end
