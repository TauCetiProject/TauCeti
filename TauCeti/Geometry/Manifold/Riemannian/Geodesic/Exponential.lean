/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen, Riccardo Brasca
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.Order.Interval.Basic

/-!
# The Riemannian exponential map

For a point `p` of a smooth finite-dimensional Riemannian manifold `M`, the exponential map sends
a tangent vector `v ∈ T_p M` to the point reached at time `1` by the maximal geodesic leaving `p`
with velocity `v`.  Its natural domain is the set of `v` whose maximal geodesic interval contains
`1`.

The map is defined as a total function which takes the junk value `p` outside its natural domain;
every theorem about its mathematical value carries the corresponding domain hypothesis.  The
homogeneity of maximal geodesics turns into the two basic facts relating the exponential map to
geodesics: `t` lies in the maximal interval of `v` exactly when `t • v` lies in the domain, and
then `exp_p (t • v)` is the maximal geodesic at time `t`.  In particular the domain is star-shaped
at `0`.  Smooth dependence of the maximal geodesic flow shows that the tangent vectors `z ∈ T_x M`
with `z` in the domain of `exp_x` form an open subset of the tangent bundle, on which
`z ↦ exp_x z` is smooth, being the geodesic flow at time `1` followed by the base projection.
Restricting to the fibre over `p`, the domain of `exp_p` is open and `exp_p` is smooth there.
Its differential at the origin is the identity of `T_p M`, once the tangent space to `T_p M` at
`0` is identified with `T_p M` itself by `NormedSpace.fromTangentSpace`; by the inverse function
theorem the exponential map is therefore a local diffeomorphism at `0`, the input to normal
neighbourhoods.  Finally, the domain is all of `T_p M` exactly when every geodesic leaving `p` is
defined for all time.

## Main definitions and results

* `TauCeti.Manifold.expDomain`: the natural domain of the exponential map at `p`.
* `TauCeti.Manifold.riemannianExp`: the exponential map at `p`.
* `TauCeti.Manifold.riemannianExp_eq_exp_leviCivitaConnection`: the exponential map is that of the
  Levi-Civita connection, `CovariantDerivative.exp`, and
  `TauCeti.Manifold.expDomain_eq_expDomain_leviCivitaConnection` identifies its domain with
  `CovariantDerivative.expDomain`.
* `TauCeti.Manifold.IsGeodesicallyCompleteAt`: every geodesic leaving `p` is defined for all time.
* `TauCeti.Manifold.IsGeodesicallyCompleteAt.geodesicInterval_eq_univ`: at such a point every
  maximal geodesic interval is the whole real line.
* `TauCeti.Manifold.IsGeodesicallyCompleteAt.existsUnique_isGeodesicCurve`: if moreover `q` has
  exactly one preimage under `exp_p`, there is exactly one all-time geodesic `γ` with `γ 0 = p` and
  `γ 1 = q`.
* `TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain`: the maximal interval of `v` is
  the set of times `t` with `t • v` in the domain.
* `TauCeti.Manifold.riemannianExp_smul`,
  `TauCeti.Manifold.isGeodesicCurveOnFrom_riemannianExp_smul`, and
  `TauCeti.Manifold.isGeodesicCurveOn_riemannianExp_smul_Icc`: `exp_p (t • v)` is the maximal
  geodesic at time `t`, on and off its natural interval (where both sides take the junk value), and
  therefore satisfies the geodesic equation on `geodesicInterval` and its closed subintervals.
* `TauCeti.Manifold.mem_expDomain_of_enorm_le_riemannianEDist`,
  `TauCeti.Manifold.mem_expDomain_of_enorm_le_edist` and
  `TauCeti.Manifold.mem_expDomain_of_norm_le_dist`: a vector `v` whose norm is at most the
  intrinsic distance `riemannianEDist I p (exp_p v)`, `edist p (exp_p v)` or `dist p (exp_p v)`
  lies in the domain, since off it `exp_p v` is the junk value `p`.
* `TauCeti.Manifold.starConvex_expDomain`: the domain is star-shaped at `0`.
* `TauCeti.Manifold.mem_expDomain_of_injective_mfderiv_riemannianExp`: an injective differential
  forces membership in the natural domain.
* `TauCeti.Manifold.ball_subset_expDomain_of_injective_mfderiv_riemannianExp`: a tangent ball
  on which the exponential differential is injective lies in its natural domain.
* `TauCeti.Manifold.isOpen_setOfPred_mem_expDomain` and
  `TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle`: on the tangent bundle, the domain of
  the exponential map is open and the exponential map is smooth there.
* `IsCompact.isCompact_riemannianExp_image_tangentDisc`: closed tangent discs of uniform
  radius over a compact base have compact exponential image when they lie in the domain.
* `TauCeti.Manifold.isOpen_expDomain`: the natural domain is open.
* `TauCeti.Manifold.contMDiffOn_riemannianExp`: the exponential map is smooth on its domain.
* `TauCeti.Manifold.hasMFDerivAt_riemannianExp_comp_continuousLinearMap`: the chain rule for the
  exponential map in a frame of the tangent space.
* `TauCeti.Manifold.mfderiv_riemannianExp_eq_mfderivExp`: the differential of the exponential map
  is that of the exponential map of the Levi-Civita connection, `CovariantDerivative.mfderivExp`.
* `TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_iff_isInvertible_mfderivExp`: the exponential
  map is a local diffeomorphism exactly where that differential is invertible.
* `TauCeti.Manifold.curveVelocity_riemannianExp_add_smul` and
  `TauCeti.Manifold.curveVelocity_riemannianExp_smul`: velocities of affine and radial curves
  through the exponential map.
* `TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero`: the radial curve `s ↦ exp_p (s • v)`
  leaves `p` with velocity `v`.
* `TauCeti.Manifold.mfderiv_riemannianExp_zero`: the differential of the exponential map at `0`
  is the identity.
* `TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_zero`: the exponential map is a local
  diffeomorphism at `0`.
* `TauCeti.Manifold.isLocalDiffeomorphOn_riemannianExp_ball` and
  `TauCeti.Manifold.isLocalHomeomorph_riemannianExp_ball`: a tangent ball with injective
  exponential differential carries the corresponding local inverse structures.
* `TauCeti.Manifold.eq_of_eqOn_riemannianExp_smul`: agreement of radial curves through
  a positive time interval determines their initial vectors.
* `TauCeti.Manifold.continuousAt_norm_angular_riemannianExp_zero` and
  `TauCeti.Manifold.contDiffOn_inner_angular_riemannianExp`: regularity of the differential of the
  exponential map applied to a fixed tangent vector.
* `TauCeti.Manifold.radialVariation_eq_maximalGeodesic`,
  `TauCeti.Manifold.contMDiffAt_radialVariation` and
  `TauCeti.Manifold.eventually_acceleration_radialVariation_eq_zero`: the radial variation
  `exp_p (t • (v + u • w))` is a smooth family of geodesics.
* `TauCeti.Manifold.variationField_radialVariation`: the variation field of the radial variation
  is `t ↦ d(exp_p)_{t v}(t w)`.
* `TauCeti.Manifold.neg_mfderiv_riemannianExp_radial_mem_expDomain` and
  `TauCeti.Manifold.riemannianExp_neg_mfderiv_riemannianExp_radial`: reversing a radial geodesic at
  `exp_p v` lands in the domain of `exp_{exp_p v}` and returns to `p`.
* `TauCeti.Manifold.expDomain_eq_univ_iff`: the exponential map at `p` is defined on all of
  `T_p M` exactly when `M` is geodesically complete at `p`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §2, Prop. 2.9.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 5, Prop. 5.19.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle CovariantDerivative Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### The domain and the map -/

variable (I M) in
/-- The natural domain of the Riemannian exponential map at `p`: the tangent vectors `v` whose
maximal geodesic from `p` with initial velocity `v` is defined at time `1`. -/
def expDomain (p : M) : Set (TangentSpace I p) :=
  {v | (1 : ℝ) ∈ geodesicInterval I M p v}

variable (I M) in
/-- The Riemannian exponential map at `p`: the value at time `1` of the maximal geodesic from `p`
with initial velocity `v`.  Outside `expDomain I M p` it takes the junk value `p`. -/
def riemannianExp (p : M) (v : TangentSpace I p) : M :=
  maximalGeodesic I M p v 1

/-- A tangent vector lies in the domain of the exponential map exactly when its maximal geodesic
interval contains `1`. -/
@[simp] theorem mem_expDomain_iff {p : M} {v : TangentSpace I p} :
    v ∈ expDomain I M p ↔ (1 : ℝ) ∈ geodesicInterval I M p v :=
  Iff.rfl

/-- The exponential map is the maximal geodesic evaluated at time `1`. -/
theorem riemannianExp_def (p : M) (v : TangentSpace I p) :
    riemannianExp I M p v = maximalGeodesic I M p v 1 := by
  rfl

/-- **The Riemannian exponential map is the exponential map of the Levi-Civita connection.** -/
theorem riemannianExp_eq_exp_leviCivitaConnection (p : M) :
    riemannianExp I M p = (leviCivitaConnection I M).exp p := by
  funext v
  rw [riemannianExp_def, CovariantDerivative.exp_def,
    maximalGeodesic_eq_maximalGeodesic_leviCivitaConnection]

/-- The exponential maps at equal base points agree on equal vectors. Both tangent spaces are the
model space, so the vectors are compared there. -/
theorem riemannianExp_congr {q p : M} (h : q = p) {w : TangentSpace I q}
    {v : TangentSpace I p} (hw : (w : E) = v) :
    riemannianExp I M q w = riemannianExp I M p v := by
  subst h hw
  rfl

/-- The domains of the exponential maps at equal base points contain the same vectors. Both tangent
spaces are the model space, so the vectors are compared there. -/
theorem mem_expDomain_congr {q p : M} (h : q = p) {w : TangentSpace I q} {v : TangentSpace I p}
    (hw : (w : E) = v) : w ∈ expDomain I M q ↔ v ∈ expDomain I M p := by
  subst h hw
  rfl

/-- The zero vector lies in the domain of the exponential map. -/
theorem zero_mem_expDomain (p : M) : (0 : TangentSpace I p) ∈ expDomain I M p := by
  simp only [mem_expDomain_iff, geodesicInterval_zero, mem_univ]

/-- The domain of the Riemannian exponential map is that of the exponential map of the
Levi-Civita connection. -/
theorem expDomain_eq_expDomain_leviCivitaConnection (p : M) :
    expDomain I M p = (leviCivitaConnection I M).expDomain p := by
  ext v
  rw [mem_expDomain_iff, CovariantDerivative.mem_expDomain_iff,
    geodesicInterval_eq_geodesicInterval_leviCivitaConnection]

/-- Outside its natural domain, the exponential map takes its junk value `p`. -/
@[simp] theorem riemannianExp_of_notMem_expDomain {p : M} {v : TangentSpace I p}
    (hv : v ∉ expDomain I M p) : riemannianExp I M p v = p := by
  rw [expDomain_eq_expDomain_leviCivitaConnection] at hv
  rw [riemannianExp_eq_exp_leviCivitaConnection]
  exact (leviCivitaConnection I M).exp_of_notMem hv

/-- A tangent vector `v` with `‖v‖ₑ ≤ riemannianEDist I p (exp_p v)` lies in the domain of `exp_p`:
off the domain `exp_p v` is the junk value `p`, which forces `v = 0`. -/
theorem mem_expDomain_of_enorm_le_riemannianEDist {p : M} {v : TangentSpace I p}
    (hmin : ‖v‖ₑ ≤ riemannianEDist I p (riemannianExp I M p v)) : v ∈ expDomain I M p := by
  by_contra hv
  rw [riemannianExp_of_notMem_expDomain hv, riemannianEDist_self, nonpos_iff_eq_zero,
    eNorm_eq_zero] at hmin
  exact hv (hmin ▸ zero_mem_expDomain p)

section EMetric

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A tangent vector `v` with `‖v‖ₑ ≤ edist p (exp_p v)` lies in the domain of `exp_p`: off the
domain `exp_p v` is the junk value `p`, which forces `v = 0`. -/
theorem mem_expDomain_of_enorm_le_edist {p : M} {v : TangentSpace I p}
    (hmin : ‖v‖ₑ ≤ edist p (riemannianExp I M p v)) : v ∈ expDomain I M p := by
  by_contra hv
  rw [riemannianExp_of_notMem_expDomain hv, edist_self, nonpos_iff_eq_zero, eNorm_eq_zero] at hmin
  exact hv (hmin ▸ zero_mem_expDomain p)

end EMetric

section Metric

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A tangent vector `v` with `‖v‖ ≤ dist p (exp_p v)` lies in the domain of `exp_p`: off the
domain `exp_p v` is the junk value `p`, which forces `v = 0`. -/
theorem mem_expDomain_of_norm_le_dist {p : M} {v : TangentSpace I p}
    (hmin : ‖v‖ ≤ dist p (riemannianExp I M p v)) : v ∈ expDomain I M p :=
  mem_expDomain_of_enorm_le_edist (by
    rw [← ofReal_norm, edist_dist]
    exact ENNReal.ofReal_le_ofReal hmin)

end Metric

/-- The exponential map sends the zero vector to the base point. -/
@[simp] theorem riemannianExp_zero (p : M) :
    riemannianExp I M p 0 = p := by
  rw [riemannianExp_def, maximalGeodesic_zero_velocity]

section Boundaryless

variable [I.Boundaryless]

/-! ### Homogeneity -/

/-- **The domain of the exponential map along a ray.**  A time `t` lies in the maximal geodesic
interval of `v` exactly when `t • v` lies in the domain of the exponential map. -/
theorem mem_geodesicInterval_iff_smul_mem_expDomain {p : M} {v : TangentSpace I p} {t : ℝ} :
    t ∈ geodesicInterval I M p v ↔ t • v ∈ expDomain I M p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [mem_expDomain_iff, mem_geodesicInterval_smul_iff ht, mul_one]

/-- The geodesic interval of `v` is the preimage of the domain of the exponential map under
`t ↦ t • v`. -/
theorem geodesicInterval_eq_preimage_expDomain (p : M) (v : TangentSpace I p) :
    geodesicInterval I M p v = (fun t : ℝ ↦ t • v) ⁻¹' expDomain I M p := by
  ext t
  exact mem_geodesicInterval_iff_smul_mem_expDomain

/-- **The exponential map along a ray.**  For every `t`, the exponential of `t • v` is the maximal
geodesic from `p` with initial velocity `v` at time `t`: on the maximal interval this is the
homogeneity of maximal geodesics, while off it both sides take the junk value `p`. -/
theorem riemannianExp_smul [T2Space M]
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    riemannianExp I M p (t • v) = maximalGeodesic I M p v t := by
  rw [riemannianExp_eq_exp_leviCivitaConnection,
    maximalGeodesic_eq_maximalGeodesic_leviCivitaConnection]
  exact (leviCivitaConnection I M).exp_smul p v t

/-- The radial exponential curve `t ↦ exp_p (t • v)` is a geodesic from `p` with initial velocity
`v` on its maximal geodesic interval. -/
theorem isGeodesicCurveOnFrom_riemannianExp_smul [T2Space M] (p : M) (v : TangentSpace I p) :
    IsGeodesicCurveOnFrom I (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (geodesicInterval I M p v) p v := by
  simpa only [funext (riemannianExp_smul (I := I) (M := M) p v)] using
    isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v

/-- The radial exponential curve `t ↦ exp_p (t • v)` is a geodesic on every nondegenerate closed
interval `[a, b]` whose endpoints lie in the maximal geodesic interval. -/
theorem isGeodesicCurveOn_riemannianExp_smul_Icc [T2Space M]
    {p : M} {v : TangentSpace I p} {a b : ℝ} (hab : a < b)
    (ha : a ∈ geodesicInterval I M p v) (hb : b ∈ geodesicInterval I M p v) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc a b) :=
  (isGeodesicCurveOnFrom_riemannianExp_smul p v).isGeodesicCurveOn.mono (uniqueDiffOn_Icc hab)
    (ordConnected_geodesicInterval.out ha hb)

/-- A geodesic is the radial geodesic from any parameter `τ` to any parameter `t` whose
whole connecting segment lies in the interior of its domain. -/
theorem IsGeodesicCurveOn.eq_riemannianExp_sub_smul [T2Space M] {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsGeodesicCurveOn I γ s) {τ t : ℝ} (hsub : uIcc τ t ⊆ interior s) :
    γ t = riemannianExp I M (γ τ) ((t - τ) • curveVelocity I γ τ) := by
  obtain ⟨c, d, hcd, hs⟩ := isOpen_interior.exists_Ioo_subset_of_uIcc_subset hsub
  rw [riemannianExp_smul,
    (hγ.mono (uniqueDiffOn_Ioo c d) (hs.trans interior_subset)).maximalGeodesic_sub_eq
      (hcd left_mem_uIcc) (hcd right_mem_uIcc)]

/-- An all-time geodesic is the radial geodesic from any of its points. -/
theorem IsGeodesicCurve.eq_riemannianExp_sub_smul [T2Space M] {γ : ℝ → M}
    (hγ : IsGeodesicCurve I γ) (τ t : ℝ) :
    γ t = riemannianExp I M (γ τ) ((t - τ) • curveVelocity I γ τ) :=
  (isGeodesicCurveOn_univ.mpr hγ).eq_riemannianExp_sub_smul (by simp)

omit [I.Boundaryless] in
/-- The domain of the exponential map is star-shaped at the zero vector. -/
theorem starConvex_expDomain (p : M) : StarConvex ℝ (0 : TangentSpace I p) (expDomain I M p) := by
  intro v hv a b _ hb hab
  rw [smul_zero, zero_add]
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [zero_smul]
    exact zero_mem_expDomain p
  · rw [mem_expDomain_iff, mem_geodesicInterval_smul_iff hb0, mul_one]
    have hv1 := mem_expDomain_iff.1 hv
    exact ordConnected_geodesicInterval.out (zero_mem_geodesicInterval_of_mem hv1) hv1
      ⟨hb, by linarith⟩

omit [I.Boundaryless] in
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

omit [I.Boundaryless] in
/-- If the exponential differential is injective on a tangent ball, the whole ball is in
the natural domain of the exponential map. -/
theorem ball_subset_expDomain_of_injective_mfderiv_riemannianExp {p : M} {R : ℝ}
    (hinj : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p :=
  fun v hv ↦ mem_expDomain_of_injective_mfderiv_riemannianExp (hinj v hv)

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
  simp only [expDomain_eq_expDomain_leviCivitaConnection]
  exact (leviCivitaConnection I M).isOpen_setOfPred_mem_expDomain

/-- **The exponential map is smooth on the tangent bundle.**  The map `z ↦ exp_x z`, for `z` a
tangent vector at `x`, is smooth on the open subset of `TM` where it is naturally defined: it is
the geodesic flow at time `1` followed by the base projection. -/
theorem contMDiffOn_riemannianExp_tangentBundle [T2Space M] :
    ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      {z | z.snd ∈ expDomain I M z.proj} := by
  simp only [riemannianExp_eq_exp_leviCivitaConnection, expDomain_eq_expDomain_leviCivitaConnection]
  exact (leviCivitaConnection I M).contMDiffOn_exp_tangentBundle (n := ⊤) le_top

/-- The exponential map read in a tangent trivialization is jointly smooth in the base point
and the fibre coordinates at vectors in its domain. -/
theorem contMDiffAt_riemannianExp_symmL [T2Space M]
    (τ : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas τ]
    {q : M} {v : E} (hq : q ∈ τ.baseSet) (hv : τ.symmL ℝ q v ∈ expDomain I M q) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) I ∞
      (fun p : M × E ↦ riemannianExp I M p.1 (τ.symmL ℝ p.1 p.2)) (q, v) := by
  let L (p : M × E) : TangentBundle I M := ⟨p.1, τ.symmL ℝ p.1 p.2⟩
  have hL : ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent ∞ L (q, v) := by
    exact (τ.contMDiffOn_symmL_comp contMDiff_fst.contMDiffOn contMDiff_snd.contMDiffOn
      (s := τ.baseSet ×ˢ univ) (fun _ hp ↦ hp.1)).contMDiffAt
        ((τ.open_baseSet.prod isOpen_univ).mem_nhds ⟨hq, mem_univ v⟩)
  exact (contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
    (isOpen_setOfPred_mem_expDomain.mem_nhds hv)).comp (q, v) hL

/-- The exponential map is continuous on the open subset of the tangent bundle where it is
naturally defined. -/
theorem continuousOn_riemannianExp_tangentBundle [T2Space M] :
    ContinuousOn (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      {z | z.snd ∈ expDomain I M z.proj} :=
  contMDiffOn_riemannianExp_tangentBundle.continuousOn

/-- The exponential image of a closed tangent disc over a compact base set is compact whenever
the disc lies in the domain of the exponential map. -/
theorem _root_.IsCompact.isCompact_riemannianExp_image_tangentDisc [T2Space M] {K : Set M}
    (hK : IsCompact K) {r : ℝ}
    (hdom : ∀ p ∈ K, ∀ v : TangentSpace I p, ‖v‖ ≤ r → v ∈ expDomain I M p) :
    IsCompact ((fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) ''
      {z : TangentBundle I M | z.proj ∈ K ∧ ‖z.snd‖ ≤ r}) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun p : M ↦ TangentSpace I p)
  exact (hK.norm_le_bundle (F := E) (E := (TangentSpace I : M → Type _)) r).image_of_continuousOn
    ((continuousOn_riemannianExp_tangentBundle (I := I) (M := M)).mono fun z hz ↦
      hdom z.proj hz.1 z.snd hz.2)

/-- The natural domain of the Riemannian exponential map is open. -/
theorem isOpen_expDomain [T2Space M] (p : M) :
    IsOpen (expDomain I M p) := by
  rw [expDomain_eq_expDomain_leviCivitaConnection]
  exact (leviCivitaConnection I M).isOpen_expDomain p

/-- The Riemannian exponential map is smooth on its natural domain. -/
theorem contMDiffOn_riemannianExp [T2Space M] (p : M) :
    ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞
      (riemannianExp I M p) (expDomain I M p) := by
  rw [riemannianExp_eq_exp_leviCivitaConnection, expDomain_eq_expDomain_leviCivitaConnection]
  -- The general statement is on the model space `E`; read it on `T_p M` through the identification
  -- `tangentSpaceCastModel I p`.
  refine (((leviCivitaConnection I M).contMDiffOn_exp (n := ⊤) le_top p).comp
    ((tangentSpaceCastModel I p).toContinuousLinearMap.contMDiff (n := ∞)).contMDiffOn
    fun v hv ↦ ?_).congr fun v _ ↦ ?_
  · simpa only [mem_preimage, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hv
  · simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]

/-- The Riemannian exponential map is continuous on its natural domain. -/
theorem continuousOn_riemannianExp [T2Space M] (p : M) :
    ContinuousOn (riemannianExp I M p) (expDomain I M p) :=
  (contMDiffOn_riemannianExp (I := I) (M := M) p).continuousOn

/-- The Riemannian exponential map is smooth at every point of its natural domain. -/
theorem contMDiffAt_riemannianExp [T2Space M] {p : M}
    {v : TangentSpace I p} (hv : v ∈ expDomain I M p) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) v :=
  (contMDiffOn_riemannianExp (I := I) (M := M) p v hv).contMDiffAt
    (isOpen_expDomain (I := I) (M := M) p |>.mem_nhds hv)

/-- Chain rule for the exponential map in a frame: for a continuous linear map `L` into `T_p M`, the
derivative of `y ↦ exp_p (L y)` is that of `exp_p` at `L y`, composed with `L`. -/
theorem hasMFDerivAt_riemannianExp_comp_continuousLinearMap [T2Space M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : M} (L : F →L[ℝ] TangentSpace I p) {y : F}
    (hy : L y ∈ expDomain I M p) :
    HasMFDerivAt 𝓘(ℝ, F) I (fun y ↦ riemannianExp I M p (L y)) y
      ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (L y)).comp L) :=
  ((contMDiffAt_riemannianExp hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp y L.hasMFDerivAt

omit [I.Boundaryless] in
/-- The Riemannian exponential map read on the model space is that of the Levi-Civita
connection. -/
theorem exp_leviCivitaConnection_comp_tangentSpaceCastModel_symm (p : M) :
    (fun w : E ↦ (leviCivitaConnection I M).exp p ((tangentSpaceCastModel I p).symm w)) =
      riemannianExp I M p ∘ (tangentSpaceCastModel I p).symm := by
  rw [riemannianExp_eq_exp_leviCivitaConnection]
  rfl

/-- **The differential of the Riemannian exponential map** is that of the exponential map of the
Levi-Civita connection. -/
theorem mfderiv_riemannianExp_eq_mfderivExp [T2Space M] {p : M} {v : TangentSpace I p}
    (hv : v ∈ expDomain I M p) (w : TangentSpace I p) :
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w : E) =
      (leviCivitaConnection I M).mfderivExp p v w := by
  let L := tangentSpaceCastModel I p
  rw [expDomain_eq_expDomain_leviCivitaConnection] at hv
  have hcomp := ((leviCivitaConnection I M).mdifferentiableAt_exp hv).hasMFDerivAt.comp v
    (L.hasMFDerivAt (x := v))
  have heq : (fun w : E ↦ (leviCivitaConnection I M).exp p (L.symm w)) ∘ L =
      riemannianExp I M p := by
    rw [exp_leviCivitaConnection_comp_tangentSpaceCastModel_symm, Function.comp_assoc,
      L.symm_comp_self, Function.comp_id]
  rw [heq] at hcomp
  rw [hcomp.mfderiv, CovariantDerivative.mfderivExp_apply]
  -- What remains is `ContinuousLinearMap.comp_apply` for the composite with `L`. It does not apply
  -- as a rewrite rule, because the composite starts from the tangent space to `T_p M` at `v`, which
  -- is `T_p M` only after unfolding `TangentSpace`.
  rfl

/-- The Riemannian exponential map is a local diffeomorphism at a vector of its domain exactly when
the differential of the exponential map of the Levi-Civita connection is invertible there. -/
theorem isLocalDiffeomorphAt_riemannianExp_iff_isInvertible_mfderivExp [T2Space M] {p : M}
    {v : TangentSpace I p} (hv : v ∈ expDomain I M p) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) v ↔
      ((leviCivitaConnection I M).mfderivExp p v).IsInvertible := by
  let L := tangentSpaceCastModel I p
  constructor
  · intro h
    have hL : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) ∞ L.symm (L v) := by
      simpa only [ContinuousLinearEquiv.coe_toDiffeomorph] using
        L.symm.toDiffeomorph.isLocalDiffeomorph (L v)
    refine (leviCivitaConnection I M).isInvertible_mfderivExp_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) ?_
    rw [exp_leviCivitaConnection_comp_tangentSpaceCastModel_symm]
    exact IsLocalDiffeomorphAt.comp (hf := hL)
      (hg := by simpa only [L, ContinuousLinearEquiv.symm_apply_apply] using h)
  · intro h
    have hL : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, E) ∞ L v := by
      simpa only [ContinuousLinearEquiv.coe_toDiffeomorph] using
        L.toDiffeomorph.isLocalDiffeomorph v
    rw [expDomain_eq_expDomain_leviCivitaConnection] at hv
    have hloc := (leviCivitaConnection I M).isLocalDiffeomorphAt_exp (n := ⊤) le_top hv h
    rw [exp_leviCivitaConnection_comp_tangentSpaceCastModel_symm] at hloc
    have hcomp := IsLocalDiffeomorphAt.comp (hf := hL) (hg := hloc)
    rwa [Function.comp_assoc, L.symm_comp_self, Function.comp_id] at hcomp

/-- The velocity of the exponential image of a path is the differential of the exponential map
applied to the derivative of the path in the tangent space. -/
theorem curveVelocity_riemannianExp_comp [T2Space M]
    {p : M} {w : ℝ → TangentSpace I p} {w' : TangentSpace I p} {t : ℝ}
    (hw : HasDerivAt w w' t) (hwt : w t ∈ expDomain I M p) :
    curveVelocity I (riemannianExp I M p ∘ w) t =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (w t) w' :=
  ((contMDiffAt_riemannianExp hwt).mdifferentiableAt (by simp)).curveVelocity_comp_mfderiv hw

/-- The velocity of an affine curve through the exponential map is its differential in the
affine direction. -/
theorem curveVelocity_riemannianExp_add_smul [T2Space M]
    {p : M} {v w : TangentSpace I p} {u : ℝ} (hu : v + u • w ∈ expDomain I M p) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (v + s • w)) u =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (v + u • w) w := by
  have hdom := hu
  rw [expDomain_eq_expDomain_leviCivitaConnection] at hdom
  -- The two sides live in the fibres over the values of the two equal exponential maps; both
  -- fibres are `E`.
  refine Eq.trans ?_ (mfderiv_riemannianExp_eq_mfderivExp hu w).symm
  rw [riemannianExp_eq_exp_leviCivitaConnection]
  exact (leviCivitaConnection I M).curveVelocity_exp_add_smul hdom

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
  (contMDiffAt_riemannianExp (I := I) (M := M) hv).continuousAt

/-! ### The derivative at the origin -/

/-- **The differential of the exponential map at the origin** sends every tangent vector to
itself. -/
@[simp] theorem mfderiv_riemannianExp_apply_zero [T2Space M] (p : M)
    (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v = v := by
  rw [riemannianExp_eq_exp_leviCivitaConnection]
  -- `hasMFDerivAt_exp_zero` reads `T_p M` in the model space `E` through
  -- `tangentSpaceCastModel I p`; compose with that identification to read it on `T_p M`.
  let L := tangentSpaceCastModel I p
  have hexp : HasMFDerivAt 𝓘(ℝ, E) I (fun v : E ↦ (leviCivitaConnection I M).exp p (L.symm v))
      (L 0) L.symm.toContinuousLinearMap := by
    rw [map_zero]
    exact (leviCivitaConnection I M).hasMFDerivAt_exp_zero p
  have h := HasMFDerivAt.comp (f := L) 0 hexp (L.hasMFDerivAt (x := 0))
  have hfun : (fun v : E ↦ (leviCivitaConnection I M).exp p (L.symm v)) ∘ L =
      (leviCivitaConnection I M).exp p :=
    funext fun v ↦ by simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hfun] at h
  -- The differential is `L.symm ∘L L`, applied to `v` by the `rfl` lemma
  -- `ContinuousLinearMap.comp_apply`.
  exact (DFunLike.congr_fun h.mfderiv v).trans (L.symm_apply_apply v)

/-- The radial curve `s ↦ exp_p (s • v)` is smooth at time zero. -/
theorem contMDiffAt_riemannianExp_smul_zero [T2Space M] (p : M) (v : TangentSpace I p) :
    ContMDiffAt 𝓘(ℝ) I ∞ (fun s : ℝ ↦ riemannianExp I M p (s • v)) 0 := by
  have hlin : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (fun s : ℝ ↦ s • v) 0 :=
    (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt
  have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)
      ((0 : ℝ) • v) := by
    simpa only [zero_smul] using contMDiffAt_riemannianExp (zero_mem_expDomain p)
  exact hexp.comp (f := fun s : ℝ ↦ s • v) (g := riemannianExp I M p) 0 hlin

/-- The radial curve `s ↦ exp_p (s • v)` leaves `p` with velocity `v`. -/
@[simp] theorem curveVelocity_riemannianExp_smul_zero [T2Space M] (p : M) (v : TangentSpace I p) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) 0 = v := by
  rw [curveVelocity_riemannianExp_smul (by simp)]
  -- `mfderiv_congr_point` moves the base point of the differential from `0 • v` to `0`
  exact (DFunLike.congr_fun (mfderiv_congr_point (I := 𝓘(ℝ, TangentSpace I p)) (I' := I)
    (f := riemannianExp I M p) (zero_smul ℝ v)) v).trans (mfderiv_riemannianExp_apply_zero p v)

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
  exact ((contMDiffAt_riemannianExp (zero_mem_expDomain p)).mdifferentiableAt
    (by simp)).hasMFDerivAt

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
  have hsmooth := contMDiffAt_riemannianExp (I := I) (M := M) (zero_mem_expDomain p)
  have hcoord : ContDiffAt ℝ ∞
      (writtenInExtChartAt 𝓘(ℝ, TangentSpace I p) I 0 (riemannianExp I M p)) 0 := by
    have h := (contMDiffAt_iff.1 hsmooth).2.contDiffAt (by simp)
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_id, Function.id_def, riemannianExp_zero] using h
  apply hcoord.hasStrictFDerivAt
  · have h := (hasMFDerivAt_riemannianExp_zero (I := I) p).2
    rw [riemannianExp_zero] at h
    have h' : HasFDerivWithinAt
        (writtenInExtChartAt 𝓘(ℝ, TangentSpace I p) I 0 (riemannianExp I M p))
        ((tangentSpaceCastModel I p).toContinuousLinearMap.comp
          ((NormedSpace.fromTangentSpace (0 : TangentSpace I p)).toContinuousLinearMap.comp
            (tangentSpaceCastModel 𝓘(ℝ, TangentSpace I p) 0).symm.toContinuousLinearMap))
        Set.univ 0 := by
      simpa only [modelWithCornersSelf_coe, Set.range_id, ext_chart_model_space_apply] using h
    refine (h'.hasFDerivAt Filter.univ_mem).congr_fderiv ?_
    -- `NormedSpace.fromTangentSpace` is by definition `tangentSpaceCastModel` at a model space,
    -- so the two identifications of `TangentSpace 𝓘(ℝ, T_p M) 0` with `T_p M` cancel
    have hcancel :
        (NormedSpace.fromTangentSpace (0 : TangentSpace I p)).toContinuousLinearMap ∘L
          (tangentSpaceCastModel 𝓘(ℝ, TangentSpace I p) 0).symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (TangentSpace I p) :=
      (tangentSpaceCastModel 𝓘(ℝ, TangentSpace I p) 0).coe_comp_coe_symm
    rw [hcancel, ContinuousLinearMap.comp_id]
  · simp

/-- **The exponential map is a local diffeomorphism at the origin.** -/
theorem isLocalDiffeomorphAt_riemannianExp_zero [T2Space M] (p : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) 0 :=
  isLocalDiffeomorphAt_of_mfderiv_eq (contMDiffOn_riemannianExp (I := I) p)
    (isOpen_expDomain (I := I) p) (zero_mem_expDomain (I := I) p)
    BoundarylessManifold.isInteriorPoint (by simp)
    (mfderiv_riemannianExp_zero (I := I) p).symm

/-- A nonsingular exponential ball carries its canonical local diffeomorphism structure. -/
theorem isLocalDiffeomorphOn_riemannianExp_ball [T2Space M] {p : M} {R : ℝ}
    (hinj : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I 1 (riemannianExp I M p)
      (Metric.ball 0 R) := by
  have hdom := ball_subset_expDomain_of_injective_mfderiv_riemannianExp hinj
  intro v
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (((contMDiffOn_riemannianExp (I := I) p).of_le (by simp)).mono hdom)
    Metric.isOpen_ball v.property BoundarylessManifold.isInteriorPoint le_rfl
    (hinj v v.property) (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq

/-- The exponential restricted to a tangent ball with injective differential is a local
homeomorphism. -/
theorem isLocalHomeomorph_riemannianExp_ball [T2Space M] {p : M} {R : ℝ}
    (hinj : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    IsLocalHomeomorph ((Metric.ball (0 : TangentSpace I p) R).domRestrict (riemannianExp I M p)) :=
  (isLocalDiffeomorphOn_riemannianExp_ball hinj).isLocalHomeomorphOn
    |>.isLocalHomeomorph_domRestrict Metric.isOpen_ball

/-- Radial exponential curves that agree from zero through a positive time have equal
initial vectors. -/
theorem eq_of_eqOn_riemannianExp_smul [T2Space M]
    {p : M} {v w : TangentSpace I p} {b : ℝ} (hb : 0 < b)
    (h : EqOn (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (fun t : ℝ ↦ riemannianExp I M p (t • w)) (Icc 0 b)) : v = w := by
  obtain ⟨U, hU, hinj⟩ := (isLocalDiffeomorphAt_riemannianExp_zero (I := I) p).exists_mem_nhds_injOn
  have hsmall (x : TangentSpace I p) : ∀ᶠ t : ℝ in 𝓝 0, t • x ∈ U :=
    (continuous_id.smul continuous_const).continuousAt.eventually_mem (by simpa using hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hsmall v).and (hsmall w))
  let t := min ε b / 2
  have ht : 0 < t := half_pos (lt_min hε hb)
  have htt : t < min ε b := half_lt_self (lt_min hε hb)
  have htvw := hball t (mem_ball_zero_iff.mpr
    ((Real.norm_of_nonneg ht.le).trans_lt (htt.trans_le (min_le_left _ _))))
  exact smul_right_injective (TangentSpace I p) ht.ne' (hinj htvw.1 htvw.2
    (h ⟨ht.le, htt.le.trans (min_le_right _ _)⟩))

/-! ### Radial variations

The radial variation `F (u, t) = exp_p (t • (v + u • w))` of the geodesic `t ↦ exp_p (t • v)`
is the family of maximal geodesics leaving `p` with initial velocities `v + u • w`.  Its variation
field computes the differential of the exponential map, which is how that differential is identified
with Jacobi fields.  The statements are the case of the Levi-Civita connection in those for a
general connection, which are in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential.Differential`.

Each statement takes the variation as a function `F` together with its defining equation, rather
than as the explicit two-parameter formula.  The fibre in which a velocity vector lives is indexed
by the point of the curve, so rewriting a radial curve into the maximal geodesic it equals has to
reach the index as well; that is possible for `F u` and not for the formula, whose index appears
already evaluated. -/

section RadialVariation

open CovariantDerivative

variable [T2Space M] {p : M} {v w : TangentSpace I p} {F : ℝ → ℝ → M}

/-- Each radial curve of the variation is the maximal geodesic with the corresponding initial
velocity. -/
theorem radialVariation_eq_maximalGeodesic
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) (u : ℝ) :
    F u = maximalGeodesic I M p (v + u • w) := by
  rw [riemannianExp_eq_exp_leviCivitaConnection] at hF
  rw [maximalGeodesic_eq_maximalGeodesic_leviCivitaConnection]
  exact (leviCivitaConnection I M).radialVariation_eq_maximalGeodesic hF u

omit [I.Boundaryless] [T2Space M] in
/-- The central curve of the radial variation is the radial geodesic `t ↦ exp_p (t • v)`. -/
theorem radialVariation_zero (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) :
    F 0 = fun t : ℝ ↦ riemannianExp I M p (t • v) :=
  funext fun t ↦ by rw [hF, zero_smul, add_zero]

omit [I.Boundaryless] [T2Space M] in
/-- Every curve of the radial variation starts at `p`. -/
theorem radialVariation_apply_zero
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) (u : ℝ) : F u 0 = p := by
  rw [hF, zero_smul, riemannianExp_zero]

/-- The radial variation is smooth at every parameter pair whose radial vector lies in the natural
domain of the exponential map. -/
theorem contMDiffAt_radialVariation
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) {u t : ℝ}
    (hut : t • (v + u • w) ∈ expDomain I M p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, t) := by
  rw [riemannianExp_eq_exp_leviCivitaConnection] at hF
  rw [expDomain_eq_expDomain_leviCivitaConnection] at hut
  exact (leviCivitaConnection I M).contMDiffAt_radialVariation (n := ⊤) le_top hF hut

/-- A parameter of the maximal geodesic interval of `v` stays in the maximal geodesic interval of
`v + u • w` for all `u` near `0`. -/
theorem eventually_mem_geodesicInterval_add_smul {t : ℝ} (ht : t ∈ geodesicInterval I M p v) :
    ∀ᶠ u in 𝓝 (0 : ℝ), t ∈ geodesicInterval I M p (v + u • w) := by
  simp only [geodesicInterval_eq_geodesicInterval_leviCivitaConnection] at ht ⊢
  exact (leviCivitaConnection I M).eventually_mem_geodesicInterval_add_smul ht

/-- The covariant acceleration of a radial curve of the variation vanishes on its maximal
interval. -/
theorem acceleration_radialVariation_eq_zero
    (hF : ∀ u t : ℝ, F u t = riemannianExp I M p (t • (v + u • w))) {u t : ℝ}
    (ht : t ∈ geodesicInterval I M p (v + u • w)) :
    acceleration (leviCivitaConnection I M) (F u) t = 0 := by
  rw [riemannianExp_eq_exp_leviCivitaConnection] at hF
  rw [geodesicInterval_eq_geodesicInterval_leviCivitaConnection] at ht
  exact (leviCivitaConnection I M).acceleration_radialVariation_eq_zero hF ht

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
  -- The goal is stated in the fibre over `F 0 t`, while the differentials live in the fibres over
  -- the values at `t • v` of the two equal exponential maps; all three fibres are `E`.
  refine Eq.trans ?_ (mfderiv_riemannianExp_eq_mfderivExp
    (mem_geodesicInterval_iff_smul_mem_expDomain.mp ht) (t • w)).symm
  rw [riemannianExp_eq_exp_leviCivitaConnection] at hF
  rw [geodesicInterval_eq_geodesicInterval_leviCivitaConnection] at ht
  exact (leviCivitaConnection I M).variationField_radialVariation hF ht

end RadialVariation

/-! ### Regularity of the differential along a fixed direction -/

/-- The Riemannian norm of the differential of the exponential map, applied to a fixed tangent
vector `w` and evaluated along the line `r ↦ r • v`, is continuous at the centre. The norm is the
varying Riemannian tangent norm, rather than a fixed model-space norm. -/
theorem continuousAt_norm_angular_riemannianExp_zero [T2Space M] (p : M)
    (v w : TangentSpace I p) :
    ContinuousAt (fun r : ℝ ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) w‖) 0 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  have h := (contMDiffOn_riemannianExp (I := I) (M := M) p).continuousOn_norm_mfderiv
    (by simp) (isOpen_expDomain p) w
  have hz : (0 : TangentSpace I p) ∈ expDomain I M p := zero_mem_expDomain p
  have h0 := h.continuousAt ((isOpen_expDomain p).mem_nhds hz)
  have h0' : ContinuousAt (fun z : TangentSpace I p ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w‖)
      ((fun r : ℝ ↦ r • v) 0) := by simpa only [zero_smul] using h0
  exact h0'.comp (f := fun r : ℝ ↦ r • v) (x := 0)
    ((continuous_id.smul continuous_const :
    Continuous (fun r : ℝ ↦ r • v)).continuousAt)

/-- The squared Riemannian length of the differential of the exponential map, applied to a fixed
tangent vector `w`, is smooth on the exponential domain. -/
theorem contDiffOn_inner_angular_riemannianExp [T2Space M] (p : M) (w : TangentSpace I p) :
    ContDiffOn ℝ ∞ (fun z : TangentSpace I p ↦
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w))
      (expDomain I M p) :=
  (contMDiffOn_riemannianExp p).contDiffOn_inner_mfderiv (by simp)
    (isOpen_expDomain p) w w

/-! ### Restarting and reversing a radial geodesic -/

/-- The velocity of a maximal geodesic at a time in its interval is the radial differential
of the exponential map. -/
theorem curveVelocityWithin_maximalGeodesic_eq_mfderiv_riemannianExp_radial [T2Space M]
    {p : M} {v : TangentSpace I p} {t : ℝ} (ht : t ∈ geodesicInterval I M p v) :
    curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v := by
  rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht)]
  -- The fibres over the values of the geodesic and of the two exponential maps are all `E`.
  refine Eq.trans ?_ (mfderiv_riemannianExp_eq_mfderivExp
    (mem_geodesicInterval_iff_smul_mem_expDomain.mp ht) v).symm
  rw [geodesicInterval_eq_geodesicInterval_leviCivitaConnection] at ht
  rw [maximalGeodesic_eq_maximalGeodesic_leviCivitaConnection]
  exact (leviCivitaConnection I M).curveVelocity_maximalGeodesic ht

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

end Boundaryless

/-! ### Completeness at a point -/

variable (I M) in
/-- A Riemannian manifold is **geodesically complete at `p`** when every maximal geodesic leaving
`p` is defined for all time. -/
def IsGeodesicallyCompleteAt (p : M) : Prop :=
  ∀ v : TangentSpace I p, geodesicInterval I M p v = univ

/-- At a point where the manifold is geodesically complete, every maximal geodesic interval is
the whole real line. -/
theorem IsGeodesicallyCompleteAt.geodesicInterval_eq_univ {p : M}
    (hp : IsGeodesicallyCompleteAt I M p) (v : TangentSpace I p) :
    geodesicInterval I M p v = univ :=
  hp v

/-- **Unique geodesics from the exponential map.** If `M` is geodesically complete at `p` and `q` is
the exponential at `p` of exactly one tangent vector, then exactly one all-time geodesic passes
through `p` at the parameter `0` and through `q` at the parameter `1`. -/
theorem IsGeodesicallyCompleteAt.existsUnique_isGeodesicCurve [I.Boundaryless] [T2Space M] {p q : M}
    (hp : IsGeodesicallyCompleteAt I M p) (hq : ∃! v, riemannianExp I M p v = q) :
    ∃! γ : ℝ → M, IsGeodesicCurve I γ ∧ γ 0 = p ∧ γ 1 = q := by
  obtain ⟨v, hv, huniq⟩ := hq
  refine ⟨fun t ↦ riemannianExp I M p (t • v), ⟨?_, by simp, by simpa using hv⟩, ?_⟩
  · have h := (isGeodesicCurveOnFrom_riemannianExp_smul p v).isGeodesicCurveOn
    rwa [hp.geodesicInterval_eq_univ, isGeodesicCurveOn_univ] at h
  · rintro γ ⟨hγ, rfl, h1⟩
    have h (t : ℝ) : γ t = riemannianExp I M (γ 0) (t • curveVelocity I γ 0) := by
      simpa only [sub_zero] using hγ.eq_riemannianExp_sub_smul 0 t
    have hγv : curveVelocity I γ 0 = v := huniq _ (by rw [← h1, h 1, one_smul])
    exact funext fun t ↦ by rw [h t, hγv]

/-- **Completeness at a point via the exponential map.**  The exponential map at `p` is defined on
all of `T_p M` exactly when every geodesic leaving `p` is defined for all time. -/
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

/-- Failure of geodesic completeness supplies an initial velocity whose geodesic is undefined
at time `1`. -/
theorem not_isGeodesicallyCompleteAt_iff_exists_one_notMem_geodesicInterval {p : M} :
    ¬ IsGeodesicallyCompleteAt I M p ↔
      ∃ v : TangentSpace I p, (1 : ℝ) ∉ geodesicInterval I M p v := by
  simpa only [not_forall] using
    (isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval (I := I) (M := M)
      (p := p)).not

end TauCeti.Manifold

end
