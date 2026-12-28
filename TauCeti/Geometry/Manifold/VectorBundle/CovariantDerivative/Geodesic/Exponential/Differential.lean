/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential

/-!
# The differential of the exponential map of a connection

Let `∇` be a connection on the tangent bundle of `M`. The differential of its exponential map
`exp_p` at a vector `v` of `T_p M` is a linear map `d(exp_p)_v : T_p M → T_{exp_p v} M`. The tangent
space `T_p M` carries no distinguished norm, so `exp_p` is differentiated on the model space `E`,
through the identification `tangentSpaceCastModel`; `CovariantDerivative.mfderivExp` is the
resulting map, with both identifications undone.

For a `C¹` connection on a smooth Hausdorff manifold without boundary, `d(exp_p)_v w` is the
velocity at `0` of `s ↦ exp_p (v + s w)`, and `d(exp_p)_{t v} v` is the velocity at time `t` of the
geodesic with initial velocity `v`. Where the differential is invertible, the exponential map of a
`C^n` connection is a local diffeomorphism of class `C^n`.

The radial variation `F u t = exp_p (t (v + u w))` of the geodesic `t ↦ exp_p (t v)` consists of
geodesics, and its variation field is `t ↦ d(exp_p)_{t v} (t w)`. Statements about it take `F`
together with its defining equation, since the fibre containing a velocity vector is indexed by a
point of the curve and has to be rewritten with it.

## Main definitions

* `CovariantDerivative.mfderivExp`: **the differential of the exponential map.**

## Main results

* `CovariantDerivative.curveVelocity_exp_add_smul`: `d(exp_p)_{v + u w} w` as a velocity.
* `CovariantDerivative.curveVelocity_maximalGeodesic`: the velocity of a geodesic is the radial
  differential of the exponential map.
* `CovariantDerivative.mfderivExp_zero`: the differential at the origin is the identity.
* `CovariantDerivative.isLocalDiffeomorphAt_exp`: the exponential map is a local diffeomorphism
  where its differential is invertible.
* `CovariantDerivative.contMDiffAt_radialVariation` and
  `CovariantDerivative.eventually_acceleration_radialVariation_eq_zero`: the radial variation is a
  family of geodesics, as regular as the connection.
* `CovariantDerivative.variationField_radialVariation`: the variation field of the radial variation.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
* https://github.com/frenzymath/lean-eval-submissions and
  https://github.com/frenzymath/PoincareConjecture: the statements and proofs about velocities
  through the exponential map and about radial variations generalize to an arbitrary connection
  arguments for the Riemannian exponential map which draw on these repositories.
-/

public section

open Bundle Set
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Definition

variable [IsManifold I 2 M] (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- **The differential of the exponential map** `exp_p` at `v`, as a linear map from `T_p M` to the
tangent space at `exp_p v`. The exponential map is differentiated on the model space `E`, to which
`T_p M` is identified by `tangentSpaceCastModel`. -/
protected def mfderivExp (p : M) (v : TangentSpace I p) :
    TangentSpace I p →L[ℝ] TangentSpace I (cov.exp p v) :=
  (mfderiv 𝓘(ℝ, E) I (fun w : E ↦ cov.exp p ((tangentSpaceCastModel I p).symm w))
    (tangentSpaceCastModel I p v)).comp (tangentSpaceCastModel I p).toContinuousLinearMap

/-- The differential of the exponential map is computed on the model space. -/
theorem mfderivExp_apply (p : M) (v w : TangentSpace I p) :
    cov.mfderivExp p v w =
      mfderiv 𝓘(ℝ, E) I (fun w : E ↦ cov.exp p ((tangentSpaceCastModel I p).symm w))
        (tangentSpaceCastModel I p v) (tangentSpaceCastModel I p w) :=
  (rfl)

/-- Where the exponential map is a local diffeomorphism, its differential is invertible. -/
theorem isInvertible_mfderivExp_of_isLocalDiffeomorphAt {p : M} {v : TangentSpace I p}
    {n : ℕ∞ω} (hn : n ≠ 0)
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, E) I n
      (fun w : E ↦ cov.exp p ((tangentSpaceCastModel I p).symm w))
      (tangentSpaceCastModel I p v)) :
    (cov.mfderivExp p v).IsInvertible :=
  -- By definition `mfderivExp` is the composite of the differential with `tangentSpaceCastModel`.
  (h.isInvertible_mfderiv hn).comp ContinuousLinearMap.isInvertible_equiv

end Definition

variable [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov 1] {p : M} {v w : TangentSpace I p} {t : ℝ}

/-- The exponential map is differentiable along the affine line `s ↦ v + s w` of the tangent space,
as long as the line stays in the domain. -/
theorem mdifferentiableAt_exp_add_smul {u : ℝ} (hu : v + u • w ∈ cov.expDomain p) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ cov.exp p (v + s • w)) u := by
  let L := tangentSpaceCastModel I p
  have hline : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ ↦ L (v + s • w)) u := by
    simp only [map_add, map_smul]
    exact (by fun_prop : DifferentiableAt ℝ (fun s : ℝ ↦ L v + s • L w) u).mdifferentiableAt
  refine ((cov.mdifferentiableAt_exp hu).comp u hline).congr_of_eventuallyEq
    (.of_forall fun s ↦ ?_)
  rw [Function.comp_apply, L.symm_apply_apply]

/-- **The differential of the exponential map as a velocity**: `d(exp_p)_{v + u w} w` is the
velocity at time `u` of the curve `s ↦ exp_p (v + s w)`. -/
theorem curveVelocity_exp_add_smul {u : ℝ} (hu : v + u • w ∈ cov.expDomain p) :
    curveVelocity I (fun s : ℝ ↦ cov.exp p (v + s • w)) u = cov.mfderivExp p (v + u • w) w := by
  let L := tangentSpaceCastModel I p
  have hline : HasDerivAt (fun s : ℝ ↦ L (v + s • w)) (L w) u := by
    simpa using ((hasDerivAt_id u).smul_const (L w)).const_add (L v)
  have h := MDifferentiableAt.curveVelocity_comp_mfderiv
    (f := fun w : E ↦ cov.exp p (L.symm w)) (cov.mdifferentiableAt_exp hu) hline
  have hcurve : (fun w : E ↦ cov.exp p (L.symm w)) ∘ (fun s : ℝ ↦ L (v + s • w)) =
      fun s : ℝ ↦ cov.exp p (v + s • w) :=
    funext fun s ↦ by rw [Function.comp_apply, L.symm_apply_apply]
  rw [hcurve] at h
  rw [mfderivExp_apply]
  -- `h` has the tangent space at `exp_p (L.symm (L (v + u w)))` for that at `exp_p (v + u w)`; both
  -- are the model space.
  exact h

/-- **The velocity of a geodesic is the radial differential of the exponential map**:
`γ_v'(t) = d(exp_p)_{t v} v`. -/
theorem curveVelocity_maximalGeodesic (ht : t ∈ cov.geodesicInterval p v) :
    curveVelocity I (cov.maximalGeodesic p v) t = cov.mfderivExp p (t • v) v := by
  have h := cov.curveVelocity_exp_add_smul (v := 0) (w := v) (u := t)
    (by rwa [zero_add, smul_mem_expDomain_iff])
  have hcurve : (fun s : ℝ ↦ cov.exp p (0 + s • v)) = cov.maximalGeodesic p v :=
    funext fun s ↦ by rw [zero_add, CovariantDerivative.exp_smul]
  rwa [hcurve, zero_add] at h

/-- The differential of `exp_p` at the origin is the identity of `T_p M`. -/
@[simp]
theorem mfderivExp_zero (p : M) (v : TangentSpace I p) : cov.mfderivExp p 0 v = v := by
  rw [mfderivExp_apply, map_zero, (cov.hasMFDerivAt_exp_zero p).mfderiv]
  -- The tangent spaces at `exp_p 0` and at `p` are both the model space.
  exact (tangentSpaceCastModel I p).symm_apply_apply v

/-- The differential of `exp_p` at the origin is invertible. -/
theorem isInvertible_mfderivExp_zero (p : M) : (cov.mfderivExp p 0).IsInvertible :=
  -- The tangent spaces at `exp_p 0` and at `p` are both the model space.
  ⟨(ContinuousLinearEquiv.refl ℝ (TangentSpace I p) :),
    ContinuousLinearMap.ext fun v ↦ (cov.mfderivExp_zero p v).symm⟩

/-! ### Local inversion -/

omit [ContMDiffCovariantDerivative cov 1] in
/-- **The exponential map of a `C^n` connection is a `C^n` local diffeomorphism** at every vector
of its domain at which its differential is invertible, for `1 ≤ n ≤ ∞`. -/
theorem isLocalDiffeomorphAt_exp {n : ℕ∞} (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (hv : v ∈ cov.expDomain p) (h : (cov.mfderivExp p v).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I n
      (fun w : E ↦ cov.exp p ((tangentSpaceCastModel I p).symm w))
      (tangentSpaceCastModel I p v) := by
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov n).one_of_one_le hn
  obtain ⟨e, he⟩ := h
  refine isLocalDiffeomorphAt_of_mfderiv_eq (cov.contMDiffOn_exp hn p)
    ((cov.isOpen_expDomain p).preimage (tangentSpaceCastModel I p).symm.continuous)
    (by simpa using hv) BoundarylessManifold.isInteriorPoint (mod_cast hn)
    (e := (tangentSpaceCastModel I p).symm.trans e) (ContinuousLinearMap.ext fun w ↦ ?_)
  -- The tangent spaces at `exp_p v` and at `exp_p (L.symm (L v))`, for `L = tangentSpaceCastModel`,
  -- are both the model space.
  exact ((DFunLike.congr_fun he ((tangentSpaceCastModel I p).symm w)).trans
    (cov.mfderivExp_apply p v _)).trans
      (congrArg _ ((tangentSpaceCastModel I p).apply_symm_apply w))

/-! ### Radial variations -/

section RadialVariation

variable {F : ℝ → ℝ → M}

/-- Each curve of the radial variation is a maximal geodesic. -/
protected theorem radialVariation_eq_maximalGeodesic
    (hF : ∀ u t : ℝ, F u t = cov.exp p (t • (v + u • w))) (u : ℝ) :
    F u = cov.maximalGeodesic p (v + u • w) :=
  funext fun t ↦ (hF u t).trans (cov.exp_smul p (v + u • w) t)

omit [ContMDiffCovariantDerivative cov 1] in
/-- The radial variation is as regular as the connection, wherever the exponential map is
defined. -/
protected theorem contMDiffAt_radialVariation {n : ℕ∞} (hn : 1 ≤ n)
    [ContMDiffCovariantDerivative cov n]
    (hF : ∀ u t : ℝ, F u t = cov.exp p (t • (v + u • w))) {u t : ℝ}
    (hut : t • (v + u • w) ∈ cov.expDomain p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, t) := by
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov n).one_of_one_le hn
  let L := tangentSpaceCastModel I p
  have hinput : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) n
      (fun z : ℝ × ℝ ↦ z.2 • (L v + z.1 • L w)) (u, t) :=
    (contMDiff_iff_contDiff.mpr
      (by fun_prop : ContDiff ℝ n fun z : ℝ × ℝ ↦ z.2 • (L v + z.1 • L w))).contMDiffAt
  have hexp : ContMDiffAt 𝓘(ℝ, E) I n (fun w : E ↦ cov.exp p (L.symm w))
      (t • (L v + u • L w)) :=
    (cov.contMDiffOn_exp hn p).contMDiffAt
      (((cov.isOpen_expDomain p).preimage L.symm.continuous).mem_nhds (by simpa using hut))
  refine (hexp.comp (u, t) hinput).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  simp only [hF, Function.comp_apply, map_smul, map_add, L.symm_apply_apply]

/-- A time of the maximal geodesic interval of `v` stays in the maximal geodesic interval of
`v + u w` for all `u` near `0`. -/
protected theorem eventually_mem_geodesicInterval_add_smul (ht : t ∈ cov.geodesicInterval p v) :
    ∀ᶠ u in 𝓝 (0 : ℝ), t ∈ cov.geodesicInterval p (v + u • w) := by
  have hcont : Continuous fun u : ℝ ↦ t • (v + u • w) := by fun_prop
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    ((cov.isOpen_expDomain p).mem_nhds (by simpa using ht))] with u hu
    using cov.smul_mem_expDomain_iff.1 hu

/-- The covariant acceleration of each curve of the radial variation vanishes on its maximal
interval. -/
protected theorem acceleration_radialVariation_eq_zero
    (hF : ∀ u t : ℝ, F u t = cov.exp p (t • (v + u • w))) {u : ℝ}
    (ht : t ∈ cov.geodesicInterval p (v + u • w)) : acceleration cov (F u) t = 0 := by
  rw [cov.radialVariation_eq_maximalGeodesic hF u]
  exact ((isGeodesicOn_iff_of_isOpen (cov.isOpen_geodesicInterval p _)).1
    (cov.isGeodesicOn_maximalGeodesic p _)).2 t ht

/-- At a time of the central geodesic, the curves of the radial variation near the central one have
vanishing covariant acceleration. -/
protected theorem eventually_acceleration_radialVariation_eq_zero
    (hF : ∀ u t : ℝ, F u t = cov.exp p (t • (v + u • w))) (ht : t ∈ cov.geodesicInterval p v) :
    ∀ᶠ u in 𝓝 (0 : ℝ), acceleration cov (F u) t = 0 :=
  (cov.eventually_mem_geodesicInterval_add_smul ht).mono fun _ hu ↦
    cov.acceleration_radialVariation_eq_zero hF hu

/-- **The variation field of the radial variation** at time `t` is `d(exp_p)_{t v} (t w)`. -/
protected theorem variationField_radialVariation
    (hF : ∀ u t : ℝ, F u t = cov.exp p (t • (v + u • w))) (ht : t ∈ cov.geodesicInterval p v) :
    variationField I F t = cov.mfderivExp p (t • v) (t • w) := by
  have hcurve : (fun u ↦ F u t) = fun u ↦ cov.exp p (t • v + u • t • w) :=
    funext fun u ↦ by rw [hF, smul_add, smul_comm t u w]
  -- The two sides live in the tangent spaces at `F 0 t` and at `exp_p (t v)`, both of which are the
  -- model space.
  rw [variationField_apply, hcurve, cov.curveVelocity_exp_add_smul (by simpa using ht), zero_smul,
    add_zero]

end RadialVariation

end CovariantDerivative

end
