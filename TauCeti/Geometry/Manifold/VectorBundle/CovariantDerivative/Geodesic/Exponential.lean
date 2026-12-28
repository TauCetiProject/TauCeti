/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Maximal
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The exponential map of a connection

The exponential map of a connection `∇` on the tangent bundle of `M` at a point `p` sends a tangent
vector `v` at `p` to the point `γ_v(1)` reached at time `1` by the geodesic with initial velocity
`v`. It is defined on the set of those `v` whose geodesic is defined at time `1`. For a `C¹`
connection on a smooth Hausdorff manifold without boundary this set is open and star-shaped about
`0`, by the rescaling law `γ_{c v}(t) = γ_v (c t)`, which also gives `exp_p (t v) = γ_v(t)`. On such
a manifold, for a `C^n` connection with `1 ≤ n ≤ ∞` the exponential map is `C^n` on its domain,
jointly in the base point, and its differential at `0 ∈ T_p M` is the identity of `T_p M`.

No metric enters, so there is no completeness criterion of Hopf-Rinow type here, and the domain can
be a proper subset of the tangent space.

## Main definitions

* `CovariantDerivative.expDomain`: the domain of the exponential map at a point.
* `CovariantDerivative.exp`: **the exponential map** at a point, with junk value the base point
  outside the domain.

## Main results

* `CovariantDerivative.exp_smul`: `exp_p (t v)` is the maximal geodesic of `v` at time `t`.
* `CovariantDerivative.starConvex_expDomain`: the domain is star-shaped about `0`.
* `CovariantDerivative.isOpen_setOfPred_mem_expDomain` and
  `CovariantDerivative.contMDiffOn_exp_tangentBundle`: **the exponential map** of a `C^n`
  connection **is `C^n` on an open subset of `TM`**, with
  `CovariantDerivative.isOpen_expDomain` and `CovariantDerivative.contMDiffOn_exp` the
  statements on a single tangent space.
* `CovariantDerivative.hasMFDerivAt_exp_zero`: **the differential of `exp_p` at `0` is the
  identity.**

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
-/

public section

open Bundle Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Definitions

variable [IsManifold I 2 M] (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  {p : M} {v : TangentSpace I p}

/-- **The domain of the exponential map** of `cov` at `p`: the tangent vectors at `p` whose maximal
geodesic is defined at time `1`. -/
protected def expDomain (p : M) : Set (TangentSpace I p) :=
  {v | (1 : ℝ) ∈ cov.geodesicInterval p v}

/-- **The exponential map** of the connection `cov` at `p`: the point reached at time `1` by the
maximal geodesic with the given initial velocity. Outside `CovariantDerivative.expDomain cov p` it
takes the junk value `p`. -/
protected def exp (p : M) (v : TangentSpace I p) : M :=
  cov.maximalGeodesic p v 1

/-- A vector lies in the domain of the exponential map exactly when its geodesic is defined at
time `1`. -/
protected theorem mem_expDomain_iff : v ∈ cov.expDomain p ↔ (1 : ℝ) ∈ cov.geodesicInterval p v :=
  Iff.rfl

/-- The exponential map is the maximal geodesic at time `1`. -/
theorem exp_def (p : M) (v : TangentSpace I p) : cov.exp p v = cov.maximalGeodesic p v 1 :=
  (rfl)

/-- Outside its domain the exponential map takes the base point as junk value. -/
@[simp]
theorem exp_of_notMem (hv : v ∉ cov.expDomain p) : cov.exp p v = p :=
  (cov.exp_def p v).trans (cov.maximalGeodesic_of_notMem (mt cov.mem_expDomain_iff.2 hv))

/-- The zero vector lies in the domain of the exponential map. -/
@[simp]
protected theorem zero_mem_expDomain (p : M) : (0 : TangentSpace I p) ∈ cov.expDomain p := by
  rw [CovariantDerivative.mem_expDomain_iff, CovariantDerivative.geodesicInterval_zero]
  exact mem_univ 1

end Definitions

variable [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov 1] {p : M} {v : TangentSpace I p} {t : ℝ}

omit [I.Boundaryless] in
/-- The exponential map sends the zero vector to the base point. -/
@[simp]
protected theorem exp_zero (p : M) : cov.exp p 0 = p := by
  rw [exp_def, CovariantDerivative.maximalGeodesic_zero_velocity]

/-! ### The exponential map along a ray -/

/-- The multiple `t v` lies in the domain of the exponential map exactly when the geodesic with
initial velocity `v` is defined at time `t`. -/
@[simp]
theorem smul_mem_expDomain_iff : t • v ∈ cov.expDomain p ↔ t ∈ cov.geodesicInterval p v := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [CovariantDerivative.mem_expDomain_iff, cov.mem_geodesicInterval_smul_iff ht, mul_one]

/-- **The exponential map along a ray is the geodesic**: `exp_p (t v) = γ_v(t)` for every real `t`,
both sides being the junk value `p` when the geodesic is not defined at time `t`. -/
protected theorem exp_smul (p : M) (v : TangentSpace I p) (t : ℝ) :
    cov.exp p (t • v) = cov.maximalGeodesic p v t := by
  rw [exp_def, CovariantDerivative.maximalGeodesic_smul, mul_one]

/-- The radial curve `t ↦ exp_p (t v)` is a geodesic on the maximal interval of `v`. -/
theorem isGeodesicOn_exp_smul (p : M) (v : TangentSpace I p) :
    cov.IsGeodesicOn (fun t : ℝ ↦ cov.exp p (t • v)) (cov.geodesicInterval p v) := by
  simpa only [CovariantDerivative.exp_smul] using cov.isGeodesicOn_maximalGeodesic p v

/-- **The domain of the exponential map is star-shaped** about the zero vector. -/
protected theorem starConvex_expDomain (p : M) :
    StarConvex ℝ (0 : TangentSpace I p) (cov.expDomain p) := by
  intro v hv a b ha hb hab
  rw [smul_zero, zero_add, smul_mem_expDomain_iff]
  exact (cov.ordConnected_geodesicInterval p v).out (cov.zero_mem_geodesicInterval p v)
    (cov.mem_expDomain_iff.1 hv) ⟨hb, by linarith⟩

/-! ### Regularity -/

/-- **The domain of the exponential map is open in the tangent bundle.** -/
protected theorem isOpen_setOfPred_mem_expDomain :
    IsOpen {z : TangentBundle I M | z.snd ∈ cov.expDomain z.proj} := by
  simp only [CovariantDerivative.mem_expDomain_iff]
  exact cov.isOpen_setOfPred_mem_geodesicInterval.preimage (continuous_id.prodMk continuous_const)

omit [ContMDiffCovariantDerivative cov 1] in
/-- **The exponential map of a `C^n` connection is `C^n`** on its open domain in the tangent bundle,
jointly in the base point and the vector, for `1 ≤ n ≤ ∞`. -/
protected theorem contMDiffOn_exp_tangentBundle {n : ℕ∞} (hn : 1 ≤ n)
    [ContMDiffCovariantDerivative cov n] :
    ContMDiffOn I.tangent I n (fun z : TangentBundle I M ↦ cov.exp z.proj z.snd)
      {z | z.snd ∈ cov.expDomain z.proj} :=
  ((cov.contMDiffOn_maximalGeodesic hn).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    fun _ hz ↦ cov.mem_expDomain_iff.1 hz).congr fun z _ ↦ cov.exp_def z.proj z.snd

/-- The domain of the exponential map at a point is open in the tangent space. -/
protected theorem isOpen_expDomain (p : M) : IsOpen (cov.expDomain p) :=
  cov.isOpen_setOfPred_mem_expDomain.preimage
    (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p)

/-- The domain of the exponential map at a point is a neighbourhood of the zero vector. -/
theorem expDomain_mem_nhds_zero (p : M) : cov.expDomain p ∈ 𝓝 (0 : TangentSpace I p) :=
  (cov.isOpen_expDomain p).mem_nhds (cov.zero_mem_expDomain p)

omit [ContMDiffCovariantDerivative cov 1] in
/-- The exponential map at a point of a `C^n` connection is `C^n` on its open domain in the tangent
space, for `1 ≤ n ≤ ∞`. The tangent space at `p` carries no distinguished norm here, so it is
parametrized by the model space `E` through `tangentSpaceCastModel`. -/
protected theorem contMDiffOn_exp {n : ℕ∞} (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (p : M) :
    ContMDiffOn 𝓘(ℝ, E) I n (fun v : E ↦ cov.exp p ((tangentSpaceCastModel I p).symm v))
      ((tangentSpaceCastModel I p).symm ⁻¹' cov.expDomain p) := by
  have hinitial : ContMDiff 𝓘(ℝ, E) I.tangent n
      (fun v : E ↦ TotalSpace.mk' E p ((tangentSpaceCastModel I p).symm v)) :=
    contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := n) contMDiff_id p
  exact (cov.contMDiffOn_exp_tangentBundle hn).comp hinitial.contMDiffOn fun _ hv ↦ hv

/-- The exponential map, read on the model space, is differentiable on its domain. -/
theorem mdifferentiableAt_exp (hv : v ∈ cov.expDomain p) :
    MDifferentiableAt 𝓘(ℝ, E) I (fun w : E ↦ cov.exp p ((tangentSpaceCastModel I p).symm w))
      (tangentSpaceCastModel I p v) :=
  ((cov.contMDiffOn_exp (n := 1) le_rfl p).contMDiffAt
    (((cov.isOpen_expDomain p).preimage (tangentSpaceCastModel I p).symm.continuous).mem_nhds
      (by simpa using hv))).mdifferentiableAt one_ne_zero

/-- The exponential map is continuous on its domain. -/
protected theorem continuousOn_exp (p : M) : ContinuousOn (cov.exp p) (cov.expDomain p) := by
  have h := (cov.contMDiffOn_exp (n := 1) le_rfl p).continuousOn.comp
    (tangentSpaceCastModel I p).continuous.continuousOn (s := cov.expDomain p)
    fun v hv ↦ by simpa using hv
  exact h.congr fun v _ ↦ by simp

/-! ### The differential at the origin -/

/-- **The differential of `exp_p` at the origin is the identity** of `T_p M`: read in the model
space `E` through the identification `tangentSpaceCastModel` of `T_p M` with `E`,
the differential of the exponential map at `0` is that identification. -/
theorem hasMFDerivAt_exp_zero (p : M) :
    HasMFDerivAt 𝓘(ℝ, E) I (fun v : E ↦ cov.exp p ((tangentSpaceCastModel I p).symm v)) 0
      (tangentSpaceCastModel I p).symm.toContinuousLinearMap := by
  let L := (tangentSpaceCastModel I p).symm
  have hd : MDifferentiableAt 𝓘(ℝ, E) I (fun v : E ↦ cov.exp p (L v)) 0 := by
    refine ((cov.contMDiffOn_exp le_rfl p).contMDiffAt ?_).mdifferentiableAt one_ne_zero
    exact ((cov.isOpen_expDomain p).preimage L.continuous).mem_nhds (by simp [L])
  -- Along the ray through `v`, the exponential map is the geodesic with initial velocity `v`.
  have key (v : E) : mfderiv 𝓘(ℝ, E) I (fun v : E ↦ cov.exp p (L v)) 0 v = L v := by
    have hray : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hcurve : (fun v : E ↦ cov.exp p (L v)) ∘ (fun t : ℝ ↦ t • v) =
        cov.maximalGeodesic p (L v) := by
      funext t
      rw [Function.comp_apply, map_smul, CovariantDerivative.exp_smul]
    have h := MDifferentiableAt.curveVelocity_comp_mfderiv
      (f := fun v : E ↦ cov.exp p (L v)) (by rwa [zero_smul]) hray
    rw [hcurve] at h
    -- Move the base point of the differential from `0 • v` to `0`.
    have hpoint := DFunLike.congr_fun (mfderiv_congr_point (I := 𝓘(ℝ, E)) (I' := I)
      (f := fun v : E ↦ cov.exp p (L v)) (zero_smul ℝ v)) v
    exact (hpoint.symm.trans h.symm).trans (cov.curveVelocity_maximalGeodesic_zero p (L v))
  have hL : mfderiv 𝓘(ℝ, E) I (fun v : E ↦ cov.exp p (L v)) 0 = L.toContinuousLinearMap :=
    ContinuousLinearMap.ext key
  rw [← hL]
  exact hd.hasMFDerivAt

end CovariantDerivative

end
