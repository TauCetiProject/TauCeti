/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Regularity
public import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Peano
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.Order.Interval.Basic

/-!
# Maximal geodesics and the geodesic flow of a connection

Let `∇` be a connection on the tangent bundle of a manifold `M`. The maximal geodesic of `∇` with
initial point `p` and initial velocity `v` is the projection to `M` of the maximal integral curve
of the geodesic spray `CovariantDerivative.geodesicSpray` through `(p, v)`, and its interval of
definition is the maximal interval of that integral curve. Both definitions make sense for every
connection. For a connection with a locally Lipschitz spray on a Hausdorff manifold of class `C²`,
possibly with boundary, the curve is a geodesic on its interval, and every geodesic with the same
initial data on an open interval around `0` is a restriction of it. This covers `C¹` connections on
smooth manifolds
(`CovariantDerivative.contMDiffHolder_zero_one_geodesicSpray_of_contMDiffCovariantDerivative`), and
connections whose Christoffel maps are only locally Lipschitz
(`CovariantDerivative.contMDiffHolder_zero_one_geodesicSpray`), for which the spray need not be
`C¹`. The intended example is the Levi-Civita connection of a metric of class `C^{1,1}`; that its
Christoffel maps are locally Lipschitz is not proved here.
Local existence of geodesics needs only a continuous spray on a manifold of class `C²` without
boundary, by Peano's theorem, and uniqueness only a spray that is locally Lipschitz along the
velocity lift of one of the two geodesics, on a Hausdorff manifold of class `C²`.

For a `C¹` connection on a smooth Hausdorff manifold, the geodesics assemble into a flow on `TM`
satisfying the flow law on its domain. When the manifold is moreover boundaryless, the domain is
open in `TM × ℝ`, the flow is `C^n` for a `C^n` connection with `1 ≤ n ≤ ∞`, and, by homogeneity of
the geodesic equation, scaling the initial velocity scales time: `γ_{c v}(t) = γ_v (c t)` for all
real `c` and `t`.

No metric appears, so the results apply to the Levi-Civita connection of a pseudo-Riemannian metric
of any signature. Their `ContMDiffCovariantDerivative` hypothesis is then discharged by the theorem
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.contMDiffCovariantDerivative`,
introduced locally with `have`.

## Main definitions

* `CovariantDerivative.geodesicInterval`: the maximal interval of definition of the geodesic with
  given initial data.
* `CovariantDerivative.maximalGeodesic`: **the maximal geodesic** with given initial data, with
  junk value the initial point outside its interval.

## Main results

* `CovariantDerivative.exists_isGeodesicOn_Ioo_of_continuous_geodesicSpray` and
  `CovariantDerivative.exists_isGeodesicOn_Ioo`: **local existence of geodesics** with prescribed
  initial data, for a continuous spray or a continuous connection.
* In the namespace `CovariantDerivative`,
  `IsGeodesicOn.eqOn_of_curveVelocityLiftWithin_eq_of_contMDiffHolderAt_geodesicSpray`, with its
  `C¹` cases
  `CovariantDerivative.IsGeodesicOn.eqOn_of_curveVelocityLiftWithin_eq_of_contMDiff_geodesicSpray`
  and `CovariantDerivative.IsGeodesicOn.eqOn_of_curveVelocityLiftWithin_eq`: **uniqueness of
  geodesics** of a connection whose spray is locally Lipschitz along the velocity lift of the first
  geodesic, on a preconnected parameter set whose endpoints may belong to it.
* `CovariantDerivative.isGeodesicOn_maximalGeodesic_of_contMDiffHolder_geodesicSpray` and
  `CovariantDerivative.curveVelocityLift_maximalGeodesic_zero_of_contMDiffHolder_geodesicSpray`:
  for a locally Lipschitz spray, **the maximal geodesic is a geodesic, with the prescribed initial
  data on a manifold without boundary**. By
  `CovariantDerivative.IsGeodesicOn.eqOn_maximalGeodesic_of_contMDiffHolderAt_geodesicSpray`, **it
  extends every geodesic with the same initial data** on an open interval containing `0` along whose
  velocity lift the spray is locally Lipschitz. `CovariantDerivative.isGeodesicOn_maximalGeodesic`
  and `CovariantDerivative.IsGeodesicOn.eqOn_maximalGeodesic` are the case of a `C¹` connection.
* `CovariantDerivative.zero_mem_geodesicInterval_of_continuous_geodesicSpray`: on a manifold
  without boundary, the maximal interval of a geodesic of a connection with a continuous spray
  contains `0`.
* `CovariantDerivative.mem_geodesicInterval_iff`: the maximal interval is the union of the open
  intervals on which there is a geodesic with the given initial data.
* `CovariantDerivative.isOpen_setOfPred_mem_geodesicInterval` and
  `CovariantDerivative.contMDiffOn_maximalGeodesic`: **the geodesic flow** has open domain and is
  `C^n` there.
* `CovariantDerivative.maximalGeodesic_add`: the flow law.
* `CovariantDerivative.mem_geodesicInterval_smul_iff` and
  `CovariantDerivative.maximalGeodesic_smul`: **the rescaling law.**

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

/-- **The maximal interval of a geodesic**: the maximal interval of definition of the integral
curve of the geodesic spray of `cov` through `(p, v)`. For a `C¹` connection on a smooth Hausdorff
manifold without boundary it is the union of the open intervals around `0` carrying a geodesic with
initial point `p` and initial velocity `v`; see `CovariantDerivative.mem_geodesicInterval_iff`. -/
protected def geodesicInterval (p : M) (v : TangentSpace I p) : Set ℝ :=
  maximalIntegralCurveInterval cov.geodesicSpray (TotalSpace.mk' E p v)

/-- **The maximal geodesic** of the connection `cov` with initial point `p` and initial velocity
`v`: the projection to `M` of the maximal integral curve of the geodesic spray through `(p, v)`.
Outside `CovariantDerivative.geodesicInterval cov p v` it takes the junk value `p`. -/
protected def maximalGeodesic (p : M) (v : TangentSpace I p) (t : ℝ) : M :=
  (maximalIntegralCurve cov.geodesicSpray (TotalSpace.mk' E p v) t).proj

/-- The maximal interval of a geodesic is that of the integral curve of the spray. -/
theorem geodesicInterval_def (p : M) (v : TangentSpace I p) :
    cov.geodesicInterval p v =
      maximalIntegralCurveInterval cov.geodesicSpray (TotalSpace.mk' E p v) :=
  (rfl)

/-- The maximal geodesic is the projection of the maximal integral curve of the spray. -/
protected theorem maximalGeodesic_def (p : M) (v : TangentSpace I p) (t : ℝ) :
    cov.maximalGeodesic p v t =
      (maximalIntegralCurve cov.geodesicSpray (TotalSpace.mk' E p v) t).proj :=
  (rfl)

/-- The maximal interval of a geodesic is open. -/
protected theorem isOpen_geodesicInterval (p : M) (v : TangentSpace I p) :
    IsOpen (cov.geodesicInterval p v) :=
  isOpen_maximalIntegralCurveInterval

/-- The maximal interval of a geodesic is order-connected. -/
protected theorem ordConnected_geodesicInterval (p : M) (v : TangentSpace I p) :
    (cov.geodesicInterval p v).OrdConnected :=
  ordConnected_maximalIntegralCurveInterval

/-- The maximal interval of a geodesic is preconnected. -/
protected theorem isPreconnected_geodesicInterval (p : M) (v : TangentSpace I p) :
    IsPreconnected (cov.geodesicInterval p v) :=
  isPreconnected_maximalIntegralCurveInterval

/-- Outside its interval of definition the maximal geodesic takes its initial point as junk
value. -/
@[simp]
theorem maximalGeodesic_of_notMem {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∉ cov.geodesicInterval p v) : cov.maximalGeodesic p v t = p := by
  rw [CovariantDerivative.maximalGeodesic_def, maximalIntegralCurve_eq_of_not_mem ht]

/-- The maximal geodesic starts at its initial point. -/
@[simp]
protected theorem maximalGeodesic_zero (p : M) (v : TangentSpace I p) :
    cov.maximalGeodesic p v 0 = p := by
  rw [CovariantDerivative.maximalGeodesic_def, maximalIntegralCurve_zero]

end Definitions

section Extension

variable [IsManifold I 2 M] {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ} {p : M} {v : TangentSpace I p}

/-- The velocity lift of a geodesic on an open interval, as an integral curve of the spray with the
prescribed initial value. -/
private theorem IsGeodesicOn.isMIntegralCurveOn_and_eq (hγ : cov.IsGeodesicOn γ (Ioo a b))
    (h0 : (0 : ℝ) ∈ Ioo a b) (hv : curveVelocityLift I γ 0 = TotalSpace.mk' E p v) :
    IsMIntegralCurveOn (curveVelocityLiftWithin I γ (Ioo a b)) cov.geodesicSpray (Ioo a b) ∧
      curveVelocityLiftWithin I γ (Ioo a b) 0 = TotalSpace.mk' E p v :=
  ⟨(cov.isMIntegralCurveOn_curveVelocityLiftWithin_iff hγ.uniqueDiffOn hγ.contMDiffOn).2 hγ,
    (curveVelocityLiftWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0)).trans hv⟩

/-- An open interval around `0` carrying a geodesic with initial data `(p, v)` is contained in the
maximal interval. -/
theorem IsGeodesicOn.subset_geodesicInterval (hγ : cov.IsGeodesicOn γ (Ioo a b))
    (h0 : (0 : ℝ) ∈ Ioo a b) (hv : curveVelocityLift I γ 0 = TotalSpace.mk' E p v) :
    Ioo a b ⊆ cov.geodesicInterval p v :=
  have h := hγ.isMIntegralCurveOn_and_eq h0 hv
  h.1.subset_maximalIntegralCurveInterval h0 h.2

/-- A geodesic defined for all time has all of `ℝ` as its maximal interval. -/
theorem IsGeodesicOn.geodesicInterval_eq_univ (hγ : cov.IsGeodesicOn γ univ)
    (hv : curveVelocityLift I γ 0 = TotalSpace.mk' E p v) : cov.geodesicInterval p v = univ := by
  refine eq_univ_of_forall fun t ↦ ?_
  have hc : (0 : ℝ) < |t| + 1 := by positivity
  exact (hγ.mono (uniqueDiffOn_Ioo _ _) (subset_univ _)).subset_geodesicInterval
    ⟨neg_lt_zero.2 hc, hc⟩ hv (abs_lt.1 (lt_add_one |t|))

variable (cov) in
/-- The geodesic with zero initial velocity is defined for all time. -/
@[simp]
protected theorem geodesicInterval_zero (p : M) :
    cov.geodesicInterval p (0 : TangentSpace I p) = univ :=
  (cov.isGeodesicOn_const uniqueDiffOn_univ p).geodesicInterval_eq_univ (curveVelocityLift_const p)

end Extension

section Existence

variable [I.Boundaryless] [IsManifold I 2 M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- **Local existence of geodesics.** A connection with a continuous spray on a `C²` manifold
without boundary, for instance a connection whose Christoffel maps are continuous, has a geodesic
with any prescribed initial point and velocity, on a symmetric open interval around `0`. Without a
Lipschitz condition on the spray such geodesics need not be unique. -/
theorem exists_isGeodesicOn_Ioo_of_continuous_geodesicSpray
    (hcov : Continuous (fun z : TangentBundle I M ↦
      (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M))))
    (p : M) (v : TangentSpace I p) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, cov.IsGeodesicOn γ (Ioo (-ε) ε) ∧
      curveVelocityLift I γ 0 = TotalSpace.mk' E p v := by
  obtain ⟨z, hz0, hz⟩ := exists_isMIntegralCurveAt_of_continuousOn (I := I.tangent)
    (x₀ := TotalSpace.mk' E p v) hcov.continuousOn Filter.univ_mem
    BoundarylessManifold.isInteriorPoint 0
  obtain ⟨s, hs, hzs⟩ := isMIntegralCurveAt_iff.mp hz
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hs
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hsub
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hzε := hzs.mono hsub
  refine ⟨ε, hε, fun t ↦ (z t).proj, isGeodesicOn_proj_of_continuousAt_geodesicSpray cov
    (uniqueDiffOn_Ioo _ _) hzε fun _ _ ↦ hcov.continuousAt, ?_⟩
  rw [← curveVelocityLiftWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0),
    ← cov.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn (uniqueDiffOn_Ioo _ _ 0 h0) hzε h0, hz0]

/-- The initial time belongs to the maximal interval of a geodesic of a connection with a
continuous spray on a manifold without boundary, for instance a connection with a locally Lipschitz
spray. -/
theorem zero_mem_geodesicInterval_of_continuous_geodesicSpray
    (hcov : Continuous (fun z : TangentBundle I M ↦
      (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M))))
    (p : M) (v : TangentSpace I p) : (0 : ℝ) ∈ cov.geodesicInterval p v := by
  obtain ⟨ε, hε, γ, hγ, hv⟩ := cov.exists_isGeodesicOn_Ioo_of_continuous_geodesicSpray hcov p v
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  exact hγ.subset_geodesicInterval h0 hv h0

end Existence

section Uniqueness

variable [T2Space M] [IsManifold I 2 M]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ δ : ℝ → M} {s : Set ℝ} {a : ℝ}

/-- Two geodesics of a connection on a preconnected parameter set, with the same position and
velocity at one parameter, have the same position and velocity at every parameter, provided the
spray is locally Lipschitz at each point of the velocity lift of the first geodesic. -/
theorem IsGeodesicOn.eqOn_curveVelocityLiftWithin_of_contMDiffHolderAt_geodesicSpray
    (hcov : ∀ t ∈ s, ContMDiffHolderAt I.tangent I.tangent.tangent 0 1
      (fun z : TangentBundle I M ↦
        (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M)))
      (curveVelocityLiftWithin I γ s t))
    (hγ : cov.IsGeodesicOn γ s) (hδ : cov.IsGeodesicOn δ s) (hs : IsPreconnected s) (ha : a ∈ s)
    (h : curveVelocityLiftWithin I γ s a = curveVelocityLiftWithin I δ s a) :
    EqOn (curveVelocityLiftWithin I γ s) (curveVelocityLiftWithin I δ s) s := by
  have hγ' := (cov.isMIntegralCurveOn_curveVelocityLiftWithin_iff
    hγ.uniqueDiffOn hγ.contMDiffOn).2 hγ
  have hδ' := (cov.isMIntegralCurveOn_curveVelocityLiftWithin_iff
    hδ.uniqueDiffOn hδ.contMDiffOn).2 hδ
  exact hγ'.eqOn_of_isPreconnected_of_contMDiffHolderAt hδ' hs ha hcov h

/-- **Uniqueness of geodesics of a connection with a locally Lipschitz spray.** Two geodesics on a
preconnected parameter set, with the same position and velocity at one parameter, agree if the spray
is locally Lipschitz at each point of the velocity lift of the first geodesic. That parameter may be
an endpoint of the parameter set. -/
theorem IsGeodesicOn.eqOn_of_curveVelocityLiftWithin_eq_of_contMDiffHolderAt_geodesicSpray
    (hcov : ∀ t ∈ s, ContMDiffHolderAt I.tangent I.tangent.tangent 0 1
      (fun z : TangentBundle I M ↦
        (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M)))
      (curveVelocityLiftWithin I γ s t))
    (hγ : cov.IsGeodesicOn γ s) (hδ : cov.IsGeodesicOn δ s) (hs : IsPreconnected s) (ha : a ∈ s)
    (h : curveVelocityLiftWithin I γ s a = curveVelocityLiftWithin I δ s a) : EqOn γ δ s :=
  fun _ ht ↦ by
    simpa only [curveVelocityLiftWithin_proj] using congrArg TotalSpace.proj
      (hγ.eqOn_curveVelocityLiftWithin_of_contMDiffHolderAt_geodesicSpray hcov hδ hs ha h ht)

/-- Two geodesics of a connection with a `C¹` spray on a preconnected parameter set, with the same
position and velocity at one parameter, have the same position and velocity at every parameter. -/
theorem IsGeodesicOn.eqOn_curveVelocityLiftWithin_of_contMDiff_geodesicSpray
    (hcov : CMDiff 1 (fun z : TangentBundle I M ↦
      (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M))))
    (hγ : cov.IsGeodesicOn γ s) (hδ : cov.IsGeodesicOn δ s) (hs : IsPreconnected s) (ha : a ∈ s)
    (h : curveVelocityLiftWithin I γ s a = curveVelocityLiftWithin I δ s a) :
    EqOn (curveVelocityLiftWithin I γ s) (curveVelocityLiftWithin I δ s) s :=
  hγ.eqOn_curveVelocityLiftWithin_of_contMDiffHolderAt_geodesicSpray
    (fun _ _ ↦ contMDiffHolder_iff.mp
      (ContMDiff.contMDiffHolder_one (k := 0) (by simpa using hcov)) _)
    hδ hs ha h

/-- **Uniqueness of geodesics.** Two geodesics of a connection with a `C¹` spray on a preconnected
parameter set, with the same position and velocity at one parameter, agree. That parameter may be
an endpoint of the parameter set. -/
theorem IsGeodesicOn.eqOn_of_curveVelocityLiftWithin_eq_of_contMDiff_geodesicSpray
    (hcov : CMDiff 1 (fun z : TangentBundle I M ↦
      (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M))))
    (hγ : cov.IsGeodesicOn γ s) (hδ : cov.IsGeodesicOn δ s) (hs : IsPreconnected s) (ha : a ∈ s)
    (h : curveVelocityLiftWithin I γ s a = curveVelocityLiftWithin I δ s a) : EqOn γ δ s :=
  hγ.eqOn_of_curveVelocityLiftWithin_eq_of_contMDiffHolderAt_geodesicSpray
    (fun _ _ ↦ contMDiffHolder_iff.mp
      (ContMDiff.contMDiffHolder_one (k := 0) (by simpa using hcov)) _)
    hδ hs ha h

end Uniqueness

section Lipschitz

/-! ### Maximal geodesics of a connection with a locally Lipschitz spray -/

variable [IsManifold I 2 M] {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ : ℝ → M} {a b t : ℝ} {p : M} {v : TangentSpace I p}

variable [T2Space M]

/-- **The maximal geodesic extends every geodesic with the same initial data** defined on an open
interval containing `0`, provided the spray is locally Lipschitz at each point of the velocity lift
of the given geodesic. -/
theorem IsGeodesicOn.eqOn_maximalGeodesic_of_contMDiffHolderAt_geodesicSpray
    (hcov : ∀ t ∈ Ioo a b, ContMDiffHolderAt I.tangent I.tangent.tangent 0 1
      (fun z : TangentBundle I M ↦
        (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M)))
      (curveVelocityLift I γ t))
    (hγ : cov.IsGeodesicOn γ (Ioo a b)) (h0 : (0 : ℝ) ∈ Ioo a b)
    (hv : curveVelocityLift I γ 0 = TotalSpace.mk' E p v) :
    EqOn (cov.maximalGeodesic p v) γ (Ioo a b) := by
  have h := hγ.isMIntegralCurveOn_and_eq h0 hv
  intro t ht
  rw [CovariantDerivative.maximalGeodesic_def,
    h.1.eqOn_maximalIntegralCurve_of_contMDiffHolderAt isPreconnected_Ioo
      (fun u hu ↦ by
        rw [curveVelocityLiftWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu.1)]
        exact hcov u hu.1) h0 h.2 ⟨ht, h.1.subset_maximalIntegralCurveInterval h0 h.2 ht⟩,
    curveVelocityLiftWithin_proj]

variable (cov)
  (hcov : ContMDiffHolder I.tangent I.tangent.tangent 0 1 (fun z : TangentBundle I M ↦
    (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M))))
include hcov

/-- **The maximal geodesic of a connection with a locally Lipschitz spray is a geodesic** on its
interval of definition. -/
theorem isGeodesicOn_maximalGeodesic_of_contMDiffHolder_geodesicSpray (p : M)
    (v : TangentSpace I p) :
    cov.IsGeodesicOn (cov.maximalGeodesic p v) (cov.geodesicInterval p v) :=
  isGeodesicOn_proj_of_continuousAt_geodesicSpray cov
    (cov.isOpen_geodesicInterval p v).uniqueDiffOn
    (isMIntegralCurveOn_maximalIntegralCurve_of_contMDiffHolder hcov)
    fun _ _ ↦ (contMDiffHolder_iff.mp hcov _).continuousAt

/-- For a connection with a locally Lipschitz spray, the maximal integral curve of the spray
through `(p, v)` is the velocity lift of the maximal geodesic on its interval of definition. -/
theorem maximalIntegralCurve_geodesicSpray_of_contMDiffHolder_geodesicSpray
    (ht : t ∈ cov.geodesicInterval p v) :
    maximalIntegralCurve cov.geodesicSpray (TotalSpace.mk' E p v) t =
      curveVelocityLift I (cov.maximalGeodesic p v) t := by
  have hopen := cov.isOpen_geodesicInterval p v
  rw [cov.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn (hopen.uniqueDiffOn t ht)
    (isMIntegralCurveOn_maximalIntegralCurve_of_contMDiffHolder hcov) ht,
    curveVelocityLiftWithin_of_mem_nhds (hopen.mem_nhds ht)]
  exact congrArg (curveVelocityLift I · t)
    (funext fun r ↦ (CovariantDerivative.maximalGeodesic_def cov p v r).symm)

/-- For a connection with a locally Lipschitz spray on a manifold without boundary, the maximal
geodesic has the prescribed initial position and velocity. -/
theorem curveVelocityLift_maximalGeodesic_zero_of_contMDiffHolder_geodesicSpray [I.Boundaryless]
    (p : M) (v : TangentSpace I p) :
    curveVelocityLift I (cov.maximalGeodesic p v) 0 = TotalSpace.mk' E p v := by
  rw [← cov.maximalIntegralCurve_geodesicSpray_of_contMDiffHolder_geodesicSpray hcov
    (cov.zero_mem_geodesicInterval_of_continuous_geodesicSpray
      (continuous_iff_continuousAt.mpr fun _ ↦ (contMDiffHolder_iff.mp hcov _).continuousAt) p v),
    maximalIntegralCurve_zero]

end Lipschitz

variable [T2Space M] [IsManifold I ∞ M]

section Smooth

variable {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov 1] {γ δ : ℝ → M} {s : Set ℝ} {a b : ℝ}
  {p : M} {v : TangentSpace I p}

/-- Two geodesics of a `C¹` connection on a smooth Hausdorff manifold, on a preconnected parameter
set, with the same position and velocity at one parameter, have the same position and velocity at
every parameter. -/
theorem IsGeodesicOn.eqOn_curveVelocityLiftWithin
    (hγ : cov.IsGeodesicOn γ s) (hδ : cov.IsGeodesicOn δ s) (hs : IsPreconnected s) (ha : a ∈ s)
    (h : curveVelocityLiftWithin I γ s a = curveVelocityLiftWithin I δ s a) :
    EqOn (curveVelocityLiftWithin I γ s) (curveVelocityLiftWithin I δ s) s :=
  hγ.eqOn_curveVelocityLiftWithin_of_contMDiff_geodesicSpray cov.contMDiff_geodesicSpray hδ hs ha h

/-- **Uniqueness of geodesics.** Two geodesics of a `C¹` connection on a smooth Hausdorff manifold,
on a preconnected parameter set, with the same position and velocity at one parameter, agree. That
parameter may be an endpoint of the parameter set. -/
theorem IsGeodesicOn.eqOn_of_curveVelocityLiftWithin_eq
    (hγ : cov.IsGeodesicOn γ s) (hδ : cov.IsGeodesicOn δ s) (hs : IsPreconnected s) (ha : a ∈ s)
    (h : curveVelocityLiftWithin I γ s a = curveVelocityLiftWithin I δ s a) : EqOn γ δ s :=
  hγ.eqOn_of_curveVelocityLiftWithin_eq_of_contMDiff_geodesicSpray cov.contMDiff_geodesicSpray hδ hs
    ha h

/-- **The maximal geodesic extends every geodesic with the same initial data** defined on an open
interval containing `0`. -/
theorem IsGeodesicOn.eqOn_maximalGeodesic (hγ : cov.IsGeodesicOn γ (Ioo a b))
    (h0 : (0 : ℝ) ∈ Ioo a b) (hv : curveVelocityLift I γ 0 = TotalSpace.mk' E p v) :
    EqOn (cov.maximalGeodesic p v) γ (Ioo a b) :=
  hγ.eqOn_maximalGeodesic_of_contMDiffHolderAt_geodesicSpray (fun _ _ ↦ contMDiffHolder_iff.mp
    cov.contMDiffHolder_zero_one_geodesicSpray_of_contMDiffCovariantDerivative _) h0 hv

/-- A geodesic defined for all time is the maximal geodesic with its initial data. -/
theorem IsGeodesicOn.maximalGeodesic_eq (hγ : cov.IsGeodesicOn γ univ)
    (hv : curveVelocityLift I γ 0 = TotalSpace.mk' E p v) : cov.maximalGeodesic p v = γ := by
  funext t
  have hc : (0 : ℝ) < |t| + 1 := by positivity
  exact (hγ.mono (uniqueDiffOn_Ioo _ _) (subset_univ _)).eqOn_maximalGeodesic
    ⟨neg_lt_zero.2 hc, hc⟩ hv (abs_lt.1 (lt_add_one |t|))

end Smooth

section Maximal

variable [I.Boundaryless] (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov 1] {p : M} {v : TangentSpace I p} {t u : ℝ}

/-- The initial time belongs to the maximal interval of a geodesic. -/
@[simp]
protected theorem zero_mem_geodesicInterval (p : M) (v : TangentSpace I p) :
    (0 : ℝ) ∈ cov.geodesicInterval p v :=
  zero_mem_maximalIntegralCurveInterval cov.contMDiff_geodesicSpray.contMDiffAt

/-- The maximal interval of a geodesic is a neighbourhood of the initial time. -/
theorem geodesicInterval_mem_nhds (p : M) (v : TangentSpace I p) :
    cov.geodesicInterval p v ∈ 𝓝 (0 : ℝ) :=
  (cov.isOpen_geodesicInterval p v).mem_nhds (cov.zero_mem_geodesicInterval p v)

section OnInterval

omit [I.Boundaryless]

/-- **The maximal geodesic is a geodesic** on its interval of definition. -/
theorem isGeodesicOn_maximalGeodesic (p : M) (v : TangentSpace I p) :
    cov.IsGeodesicOn (cov.maximalGeodesic p v) (cov.geodesicInterval p v) :=
  cov.isGeodesicOn_maximalGeodesic_of_contMDiffHolder_geodesicSpray
    cov.contMDiffHolder_zero_one_geodesicSpray_of_contMDiffCovariantDerivative p v

/-- **The geodesic flow is the velocity of the maximal geodesics**: on the interval of definition,
the maximal integral curve of the spray through `(p, v)` is the velocity lift of the maximal
geodesic. -/
protected theorem maximalIntegralCurve_geodesicSpray (ht : t ∈ cov.geodesicInterval p v) :
    maximalIntegralCurve cov.geodesicSpray (TotalSpace.mk' E p v) t =
      curveVelocityLift I (cov.maximalGeodesic p v) t :=
  cov.maximalIntegralCurve_geodesicSpray_of_contMDiffHolder_geodesicSpray
    cov.contMDiffHolder_zero_one_geodesicSpray_of_contMDiffCovariantDerivative ht

end OnInterval

/-- The maximal geodesic has the prescribed initial position and velocity, as an equality in the
tangent bundle. -/
@[simp]
theorem curveVelocityLift_maximalGeodesic_zero (p : M) (v : TangentSpace I p) :
    curveVelocityLift I (cov.maximalGeodesic p v) 0 = TotalSpace.mk' E p v :=
  cov.curveVelocityLift_maximalGeodesic_zero_of_contMDiffHolder_geodesicSpray
    cov.contMDiffHolder_zero_one_geodesicSpray_of_contMDiffCovariantDerivative p v

/-- The maximal geodesic has the prescribed initial velocity. -/
@[simp]
protected theorem curveVelocity_maximalGeodesic_zero (p : M) (v : TangentSpace I p) :
    curveVelocity I (cov.maximalGeodesic p v) 0 = v := by
  have h := cov.curveVelocityLift_maximalGeodesic_zero p v
  rw [curveVelocityLift_apply] at h
  exact eq_of_heq (TotalSpace.ext_iff.mp h).2

/-- The maximal geodesic has the prescribed initial position and velocity within every parameter set
with unique derivatives at `0`. -/
theorem curveVelocityLiftWithin_maximalGeodesic_zero {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s 0)
    (p : M) (v : TangentSpace I p) :
    curveVelocityLiftWithin I (cov.maximalGeodesic p v) s 0 = TotalSpace.mk' E p v := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (cov.maximalGeodesic p v) 0 :=
    ((cov.isGeodesicOn_maximalGeodesic p v).mdifferentiableOn 0
      (cov.zero_mem_geodesicInterval p v)).mdifferentiableAt (cov.geodesicInterval_mem_nhds p v)
  rw [curveVelocityLiftWithin_apply, curveVelocityWithin_eq_of_hasMFDerivWithinAt
    (hasMFDerivAt_curveVelocity hd).hasMFDerivWithinAt hs, ← curveVelocityLift_apply,
    cov.curveVelocityLift_maximalGeodesic_zero]

/-- **The maximal interval is the union of the intervals of definition of geodesics**: a time lies
in it exactly when some geodesic with initial data `(p, v)`, defined on an open interval around `0`,
reaches that time. -/
protected theorem mem_geodesicInterval_iff :
    t ∈ cov.geodesicInterval p v ↔ ∃ (γ : ℝ → M) (a b : ℝ), cov.IsGeodesicOn γ (Ioo a b) ∧
      (0 : ℝ) ∈ Ioo a b ∧ curveVelocityLift I γ 0 = TotalSpace.mk' E p v ∧ t ∈ Ioo a b := by
  refine ⟨fun ht ↦ ?_, fun ⟨γ, a, b, hγ, h0, hv, ht⟩ ↦ hγ.subset_geodesicInterval h0 hv ht⟩
  obtain ⟨a, b, hab, hsub⟩ := (cov.isOpen_geodesicInterval p v).exists_Ioo_subset_of_uIcc_subset
    ((cov.ordConnected_geodesicInterval p v).uIcc_subset (cov.zero_mem_geodesicInterval p v) ht)
  exact ⟨cov.maximalGeodesic p v, a, b,
    (cov.isGeodesicOn_maximalGeodesic p v).mono (uniqueDiffOn_Ioo a b) hsub, hab left_mem_uIcc,
    cov.curveVelocityLift_maximalGeodesic_zero p v, hab right_mem_uIcc⟩

omit [ContMDiffCovariantDerivative cov 1] in
/-- **Existence of geodesics.** A continuous connection on a smooth Hausdorff manifold without
boundary has a geodesic with any prescribed initial point and velocity, on a symmetric open
interval around `0`. -/
theorem exists_isGeodesicOn_Ioo [ContMDiffCovariantDerivative cov 0] (p : M)
    (v : TangentSpace I p) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, cov.IsGeodesicOn γ (Ioo (-ε) ε) ∧
      curveVelocityLift I γ 0 = TotalSpace.mk' E p v :=
  cov.exists_isGeodesicOn_Ioo_of_continuous_geodesicSpray
    (cov.contMDiff_geodesicSpray (n := 0)).continuous p v

/-! ### Constant geodesics -/

omit [I.Boundaryless] in
/-- The geodesic with zero initial velocity is constant. -/
@[simp]
protected theorem maximalGeodesic_zero_velocity (p : M) :
    cov.maximalGeodesic p (0 : TangentSpace I p) = fun _ ↦ p :=
  (cov.isGeodesicOn_const uniqueDiffOn_univ p).maximalGeodesic_eq (curveVelocityLift_const p)

/-! ### The rescaling law -/

/-- Rescaling time in a maximal geodesic: for every real `c`, the curve `t ↦ γ_v (c t)` is a
geodesic with initial velocity `c v` on an open interval containing `0` and any time `t` for which
`c t` lies in the interval of `γ_v`. -/
private theorem exists_isGeodesicOn_comp_mul {c : ℝ} (ht : c * t ∈ cov.geodesicInterval p v) :
    ∃ a b : ℝ, cov.IsGeodesicOn (cov.maximalGeodesic p v ∘ fun r ↦ c * r) (Ioo a b) ∧
      (0 : ℝ) ∈ Ioo a b ∧ t ∈ Ioo a b ∧
      curveVelocityLift I (cov.maximalGeodesic p v ∘ fun r ↦ c * r) 0 =
        TotalSpace.mk' E p (c • v) := by
  have hγ := cov.isGeodesicOn_maximalGeodesic p v
  have hopen : IsOpen ((fun r : ℝ ↦ c * r) ⁻¹' cov.geodesicInterval p v) :=
    (cov.isOpen_geodesicInterval p v).preimage (continuous_const_mul c)
  have hsub : uIcc 0 t ⊆ (fun r : ℝ ↦ c * r) ⁻¹' cov.geodesicInterval p v := by
    rw [← image_subset_iff, image_const_mul_uIcc, mul_zero]
    exact (cov.ordConnected_geodesicInterval p v).uIcc_subset
      (cov.zero_mem_geodesicInterval p v) ht
  obtain ⟨a, b, hab, hmaps⟩ := hopen.exists_Ioo_subset_of_uIcc_subset hsub
  refine ⟨a, b, ?_, hab left_mem_uIcc, hab right_mem_uIcc, ?_⟩
  · simpa only [add_zero] using hγ.comp_affine c 0 (uniqueDiffOn_Ioo a b)
      (fun r hr ↦ by simpa only [add_zero, mem_preimage] using hmaps hr)
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (cov.maximalGeodesic p v) (c * 0) := by
      rw [mul_zero]
      exact (hγ.mdifferentiableOn 0 (cov.zero_mem_geodesicInterval p v)).mdifferentiableAt
        (cov.geodesicInterval_mem_nhds p v)
    rw [curveVelocityLift_apply, curveVelocity_comp (hasDerivAt_const_mul c) hd,
      Function.comp_apply, mul_zero]
    -- Scaling the fibre by `c` is a map of the tangent bundle, applied here to the initial data.
    have h := cov.curveVelocityLift_maximalGeodesic_zero p v
    rw [curveVelocityLift_apply] at h
    exact congrArg (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.proj (c • z.snd)) h

/-- **The rescaling law for the interval of definition**: for `c ≠ 0`, the geodesic with initial
velocity `c v` is defined at time `t` exactly when the one with initial velocity `v` is defined at
time `c t`. -/
@[simp]
protected theorem mem_geodesicInterval_smul_iff {c : ℝ} (hc : c ≠ 0) :
    t ∈ cov.geodesicInterval p (c • v) ↔ c * t ∈ cov.geodesicInterval p v := by
  have key {w : TangentSpace I p} {d r : ℝ} (h : d * r ∈ cov.geodesicInterval p w) :
      r ∈ cov.geodesicInterval p (d • w) := by
    obtain ⟨a, b, hγ, h0, hr, hv⟩ := cov.exists_isGeodesicOn_comp_mul h
    exact hγ.subset_geodesicInterval h0 hv hr
  refine ⟨fun h ↦ ?_, key⟩
  have h' := key (w := c • v) (d := c⁻¹) (r := c * t) (by rwa [inv_mul_cancel_left₀ hc])
  rwa [inv_smul_smul₀ hc] at h'

/-- **The rescaling law** `γ_{c v}(t) = γ_v (c t)`, for all real `c` and `t`. Where one side is
outside its interval of definition so is the other, unless `c = 0`, and both take the junk value
`p`. -/
@[simp]
protected theorem maximalGeodesic_smul (p : M) (v : TangentSpace I p) (c t : ℝ) :
    cov.maximalGeodesic p (c • v) t = cov.maximalGeodesic p v (c * t) := by
  by_cases ht : c * t ∈ cov.geodesicInterval p v
  · obtain ⟨a, b, hγ, h0, ht', hv⟩ := cov.exists_isGeodesicOn_comp_mul ht
    exact hγ.eqOn_maximalGeodesic h0 hv ht'
  · have hc : c ≠ 0 := by
      rintro rfl
      exact ht (by simp)
    rw [cov.maximalGeodesic_of_notMem ht,
      cov.maximalGeodesic_of_notMem (mt (cov.mem_geodesicInterval_smul_iff hc).1 ht)]

/-! ### The flow law -/

section Restart

omit [I.Boundaryless]

/-- **The maximal interval after restarting a geodesic**: starting from the position and velocity
which the geodesic has at time `t` translates the maximal interval by `-t`. -/
@[simp]
protected theorem mem_geodesicInterval_maximalGeodesic_iff (ht : t ∈ cov.geodesicInterval p v) :
    u ∈ cov.geodesicInterval (cov.maximalGeodesic p v t)
        (curveVelocity I (cov.maximalGeodesic p v) t) ↔ t + u ∈ cov.geodesicInterval p v := by
  rw [geodesicInterval_def, ← curveVelocityLift_apply, ← cov.maximalIntegralCurve_geodesicSpray ht]
  exact mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff cov.contMDiff_geodesicSpray ht

/-- **The flow law for geodesics**: following the geodesic for time `t`, and then the geodesic
starting from the position and velocity reached there for time `u`, is following the first geodesic
for time `t + u`. -/
protected theorem maximalGeodesic_add (ht : t ∈ cov.geodesicInterval p v)
    (htu : t + u ∈ cov.geodesicInterval p v) :
    cov.maximalGeodesic p v (t + u) =
      cov.maximalGeodesic (cov.maximalGeodesic p v t)
        (curveVelocity I (cov.maximalGeodesic p v) t) u := by
  rw [CovariantDerivative.maximalGeodesic_def,
    maximalIntegralCurve_add cov.contMDiff_geodesicSpray ht htu,
    cov.maximalIntegralCurve_geodesicSpray ht, curveVelocityLift_apply,
    ← CovariantDerivative.maximalGeodesic_def]

end Restart

/-! ### Dependence on the initial data -/

omit [T2Space M] [I.Boundaryless] [ContMDiffCovariantDerivative cov 1] in
/-- The domain of the maximal flow of the geodesic spray consists of the pairs `(z, t)` for which
the geodesic with initial velocity `z` is defined at time `t`. -/
protected theorem maximalIntegralCurveFlowDomain_geodesicSpray :
    maximalIntegralCurveFlowDomain cov.geodesicSpray =
      {q : TangentBundle I M × ℝ | q.2 ∈ cov.geodesicInterval q.1.proj q.1.snd} := by
  ext q
  simp only [mem_maximalIntegralCurveFlowDomain, mem_ofPred_eq, geodesicInterval_def]

/-- **The domain of the geodesic flow is open**: the pairs of a tangent vector and a time at which
its geodesic is defined form an open subset of `TM × ℝ`. -/
protected theorem isOpen_setOfPred_mem_geodesicInterval :
    IsOpen {q : TangentBundle I M × ℝ | q.2 ∈ cov.geodesicInterval q.1.proj q.1.snd} := by
  rw [← CovariantDerivative.maximalIntegralCurveFlowDomain_geodesicSpray]
  exact isOpen_maximalIntegralCurveFlowDomain cov.contMDiff_geodesicSpray

omit [ContMDiffCovariantDerivative cov 1] in
/-- **The geodesic flow of a `C^n` connection is `C^n`** on its open domain in `TM × ℝ`, for
`1 ≤ n ≤ ∞`. -/
protected theorem contMDiffOn_maximalIntegralCurve_geodesicSpray {n : ℕ∞} (hn : 1 ≤ n)
    [ContMDiffCovariantDerivative cov n] :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent n
      (fun q : TangentBundle I M × ℝ ↦ maximalIntegralCurve cov.geodesicSpray q.1 q.2)
      {q | q.2 ∈ cov.geodesicInterval q.1.proj q.1.snd} := by
  rw [← CovariantDerivative.maximalIntegralCurveFlowDomain_geodesicSpray]
  exact contMDiffOn_maximalIntegralCurve hn cov.contMDiff_geodesicSpray

omit [ContMDiffCovariantDerivative cov 1] in
/-- **Dependence of geodesics on the initial data**: for a `C^n` connection, `1 ≤ n ≤ ∞`, the point
reached at time `t` by the geodesic with initial velocity `z` is a `C^n` function of `(z, t)` on the
domain of the geodesic flow. -/
protected theorem contMDiffOn_maximalGeodesic {n : ℕ∞} (hn : 1 ≤ n)
    [ContMDiffCovariantDerivative cov n] :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I n
      (fun q : TangentBundle I M × ℝ ↦ cov.maximalGeodesic q.1.proj q.1.snd q.2)
      {q | q.2 ∈ cov.geodesicInterval q.1.proj q.1.snd} :=
  (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x)).comp_contMDiffOn
    (cov.contMDiffOn_maximalIntegralCurve_geodesicSpray hn)

end Maximal

end CovariantDerivative

end
