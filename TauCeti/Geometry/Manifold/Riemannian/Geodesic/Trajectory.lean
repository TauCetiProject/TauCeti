/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Maximal
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Geometry.Manifold.IntegralCurve.Flow

/-!
# The maximal geodesic with prescribed initial data

This file chooses a total curve for each initial position and velocity.
The maximal geodesic through `p` with initial velocity `v` is the base projection of the maximal
integral curve of the geodesic spray through `(p, v)`.  Its integral-curve domain is proved to be
exactly `geodesicInterval I M p v` for a `C²` manifold with `C¹` metric. At zero velocity
the curve is constant, since each projected witness has velocity equal to the parallel zero
field, even without the Hausdorff property.

The definition is total and takes the value `p` outside its natural domain. The choice of a
witness is made separately at each time. On a Hausdorff `C³` manifold with a `C²` metric,
uniqueness and the flow law hold on the witness intervals, even with boundary. In a
boundaryless model local existence guarantees that the maximal interval contains zero.
The Riemannian exponential evaluates the curve at time one.

## Main definitions and results

* `TauCeti.Manifold.maximalGeodesic` is the chosen maximal geodesic with prescribed initial data.
* `TauCeti.Manifold.maximalGeodesic_def` identifies it with the base projection of the maximal
  integral curve of the geodesic spray.
* `TauCeti.Manifold.maximalGeodesic_zero_velocity` identifies the geodesic with zero initial
  velocity as the constant curve.
* `TauCeti.Manifold.maximalIntegralCurveInterval_geodesicSpray` identifies the two independently
  defined maximal domains.
* `TauCeti.Manifold.isGeodesicCurveOn_maximalGeodesic` gives the geodesic equation on the
  maximal domain, even when it is empty.
  `TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic_of_zero_mem` gives the initial data
  when zero belongs to this domain. With a boundaryless model,
  `TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic` gives the initial data as well.
* `TauCeti.Manifold.curveVelocity_maximalGeodesic_zero` gives the prescribed initial velocity
  at zero.
* `TauCeti.Manifold.IsGeodesicCurveOnFrom.eqOn_maximalGeodesic` is the corresponding uniqueness
  theorem for any open-interval geodesic witness.
* `TauCeti.Manifold.IsGeodesicCurveOnFrom.eq_maximalGeodesic_of_univ` specializes uniqueness to
  geodesics defined for all time.
* `TauCeti.Manifold.IsGeodesicCurveOn.maximalGeodesic_sub_eq`: a geodesic `γ` on an open
  interval is a translate of a piece of the maximal geodesic with initial data `(γ τ, γ'(τ))`, for
  any interior parameter `τ`.
* `TauCeti.Manifold.maximalGeodesic_smul` is homogeneity in the initial velocity and time.
* `TauCeti.Manifold.maximalIntegralCurve_geodesicSpray` identifies the maximal integral curve of
  the geodesic spray with the velocity lift of the maximal geodesic.
* `TauCeti.Manifold.maximalGeodesic_add` and
  `TauCeti.Manifold.mem_geodesicInterval_maximalGeodesic_iff` are the flow law: restarting the
  maximal geodesic at time `t` from the point and velocity it has there translates both the curve
  and its maximal interval by `t`.
* `TauCeti.Manifold.acceleration_maximalGeodesic_eq_zero` is the geodesic equation: the
  unrestricted covariant acceleration of the maximal geodesic vanishes on its maximal interval.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 5.
-/

public section

open Bundle CovariantDerivative Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Definition

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The projection of the chosen maximal integral curve of the geodesic spray from `(p, v)`.
At times with no integral-curve witness it takes the value `p`. -/
def maximalGeodesic (p : M) (v : TangentSpace I p) (t : ℝ) : M :=
  (maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v) t).proj

/-- The maximal geodesic is the base projection of the corresponding maximal integral curve of
the geodesic spray. -/
theorem maximalGeodesic_def (p : M) (v : TangentSpace I p) (t : ℝ) :
    maximalGeodesic I M p v t =
      (maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v) t).proj := by
  rfl

/-- Maximal geodesics from equal base points with equal initial vectors agree. Both tangent spaces
are the model space, so the initial vectors are compared there. -/
theorem maximalGeodesic_congr {q p : M} (h : q = p) {w : TangentSpace I q}
    {v : TangentSpace I p} (hw : (w : E) = v) (t : ℝ) :
    maximalGeodesic I M q w t = maximalGeodesic I M p v t := by
  subst h hw
  rfl

/-- The maximal geodesic starts at its prescribed base point. -/
@[simp] theorem maximalGeodesic_zero (p : M) (v : TangentSpace I p) :
    maximalGeodesic I M p v 0 = p := by
  rw [maximalGeodesic_def, maximalIntegralCurve_zero]

/-- The maximal integral-curve domain of the geodesic spray through `(p, v)` is the maximal
geodesic interval with initial data `(p, v)`. -/
theorem maximalIntegralCurveInterval_geodesicSpray (p : M) (v : TangentSpace I p) :
    maximalIntegralCurveInterval (geodesicSpray I M) (TotalSpace.mk' E p v) =
      geodesicInterval I M p v := by
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨z, a, b, hz, hz0, h0, ht, -⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    exact (hz.isGeodesicCurveOnFrom_proj (uniqueDiffOn_Ioo a b) h0 hz0).subset_geodesicInterval ht
  · intro t ht
    obtain ⟨γ, a, b, hγ, ht⟩ :=
      (mem_geodesicInterval_iff (I := I) (M := M)).1 ht
    obtain ⟨hlift, hinitial⟩ := hγ.isMIntegralCurveOn_lift
    exact hlift.subset_maximalIntegralCurveInterval hγ.zero_mem hinitial ht

/-- Outside its maximal interval, the total maximal geodesic takes its junk value `p`. -/
@[simp] theorem maximalGeodesic_eq_of_not_mem {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∉ geodesicInterval I M p v) : maximalGeodesic I M p v t = p := by
  have ht' : t ∉ maximalIntegralCurveInterval
      (geodesicSpray I M) (TotalSpace.mk' E p v) := by
    rwa [maximalIntegralCurveInterval_geodesicSpray]
  rw [maximalGeodesic, maximalIntegralCurve_eq_of_not_mem ht']

/-- The maximal geodesic with zero initial velocity is the constant curve. -/
@[simp] theorem maximalGeodesic_zero_velocity (p : M) :
    maximalGeodesic I M p (0 : TangentSpace I p) = fun _ ↦ p := by
  funext t
  have ht : t ∈ geodesicInterval I M p (0 : TangentSpace I p) := by simp
  rw [← maximalIntegralCurveInterval_geodesicSpray] at ht
  obtain ⟨z, a, b, hz, hz0, h0, ht, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  have h := hz.isGeodesicCurveOnFrom_proj (uniqueDiffOn_Ioo a b) h0 hz0
  rw [maximalGeodesic_def, heq]
  exact (h.isGeodesicCurveOn.eq_of_curveVelocityWithin_eq_zero
    isPreconnected_Ioo h0 ht (eq_of_heq h.velocity_heq)).trans h.base_eq

end Definition

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

section Uniqueness

variable [T2Space M]

/-- Every geodesic with initial data `(p, v)` on an open interval around zero agrees there with
the maximal geodesic. -/
theorem IsGeodesicCurveOnFrom.eqOn_maximalGeodesic
    {p : M} {v : TangentSpace I p} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOnFrom I γ (Ioo a b) p v) :
    EqOn (maximalGeodesic I M p v) γ (Ioo a b) := by
  obtain ⟨hlift, hinitial⟩ := hγ.isMIntegralCurveOn_lift
  intro t ht
  rw [maximalGeodesic, hlift.eqOn_maximalIntegralCurve contMDiff_one_geodesicSpray
    hγ.zero_mem hinitial ht, curveVelocityLiftWithin_proj]

/-- A geodesic defined for all time with initial data `(p, v)` is the maximal geodesic. -/
theorem IsGeodesicCurveOnFrom.eq_maximalGeodesic_of_univ
    {p : M} {v : TangentSpace I p} {γ : ℝ → M} (hγ : IsGeodesicCurveOnFrom I γ univ p v)
    (t : ℝ) : maximalGeodesic I M p v t = γ t := by
  have hc : (0 : ℝ) < |t| + 1 := by positivity
  exact (hγ.mono (uniqueDiffOn_Ioo _ _) (subset_univ _) ⟨neg_lt_zero.2 hc, hc⟩).eqOn_maximalGeodesic
    (abs_lt.1 (lt_add_one |t|))

/-- **A geodesic is a translate of a piece of a maximal geodesic.** For a geodesic `γ` on an open
interval `(a, b)` and `τ, t ∈ (a, b)`, the maximal geodesic with initial data `(γ τ, γ'(τ))` takes
the value `γ t` at time `t - τ`. -/
theorem IsGeodesicCurveOn.maximalGeodesic_sub_eq {γ : ℝ → M} {a b τ t : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Ioo a b)) (hτ : τ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    maximalGeodesic I M (γ τ) (curveVelocity I γ τ) (t - τ) = γ t := by
  simpa only [comp_apply, sub_add_cancel] using
    (hγ.isGeodesicCurveOnFrom_comp_add_const hτ).eqOn_maximalGeodesic
      ⟨sub_lt_sub_right ht.1 τ, sub_lt_sub_right ht.2 τ⟩

/-- Rescaling the initial velocity rescales time along the maximal geodesic.
For nonzero scale, outside the corresponding intervals both sides take the value `p`. -/
@[simp] theorem maximalGeodesic_smul (p : M) (v : TangentSpace I p) (a t : ℝ) :
    maximalGeodesic I M p (a • v) t = maximalGeodesic I M p v (a * t) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, zero_mul, maximalGeodesic_zero_velocity, maximalGeodesic_zero]
  by_cases hat : a * t ∈ geodesicInterval I M p v
  · obtain ⟨γ, b, c, hγ, hatbc⟩ :=
      (mem_geodesicInterval_iff (I := I) (M := M)).1 hat
    obtain ⟨d, e, hpre, hγ'⟩ := hγ.exists_comp_mul_left_Ioo ha
    have htde : t ∈ Ioo d e := by
      rw [← hpre]
      exact hatbc
    calc
      maximalGeodesic I M p (a • v) t = (γ ∘ fun s : ℝ ↦ a * s) t :=
        hγ'.eqOn_maximalGeodesic htde
      _ = γ (a * t) := rfl
      _ = maximalGeodesic I M p v (a * t) :=
        (hγ.eqOn_maximalGeodesic hatbc).symm
  · rw [maximalGeodesic_eq_of_not_mem (mt (mem_geodesicInterval_smul_iff ha).mp hat),
      maximalGeodesic_eq_of_not_mem hat]

end Uniqueness

variable [T2Space M]

/-- The selected spray trajectory solves the spray equation on the geodesic interval.
The interval may be empty for initial data on the boundary. -/
theorem isMIntegralCurveOn_maximalIntegralCurve_geodesicSpray (p : M) (v : TangentSpace I p) :
    IsMIntegralCurveOn (maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v))
      (geodesicSpray I M) (geodesicInterval I M p v) := by
  rw [← maximalIntegralCurveInterval_geodesicSpray]
  exact isMIntegralCurveOn_maximalIntegralCurve contMDiff_one_geodesicSpray

/-- The maximal geodesic solves the geodesic equation on the full witness interval, even
when the model has boundary. -/
theorem isGeodesicCurveOn_maximalGeodesic (p : M) (v : TangentSpace I p) :
    IsGeodesicCurveOn I (maximalGeodesic I M p v) (geodesicInterval I M p v) :=
  (isMIntegralCurveOn_maximalIntegralCurve_geodesicSpray p v).isGeodesicCurveOn_proj
    isOpen_geodesicInterval.uniqueDiffOn

/-- When zero lies in the maximal geodesic interval, the maximal geodesic has the
prescribed initial data, even on a manifold with boundary. -/
theorem isGeodesicCurveOnFrom_maximalGeodesic_of_zero_mem {p : M} {v : TangentSpace I p}
    (h0 : 0 ∈ geodesicInterval I M p v) :
    IsGeodesicCurveOnFrom I (maximalGeodesic I M p v) (geodesicInterval I M p v) p v :=
  (isMIntegralCurveOn_maximalIntegralCurve_geodesicSpray p v).isGeodesicCurveOnFrom_proj
    isOpen_geodesicInterval.uniqueDiffOn h0 maximalIntegralCurve_zero

/-- On a boundaryless model the maximal geodesic always has the prescribed initial data. -/
theorem isGeodesicCurveOnFrom_maximalGeodesic [I.Boundaryless] (p : M) (v : TangentSpace I p) :
    IsGeodesicCurveOnFrom I (maximalGeodesic I M p v) (geodesicInterval I M p v) p v :=
  isGeodesicCurveOnFrom_maximalGeodesic_of_zero_mem zero_mem_geodesicInterval

/-- The velocity of a maximal geodesic at zero is its prescribed initial velocity. -/
@[simp]
theorem curveVelocity_maximalGeodesic_zero [I.Boundaryless] (p : M) (v : TangentSpace I p) :
    curveVelocity I (maximalGeodesic I M p v) 0 = v := by
  have hv := (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v).velocity_heq
  rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds
    (zero_mem_geodesicInterval (I := I) (M := M) (p := p) (v := v)))] at hv
  exact eq_of_heq hv

/-- At every parameter of its maximal interval, the maximal integral curve of the geodesic spray
through `(p, v)` is the velocity lift of the maximal geodesic. -/
theorem maximalIntegralCurve_geodesicSpray {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v) t =
      TotalSpace.mk' E (maximalGeodesic I M p v t)
        (curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t) := by
  have hz := isMIntegralCurveOn_maximalIntegralCurve_geodesicSpray (I := I) p v
  unfold maximalGeodesic
  rw [eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
    (isOpen_geodesicInterval.uniqueDiffOn t ht) hz ht, curveVelocityLiftWithin_apply]

/-- **The flow law for maximal geodesics.**  Restarting the maximal geodesic from `p` with initial
velocity `v` at a time `t` of its maximal interval, from the point and velocity it has there, and
running it for time `s` gives its value at time `t + s`, whenever `t + s` also lies in the maximal
interval. -/
theorem maximalGeodesic_add {p : M} {v : TangentSpace I p} {t s : ℝ}
    (ht : t ∈ geodesicInterval I M p v) (hts : t + s ∈ geodesicInterval I M p v) :
    maximalGeodesic I M p v (t + s) =
      maximalGeodesic I M (maximalGeodesic I M p v t)
        (curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t) s := by
  rw [← maximalIntegralCurveInterval_geodesicSpray] at ht hts
  rw [maximalGeodesic_def, maximalIntegralCurve_add
    (contMDiff_one_geodesicSpray (I := I) (M := M)) ht hts, maximalGeodesic_def,
    ← maximalIntegralCurve_geodesicSpray
      ((maximalIntegralCurveInterval_geodesicSpray (I := I) (M := M) p v) ▸ ht)]

/-- **The maximal interval after restarting a maximal geodesic.**  Restarting the maximal geodesic
from `p` with initial velocity `v` at a time `t` of its maximal interval, from the point and
velocity it has there, translates the maximal interval by `-t`. -/
@[simp] theorem mem_geodesicInterval_maximalGeodesic_iff {p : M} {v : TangentSpace I p} {t s : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    s ∈ geodesicInterval I M (maximalGeodesic I M p v t)
        (curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t) ↔
      t + s ∈ geodesicInterval I M p v := by
  rw [← maximalIntegralCurveInterval_geodesicSpray, ← maximalIntegralCurve_geodesicSpray ht,
    mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
      (contMDiff_one_geodesicSpray (I := I) (M := M))
      ((maximalIntegralCurveInterval_geodesicSpray (I := I) (M := M) p v).symm ▸ ht),
    maximalIntegralCurveInterval_geodesicSpray]

/-- The unrestricted covariant acceleration of a maximal geodesic vanishes at every point of its
maximal interval. -/
theorem acceleration_maximalGeodesic_eq_zero {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    acceleration (leviCivitaConnection I M) (maximalGeodesic I M p v) t = 0 :=
  ((isGeodesicCurveOn_iff_of_isOpen isOpen_geodesicInterval).mp
    (isGeodesicCurveOn_maximalGeodesic p v)).2 t ht

end TauCeti.Manifold

end
