/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Maximal
import TauCeti.Geometry.Manifold.IntegralCurve.Flow

/-!
# The maximal geodesic with prescribed initial data

This file turns the maximal-interval description of geodesic existence into a canonical curve.
The maximal geodesic through `p` with initial velocity `v` is the base projection of the maximal
integral curve of the geodesic spray through `(p, v)`.  Its integral-curve domain is proved to be
exactly `geodesicInterval I M p v`, even on a manifold with boundary. On a Hausdorff manifold the
flow restarts at every time in this interval. When the model is boundaryless, the interval contains
zero and the projected curve has the prescribed initial data.

The definition is total and takes the value `p` outside its natural domain.  Mathematical uses of
the curve therefore carry membership in `geodesicInterval`; this is the domain discipline needed
to define the Riemannian exponential map by evaluation at time one.

## Main definitions and results

* `TauCeti.Manifold.maximalGeodesic` is the chosen maximal geodesic with prescribed initial data.
* `TauCeti.Manifold.maximalGeodesic_def` identifies it with the base projection of the maximal
  integral curve of the geodesic spray.
* `TauCeti.Manifold.maximalIntegralCurveInterval_geodesicSpray` identifies the two independently
  defined maximal domains.
* `TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic` gives the geodesic equation and initial
  data on the maximal domain.
* `TauCeti.Manifold.curveVelocity_maximalGeodesic_zero` gives the prescribed initial velocity
  at zero.
* `TauCeti.Manifold.IsGeodesicCurveOnFrom.eqOn_maximalGeodesic` is the corresponding uniqueness
  theorem for any open-interval geodesic witness, including on manifolds with boundary.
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
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The maximal geodesic through `p` with initial velocity `v`, junk-valued at `p` outside its
maximal interval. -/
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

/-- The maximal integral-curve domain of the geodesic spray through `(p, v)` is the maximal
geodesic interval with initial data `(p, v)`. -/
theorem maximalIntegralCurveInterval_geodesicSpray (p : M) (v : TangentSpace I p) :
    maximalIntegralCurveInterval (geodesicSpray I M) (TotalSpace.mk' E p v) =
      geodesicInterval I M p v := by
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨z, a, b, hz, hz0, h0, ht, -⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    have hgeo : IsGeodesicCurveOn I (fun r ↦ (z r).proj) (Ioo a b) :=
      isGeodesicCurveOn_proj_of_isMIntegralCurveOn (uniqueDiffOn_Ioo a b) hz
    have hlift := eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
      (I := I) (M := M) (s := Ioo a b) (t := (0 : ℝ))
      ((uniqueDiffOn_Ioo a b) 0 h0) hz h0
    have hinitial : TotalSpace.mk' E (z 0).proj
        (curveVelocityWithin I (fun r ↦ (z r).proj) (Ioo a b) 0) =
        TotalSpace.mk' E p v := by
      simpa only [curveVelocityLiftWithin_apply] using hlift.symm.trans hz0
    exact (mem_geodesicInterval_iff (I := I) (M := M)).2
      ⟨fun r ↦ (z r).proj, a, b, ⟨hgeo, h0, hinitial⟩, ht⟩
  · intro t ht
    obtain ⟨γ, a, b, hγ, ht⟩ :=
      (mem_geodesicInterval_iff (I := I) (M := M)).1 ht
    have hlift : IsMIntegralCurveOn (curveVelocityLiftWithin I γ (Ioo a b))
        (geodesicSpray I M) (Ioo a b) :=
      (isMIntegralCurveOn_curveVelocityLiftWithin_iff (uniqueDiffOn_Ioo a b)
        hγ.isGeodesicCurveOn.contMDiffOn).2 hγ.isGeodesicCurveOn
    have hinitial : curveVelocityLiftWithin I γ (Ioo a b) 0 = TotalSpace.mk' E p v := by
      simpa only [curveVelocityLiftWithin_apply] using hγ.initial_eq
    exact hlift.subset_maximalIntegralCurveInterval hγ.zero_mem hinitial ht

/-- The maximal geodesic interval contains an open interval with the same right endpoint and a
negative left endpoint. In particular a finite least upper bound of the interval is positive. -/
theorem exists_Ioo_subset_geodesicInterval_of_isLUB {p : M} {v : TangentSpace I p} {b : ℝ}
    (hb : IsLUB (geodesicInterval I M p v) b) :
    ∃ a < (0 : ℝ), 0 < b ∧ Ioo a b ⊆ geodesicInterval I M p v := by
  rw [← maximalIntegralCurveInterval_geodesicSpray] at hb ⊢
  exact exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hb

/-- The maximal geodesic interval contains an open interval with the same left endpoint and a
positive right endpoint. In particular a finite greatest lower bound of the interval is
negative. -/
theorem exists_Ioo_subset_geodesicInterval_of_isGLB {p : M} {v : TangentSpace I p} {a : ℝ}
    (ha : IsGLB (geodesicInterval I M p v) a) :
    ∃ b > (0 : ℝ), a < 0 ∧ Ioo a b ⊆ geodesicInterval I M p v := by
  rw [← maximalIntegralCurveInterval_geodesicSpray] at ha ⊢
  exact exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB ha

/-- Outside its maximal interval, the total maximal geodesic takes its junk value `p`. -/
@[simp] theorem maximalGeodesic_eq_of_not_mem {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∉ geodesicInterval I M p v) : maximalGeodesic I M p v t = p := by
  have ht' : t ∉ maximalIntegralCurveInterval
      (geodesicSpray I M) (TotalSpace.mk' E p v) := by
    rwa [maximalIntegralCurveInterval_geodesicSpray]
  rw [maximalGeodesic, maximalIntegralCurve_eq_of_not_mem ht']

variable [I.Boundaryless] [T2Space M]

/-- The maximal geodesic has the prescribed initial data on its maximal interval. -/
theorem isGeodesicCurveOnFrom_maximalGeodesic (p : M) (v : TangentSpace I p) :
    IsGeodesicCurveOnFrom I (maximalGeodesic I M p v) (geodesicInterval I M p v) p v := by
  have hdomains := maximalIntegralCurveInterval_geodesicSpray (I := I) (M := M) p v
  have hz : IsMIntegralCurveOn
      (maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v)) (geodesicSpray I M)
      (geodesicInterval I M p v) := by
    rw [← hdomains]
    exact isMIntegralCurveOn_maximalIntegralCurve
      (contMDiff_one_geodesicSpray (I := I) (M := M))
  have hgeo : IsGeodesicCurveOn I (maximalGeodesic I M p v)
      (geodesicInterval I M p v) :=
    isGeodesicCurveOn_proj_of_isMIntegralCurveOn isOpen_geodesicInterval.uniqueDiffOn hz
  have h0 : (0 : ℝ) ∈ geodesicInterval I M p v := zero_mem_geodesicInterval
  have hlift := eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
    (I := I) (M := M) (s := geodesicInterval I M p v) (t := (0 : ℝ))
    (isOpen_geodesicInterval.uniqueDiffOn 0 h0) hz h0
  have hz0 : maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v) 0 =
      TotalSpace.mk' E p v :=
    maximalIntegralCurve_zero
  refine ⟨hgeo, h0, ?_⟩
  unfold maximalGeodesic
  simpa only [curveVelocityLiftWithin_apply] using hlift.symm.trans hz0

omit [I.Boundaryless] [T2Space M] in
/-- The maximal geodesic starts at its prescribed base point. -/
@[simp] theorem maximalGeodesic_zero (p : M) (v : TangentSpace I p) :
    maximalGeodesic I M p v 0 = p := by
  rw [maximalGeodesic, maximalIntegralCurve_zero]

/-- The velocity of a maximal geodesic at zero is its prescribed initial velocity. -/
@[simp]
theorem curveVelocity_maximalGeodesic_zero (p : M) (v : TangentSpace I p) :
    curveVelocity I (maximalGeodesic I M p v) 0 = v := by
  have hv := (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v).velocity_heq
  rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds
    (zero_mem_geodesicInterval (I := I) (M := M) (p := p) (v := v)))] at hv
  exact eq_of_heq hv

section Comparison

omit [I.Boundaryless]

/-- Every geodesic with initial data `(p, v)` on an open interval around zero agrees there with
the maximal geodesic. -/
theorem IsGeodesicCurveOnFrom.eqOn_maximalGeodesic
    {p : M} {v : TangentSpace I p} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOnFrom I γ (Ioo a b) p v) :
    EqOn (maximalGeodesic I M p v) γ (Ioo a b) := by
  have hlift : IsMIntegralCurveOn (curveVelocityLiftWithin I γ (Ioo a b))
      (geodesicSpray I M) (Ioo a b) :=
    (isMIntegralCurveOn_curveVelocityLiftWithin_iff (uniqueDiffOn_Ioo a b)
      hγ.isGeodesicCurveOn.contMDiffOn).2 hγ.isGeodesicCurveOn
  have hinitial : curveVelocityLiftWithin I γ (Ioo a b) 0 = TotalSpace.mk' E p v := by
    simpa only [curveVelocityLiftWithin_apply] using hγ.initial_eq
  have heq := hlift.eqOn_maximalIntegralCurve
    (contMDiff_one_geodesicSpray (I := I) (M := M)) hγ.zero_mem hinitial
  intro t ht
  rw [maximalGeodesic]
  simpa only [curveVelocityLiftWithin_proj] using congrArg TotalSpace.proj (heq ht)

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

end Comparison

/-- The maximal geodesic with zero initial velocity is the constant curve. -/
@[simp] theorem maximalGeodesic_zero_velocity (p : M) :
    maximalGeodesic I M p (0 : TangentSpace I p) = fun _ ↦ p := by
  have hconst : IsMIntegralCurve
      (fun _ : ℝ ↦ TotalSpace.mk' E p (0 : TangentSpace I p)) (geodesicSpray I M) :=
    isMIntegralCurve_const (geodesicSpray_zero (I := I) (M := M) p)
  have hdomain : maximalIntegralCurveInterval (geodesicSpray I M)
      (TotalSpace.mk' E p (0 : TangentSpace I p)) = univ :=
    (maximalIntegralCurveInterval_eq_univ_iff
      (contMDiff_one_geodesicSpray (I := I) (M := M))).2 ⟨_, rfl, hconst⟩
  have hmax : IsMIntegralCurve
      (maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p (0 : TangentSpace I p)))
      (geodesicSpray I M) :=
    isMIntegralCurve_maximalIntegralCurve_of_eq_univ
      (contMDiff_one_geodesicSpray (I := I) (M := M)) hdomain
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (contMDiff_one_geodesicSpray (I := I) (M := M)) hmax hconst
    maximalIntegralCurve_zero
  funext t
  exact congrArg TotalSpace.proj (congrFun heq t)

/-- Rescaling the initial velocity rescales time along the maximal geodesic, whenever the displayed
time belongs to the corresponding maximal interval. -/
@[simp] theorem maximalGeodesic_smul {p : M} {v : TangentSpace I p} {a t : ℝ}
    (ht : t ∈ geodesicInterval I M p (a • v)) :
    maximalGeodesic I M p (a • v) t = maximalGeodesic I M p v (a * t) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, zero_mul, maximalGeodesic_zero_velocity, maximalGeodesic_zero]
  · have hat : a * t ∈ geodesicInterval I M p v :=
      (mem_geodesicInterval_smul_iff (I := I) (M := M) ha).1 ht
    obtain ⟨γ, b, c, hγ, hatbc⟩ :=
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

section Restart

omit [I.Boundaryless]

/-- At every parameter of its maximal interval, the maximal integral curve of the geodesic spray
through `(p, v)` is the velocity lift of the maximal geodesic. -/
theorem maximalIntegralCurve_geodesicSpray {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v) t =
      TotalSpace.mk' E (maximalGeodesic I M p v t)
        (curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t) := by
  have hz : IsMIntegralCurveOn
      (maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v)) (geodesicSpray I M)
      (geodesicInterval I M p v) := by
    rw [← maximalIntegralCurveInterval_geodesicSpray]
    exact isMIntegralCurveOn_maximalIntegralCurve
      (contMDiff_one_geodesicSpray (I := I) (M := M))
  have hproj : (fun r ↦
      (maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v) r).proj) =
      maximalGeodesic I M p v :=
    funext fun r ↦ (maximalGeodesic_def p v r).symm
  rw [eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
    (isOpen_geodesicInterval.uniqueDiffOn t ht) hz ht, hproj, curveVelocityLiftWithin_apply]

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

end Restart

/-- The unrestricted covariant acceleration of a maximal geodesic vanishes at every point of its
maximal interval. -/
theorem acceleration_maximalGeodesic_eq_zero {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    acceleration (leviCivitaConnection I M) (maximalGeodesic I M p v) t = 0 := by
  rw [← accelerationWithin_of_mem_nhds (leviCivitaConnection I M) (maximalGeodesic I M p v)
    (isOpen_geodesicInterval.mem_nhds ht)]
  exact (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v).isGeodesicCurveOn
    |>.accelerationWithin_eq_zero t ht

end TauCeti.Manifold

end
