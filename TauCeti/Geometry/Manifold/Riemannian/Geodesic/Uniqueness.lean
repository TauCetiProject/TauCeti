/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Maximal

/-!
# Uniqueness of geodesic segments from initial data

Two geodesics on a preconnected parameter set agree if their position and velocity agree
at any one parameter, including an endpoint. The comparison takes place on the native
velocity lifts, so it also identifies their velocities without transporting tangent vectors
by hand. Only a C² metric on a C³ manifold is required for uniqueness, and the manifold may
have boundary.
When both curves are differentiable at the initial parameter, equality of their actual
velocity lifts also suffices, including at the left endpoint of a closed interval.
Two geodesics with the same initial data on parameter sets with preconnected overlap, for
instance on intervals `[0, T]` and `[0, T']`, have the same position and velocity at every common
time, the velocities being one-sided at the endpoints.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapters 4 and 10.
* The comparison is the uniqueness theorem
  `CovariantDerivative.IsGeodesicOn.eqOn_curveVelocityLiftWithin_of_contMDiff_geodesicSpray` for
  the Levi-Civita connection, whose spray is `C¹` by
  `TauCeti.Manifold.contMDiff_one_geodesicSpray`.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section FiniteRegularity

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {γ δ : ℝ → M} {s : Set ℝ} {a : ℝ}

/-- The position and velocity of a geodesic on a preconnected parameter set are determined
by its position and velocity at any one parameter, even an endpoint. -/
theorem IsGeodesicCurveOn.curveVelocityLiftWithin_eqOn
    (hγ : IsGeodesicCurveOn I γ s) (hδ : IsGeodesicCurveOn I δ s)
    (hs : IsPreconnected s) (ha : a ∈ s)
    (heq : curveVelocityLiftWithin I γ s a = curveVelocityLiftWithin I δ s a) :
    EqOn (curveVelocityLiftWithin I γ s) (curveVelocityLiftWithin I δ s) s := by
  rw [isGeodesicCurveOn_iff_isGeodesicOn] at hγ hδ
  exact hγ.eqOn_curveVelocityLiftWithin_of_contMDiff_geodesicSpray
    (contMDiff_one_geodesicSpray (I := I) (M := M)) hδ hs ha heq

/-- Geodesics with the same initial position and velocity agree on their preconnected
parameter set. The initial parameter may be an endpoint. -/
theorem IsGeodesicCurveOn.eqOn_of_curveVelocityLiftWithin_eq
    (hγ : IsGeodesicCurveOn I γ s) (hδ : IsGeodesicCurveOn I δ s)
    (hs : IsPreconnected s) (ha : a ∈ s)
    (heq : curveVelocityLiftWithin I γ s a = curveVelocityLiftWithin I δ s a) :
    EqOn γ δ s := by
  intro t ht
  simpa only [curveVelocityLiftWithin_proj] using
    congrArg TotalSpace.proj (hγ.curveVelocityLiftWithin_eqOn hδ hs ha heq ht)

/-- Geodesics on a preconnected parameter set agree when their actual position and velocity
agree at a parameter where both curves are differentiable, including an endpoint. -/
theorem IsGeodesicCurveOn.eqOn_of_curveVelocityLift_eq
    (hγ : IsGeodesicCurveOn I γ s) (hδ : IsGeodesicCurveOn I δ s)
    (hs : IsPreconnected s) (ha : a ∈ s)
    (hγdiff : MDifferentiableAt 𝓘(ℝ) I γ a) (hδdiff : MDifferentiableAt 𝓘(ℝ) I δ a)
    (heq : curveVelocityLift I γ a = curveVelocityLift I δ a) : EqOn γ δ s := by
  apply hγ.eqOn_of_curveVelocityLiftWithin_eq hδ hs ha
  have hwithin {η : ℝ → M} (hη : MDifferentiableAt 𝓘(ℝ) I η a) :
      curveVelocityLiftWithin I η s a = curveVelocityLift I η a := by
    rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply]
    congr 1
    rw [curveVelocityWithin_apply, curveVelocity_apply,
      mfderivWithin_eq_mfderiv (hγ.uniqueDiffOn a ha).uniqueMDiffWithinAt hη]
  rw [hwithin hγdiff, hwithin hδdiff]
  exact heq

/-- Equality of actual endpoint position and velocity determines ambient geodesics. -/
theorem IsGeodesicCurveOn.eqOn_Icc_of_curveVelocityLift_left_eq
    {b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hδ : IsGeodesicCurveOn I δ (Icc a b))
    (hγdiff : MDifferentiableAt 𝓘(ℝ) I γ a) (hδdiff : MDifferentiableAt 𝓘(ℝ) I δ a)
    (heq : curveVelocityLift I γ a = curveVelocityLift I δ a) : EqOn γ δ (Icc a b) := by
  by_cases hab : a ≤ b
  · exact hγ.eqOn_of_curveVelocityLift_eq hδ isPreconnected_Icc (left_mem_Icc.mpr hab)
      hγdiff hδdiff heq
  · simp only [Icc_eq_empty hab, eqOn_empty]

/-- Geodesics with the same initial data on parameter sets `s` and `u` have the same position and
velocity at every common parameter, each velocity taken within its own parameter set, provided
the overlap `s ∩ u` is preconnected. -/
theorem IsGeodesicCurveOnFrom.curveVelocityLiftWithin_eqOn_inter {u : Set ℝ} {p : M}
    {v : TangentSpace I p} (hγ : IsGeodesicCurveOnFrom I γ s p v)
    (hδ : IsGeodesicCurveOnFrom I δ u p v) (hpre : IsPreconnected (s ∩ u)) :
    EqOn (curveVelocityLiftWithin I γ s) (curveVelocityLiftWithin I δ u) (s ∩ u) := by
  intro t ht
  have h0 : (0 : ℝ) ∈ s ∩ u := ⟨hγ.zero_mem, hδ.zero_mem⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, hγ.initial_eq,
      hδ.initial_eq]
  -- The overlap is an interval containing `0 ≠ t`, so it has nonempty interior.
  have huniq : UniqueDiffOn ℝ (s ∩ u) := by
    refine uniqueDiffOn_convex hpre.ordConnected.convex
      ((nonempty_Ioo.2 (inf_lt_sup.2 ht0.symm)).mono ?_)
    rw [← interior_Icc]
    exact interior_mono (hpre.ordConnected.uIcc_subset h0 ht)
  have hγm := hγ.mono huniq inter_subset_left h0
  have hδm := hδ.mono huniq inter_subset_right h0
  have key := hγm.isGeodesicCurveOn.curveVelocityLiftWithin_eqOn hδm.isGeodesicCurveOn hpre h0
    (by rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, hγm.initial_eq,
      hδm.initial_eq]) ht
  rwa [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
    curveVelocityWithin_subset inter_subset_left (huniq t ht)
      (hγ.isGeodesicCurveOn.mdifferentiableOn t ht.1),
    curveVelocityWithin_subset inter_subset_right (huniq t ht)
      (hδ.isGeodesicCurveOn.mdifferentiableOn t ht.2),
    ← curveVelocityLiftWithin_apply, ← curveVelocityLiftWithin_apply] at key

/-- Geodesics with the same initial data on `[0, T]` and on `[0, T']` have the same position and
velocity at every common time `t`, each velocity taken within its own interval, so one-sided at
`t = T` or `t = T'`. -/
theorem IsGeodesicCurveOnFrom.curveVelocityLiftWithin_Icc_eq {p : M} {v : TangentSpace I p}
    {T T' t : ℝ} (hγ : IsGeodesicCurveOnFrom I γ (Icc 0 T) p v)
    (hδ : IsGeodesicCurveOnFrom I δ (Icc 0 T') p v) (ht : t ∈ Icc 0 T) (ht' : t ≤ T') :
    curveVelocityLiftWithin I γ (Icc 0 T) t = curveVelocityLiftWithin I δ (Icc 0 T') t := by
  have hinter : Icc (0 : ℝ) T ∩ Icc 0 T' = Icc 0 (min T T') := by
    rw [Icc_inter_Icc, max_self]
  exact hγ.curveVelocityLiftWithin_eqOn_inter hδ (hinter ▸ isPreconnected_Icc) ⟨ht, ht.1, ht'⟩

end FiniteRegularity

end TauCeti.Manifold
