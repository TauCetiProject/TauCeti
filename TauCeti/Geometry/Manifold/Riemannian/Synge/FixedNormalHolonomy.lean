/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Synge.FixedNormal
public import TauCeti.Geometry.Manifold.Riemannian.Synge.Holonomy

/-!
# Fixed normal parallel fields from the holonomy of a closed geodesic

This file instantiates the abstract fixed-normal-field theorem of
`TauCeti.Manifold.Synge/FixedNormal.lean` with the concrete holonomy isometry of
`TauCeti.Manifold.Synge/Holonomy.lean`.

The two main results are:

* `TauCeti.Manifold.Synge.exists_parallel_normal_field_even_of_orientable`:
  for an orientable manifold of even dimension, a closed geodesic with periodic velocity and
  nonzero velocity admits a smooth parallel normal field `V` with `V t ≠ 0` for all `t` and
  `(γ 1 = γ 0) ▸ V 1 = V 0`.
* `TauCeti.Manifold.Synge.exists_parallel_normal_field_odd_of_orientationReversing`:
  the same conclusion in odd dimension for a closed geodesic whose loop has orientation character
  `-1` (so its holonomy reverses orientation).

Both are ready to feed the closed second-variation argument, together with
`TauCeti.Manifold.Synge.curveVelocityLift_eq_of_periodic` (from
`TauCeti.Manifold.Synge/FixedNormal.lean`) and
`TauCeti.Manifold.Synge.exponentialVariation_apply_eq_of_endpoint` (from
`TauCeti.Manifold.Synge/SecondVariationSynge.lean`).
-/

public section

open Bundle CovariantDerivative Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section


namespace TauCeti.Manifold.Synge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M}

/-- The parallel-transport universal property of `holonomy`, packaged in the exact form consumed
by `exists_parallel_normal_field_of_holonomy`: every initial tangent vector extends to a smooth
parallel field `P` with `holonomy hγ hper w = hper ▸ P 1`. -/
theorem holonomy_exists_parallel_field (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    ∀ w : TangentSpace I (γ 0), ∃ P : ∀ t, TangentSpace I (γ t),
      P 0 = w ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t ∧
        alongCurve (leviCivitaConnection I M) γ P t = 0) ∧
      holonomy hγ hper w = hper ▸ P 1 := by
  intro w
  obtain ⟨P, hP0, hP⟩ := hγ.exists_parallel 0 w
  refine ⟨P, hP0, hP, ?_⟩
  rw [← hP0]
  exact holonomy_apply_eq_parallel hγ hper hP

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Endpoint velocity matching from equality of the velocity lifts at `0` and `1`. -/
theorem curveVelocity_cast_eq_of_lift_eq (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1) :
    hper ▸ curveVelocity I γ 1 = curveVelocity I γ 0 := by
  have h : (TotalSpace.mk' E (γ 0) (curveVelocity I γ 0) : TangentBundle I M) =
      TotalSpace.mk' E (γ 1) (curveVelocity I γ 1) := by
    rw [← TauCeti.Manifold.curveVelocityLift_apply (I := I) γ 0,
      ← TauCeti.Manifold.curveVelocityLift_apply (I := I) γ 1]
    exact hvel
  exact tangentSpace_cast_eq_of_heq hper (TotalSpace.ext_iff.mp h).2.symm

/-- **The holonomy fixes the velocity in endpoint form.** Only the matching of the velocity lifts
at the endpoints is needed, not global periodicity of the velocity. -/
theorem holonomy_curveVelocity_of_endpoint (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : hper ▸ curveVelocity I γ 1 = curveVelocity I γ 0) :
    holonomy hγ hper (curveVelocity I γ 0) = curveVelocity I γ 0 := by
  have h := holonomy_apply_eq_parallel hγ hper (curveVelocity_smooth_parallel hγ)
  rw [h, hvel]

/-- **Fixed normal parallel field from holonomy: even-dimensional orientable case.** Let `M` be an
orientable Riemannian manifold of even dimension and `γ` a closed geodesic (`γ 1 = γ 0`) with
periodic velocity and nonzero velocity at `0`. Then there is a smooth parallel normal field `V`
along `γ`, nowhere vanishing, with matching endpoint values `(γ 1 = γ 0) ▸ V 1 = V 0`.

This is the field `V` needed for the second-variation argument in Synge's theorem. -/
theorem exists_parallel_normal_field_even_of_orientable [TauCeti.Orientable I M]
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (heven : Even (Module.finrank ℝ E)) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_even hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity hγ hper hvel) hvelne heven
    (holonomy_det_pos hγ hper) (holonomy_exists_parallel_field hγ hper)

/-- **Fixed normal parallel field: even-dimensional orientable case, endpoint velocity matching.**
The same conclusion as `exists_parallel_normal_field_even_of_orientable`, replacing the periodic
velocity hypothesis by the endpoint matching `curveVelocityLift I γ 0 = curveVelocityLift I γ 1`
(the form used by the closed second-variation theorem). -/
theorem exists_parallel_normal_field_even_of_orientable_of_curveVelocityLift
    [TauCeti.Orientable I M]
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (heven : Even (Module.finrank ℝ E)) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_even hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity_of_endpoint hγ hper (curveVelocity_cast_eq_of_lift_eq hper hvel))
    hvelne heven (holonomy_det_pos hγ hper) (holonomy_exists_parallel_field hγ hper)

/-- **Fixed normal parallel field from holonomy: odd-dimensional orientation-reversing case.** Let
`γ` be a closed geodesic in odd dimension whose loop has orientation character `-1`, so that its
holonomy reverses orientation. Then there is a smooth parallel normal field `V` along `γ`, nowhere
vanishing, with matching endpoint values `(γ 1 = γ 0) ▸ V 1 = V 0`. -/
theorem exists_parallel_normal_field_odd_of_orientationReversing
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hchar : TauCeti.VectorBundleOrientationCover.orientationCharacter E
        (fun x : M ↦ TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_odd hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity hγ hper hvel) hvelne hodd
    (holonomy_det_neg_of_orientationCharacter_eq_neg_one hγ hper hchar)
    (holonomy_exists_parallel_field hγ hper)

/-- **Fixed normal parallel field: odd-dimensional orientation-reversing case, endpoint velocity
matching.** The same conclusion as `exists_parallel_normal_field_odd_of_orientationReversing`,
replacing the periodic velocity hypothesis by the endpoint matching
`curveVelocityLift I γ 0 = curveVelocityLift I γ 1`. -/
theorem exists_parallel_normal_field_odd_of_orientationReversing_of_curveVelocityLift
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hchar : TauCeti.VectorBundleOrientationCover.orientationCharacter E
        (fun x : M ↦ TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_odd hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity_of_endpoint hγ hper (curveVelocity_cast_eq_of_lift_eq hper hvel))
    hvelne hodd
    (holonomy_det_neg_of_orientationCharacter_eq_neg_one hγ hper hchar)
    (holonomy_exists_parallel_field hγ hper)

/-- **Fixed normal parallel field: odd-dimensional case with negative holonomy determinant.** A
variant of `exists_parallel_normal_field_odd_of_orientationReversing` taking the negative
determinant of the holonomy directly. -/
theorem exists_parallel_normal_field_odd_of_holonomy_det_neg
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hneg : LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) < 0) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_odd hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity hγ hper hvel) hvelne hodd hneg
    (holonomy_exists_parallel_field hγ hper)

end TauCeti.Manifold.Synge
