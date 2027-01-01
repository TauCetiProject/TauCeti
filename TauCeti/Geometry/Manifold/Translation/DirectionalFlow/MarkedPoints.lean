/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Translation.DirectionalFlow.Basic

/-!
# Directional flows and marked points

Let `X` be a compact connected Hausdorff space with a translation atlas, such as a flat torus. The
unit vector field of direction `θ` is defined on all of `X`, and its flow is defined for all times.
Marking the points of a finite set `S` gives a translation surface with the cone points `S`, of cone
angle `2 * π`. The straight lines do not change, but the trajectories now stop at the marked points.
So the singular leaves are the trajectories on `X` that pass through a point of `S`; they are fixed
by the directional flow, and the other points move along their trajectories on `X`.

## Main results

* `TauCeti.TranslationSurface.mem_singularLeaves_ofMarkedPoints_iff`: the singular leaves are the
  trajectories through the marked points.
* `TauCeti.TranslationSurface.directionalFlow_ofMarkedPoints_of_forall_notMem`: off the singular
  leaves the directional flow is the flow of the unit vector field of direction `θ` on `X`.
* `TauCeti.TranslationSurface.directionalFlow_ofMarkedPoints_empty`: without marked points, this
  holds everywhere.
-/

public section

open Set Filter Topology
open scoped Manifold

namespace TauCeti

namespace TranslationSurface

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
  [ChartedSpace ℂ X] [HasGroupoid X (translationGroupoid ℂ)] {S : Set X} {hS : S.Finite}
  {θ : Circle}

/-- Marking points does not change the straight lines: a curve that avoids the marked points is an
integral curve of the unit vector field of direction `θ` of `ofMarkedPoints S hS` if and only if it
is one on `X`. -/
theorem isMIntegralCurveOn_directionField_ofMarkedPoints_iff
    {γ : ℝ → ↥(ofMarkedPoints S hS).conePointsᶜ} {s : Set ℝ} :
    IsMIntegralCurveOn γ ((ofMarkedPoints S hS).directionField θ) s ↔
      IsMIntegralCurveOn (fun t ↦ (γ t : X))
        (parallelVectorField (θ : ℂ) : (x : X) → TangentSpace 𝓘(ℝ, ℂ) x) s := by
  rw [directionField, isMIntegralCurveOn_parallelVectorField_iff,
    isMIntegralCurveOn_parallelVectorField_iff]
  simp only [chartAt_ofMarkedPoints_apply]
  exact forall₂_congr fun t _ ↦ and_congr_left fun _ ↦
    IsInducing.subtypeVal.continuousWithinAt_iff

/-- If the trajectory of `x` on `X` in the direction `θ` avoids the marked points, then `x` lies on
no singular leaf, and it moves along this trajectory. -/
private theorem notMem_singularLeaves_and_directionalFlow_eq {x : X}
    (hx : ∀ t, flowOf (parallelVectorField (θ : ℂ) : (x : X) → TangentSpace 𝓘(ℝ, ℂ) x) t x ∉ S) :
    x ∉ (ofMarkedPoints S hS).singularLeaves θ ∧ ∀ t,
      (ofMarkedPoints S hS).directionalFlow θ t x = flowOf (parallelVectorField (θ : ℂ)) t x := by
  have hv := contMDiff_parallelVectorField X (θ : ℂ) 1
  have hγ := (isCompleteVectorField_of_compactSpace hv).isMIntegralCurve_flowOf hv x
  let γ : ℝ → ↥(ofMarkedPoints S hS).conePointsᶜ := fun t ↦
    ⟨flowOf (parallelVectorField (θ : ℂ)) t x, by simpa using hx t⟩
  have h := IsMIntegralCurve.notMem_singularLeaves_and_directionalFlow_eq
    (T := ofMarkedPoints S hS) (θ := θ) (γ := γ)
    (isMIntegralCurve_iff_isMIntegralCurveOn.2
      (isMIntegralCurveOn_directionField_ofMarkedPoints_iff.2 (hγ.isMIntegralCurveOn univ)))
  have h0 : (γ 0 : X) = x := flowOf_zero _ x
  rwa [h0] at h

/-- **The singular leaves through marked points.** For the translation surface obtained by marking
the points of `S`, the points of the singular leaves of direction `θ` are the points whose
trajectory on `X` in the direction `θ` passes through a point of `S`. -/
theorem mem_singularLeaves_ofMarkedPoints_iff {x : X} :
    x ∈ (ofMarkedPoints S hS).singularLeaves θ ↔
      ∃ t, flowOf (parallelVectorField (θ : ℂ) : (x : X) → TangentSpace 𝓘(ℝ, ℂ) x) t x ∈ S := by
  refine ⟨fun hx ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · by_contra! h
    exact (notMem_singularLeaves_and_directionalFlow_eq h).1 hx
  · by_contra hx
    have hv := (ofMarkedPoints S hS).contMDiff_directionField θ 1
    let y : ↥(ofMarkedPoints S hS).conePointsᶜ :=
      ⟨x, mem_compl_conePoints_of_notMem_singularLeaves hx⟩
    have hγ : IsMIntegralCurve (fun t ↦ flowOf ((ofMarkedPoints S hS).directionField θ) t y)
        ((ofMarkedPoints S hS).directionField θ) :=
      isMIntegralCurve_iff_isMIntegralCurveOn.2 <| (isMIntegralCurveOn_flowOf hv y).mono
        fun t _ ↦ mem_flowDomain_of_notMem_singularLeaves hx t
    have h := (isMIntegralCurve_iff_isMIntegralCurveOn.2
      (isMIntegralCurveOn_directionField_ofMarkedPoints_iff.1
        (hγ.isMIntegralCurveOn univ))).flowOf_eq
          (fun _ ↦ contMDiff_parallelVectorField X (θ : ℂ) 1 _) t
    rw [flowOf_zero] at h
    have ht' := (flowOf ((ofMarkedPoints S hS).directionField θ) t y).property
    rw [← h, mem_compl_iff] at ht'
    exact ht' ((conePoints_ofMarkedPoints S hS).superset ht)

/-- A point whose trajectory on `X` in the direction `θ` avoids the marked points moves along this
trajectory under the directional flow. -/
theorem directionalFlow_ofMarkedPoints_of_forall_notMem {x : X}
    (hx : ∀ t, flowOf (parallelVectorField (θ : ℂ) : (x : X) → TangentSpace 𝓘(ℝ, ℂ) x) t x ∉ S)
    (t : ℝ) :
    (ofMarkedPoints S hS).directionalFlow θ t x = flowOf (parallelVectorField (θ : ℂ)) t x :=
  (notMem_singularLeaves_and_directionalFlow_eq hx).2 t

/-- Without marked points there are no singular leaves. -/
@[simp]
theorem singularLeaves_ofMarkedPoints_empty :
    (ofMarkedPoints (∅ : Set X) finite_empty).singularLeaves θ = ∅ := by
  ext x
  simp [mem_singularLeaves_ofMarkedPoints_iff]

variable (θ) in
/-- Without marked points, the directional flow is the flow of the unit vector field of
direction `θ`. -/
theorem directionalFlow_ofMarkedPoints_empty (t : ℝ) (x : X) :
    (ofMarkedPoints (∅ : Set X) finite_empty).directionalFlow θ t x =
      flowOf (parallelVectorField (θ : ℂ)) t x :=
  directionalFlow_ofMarkedPoints_of_forall_notMem (fun _ ↦ notMem_empty _) t

end TranslationSurface

end TauCeti
