/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

/-!
# Nonnegative Ricci curvature does not suffice in Frankel's theorem: `S² × S¹`

Give `S² × S¹` the product of the round metrics. Its Ricci tensor is the sum of those of the
factors, `Ric = g_{S²} + 0`, since the round two-sphere has `Ric = g` and a circle has `Ric = 0`.
So `Ric ≥ 0`, and `Ric(∂_θ, ∂_θ) = 0` for the unit vector `∂_θ` of the circle. The slices
`S² × {θ₁}` and `S² × {θ₂}`, `θ₁ ≠ θ₂`, are totally geodesic, hence minimal, isometrically embedded
closed surfaces of the compact manifold `S² × S¹`, and they do not meet. Every hypothesis of
Frankel's theorem holds except the positivity of the Ricci curvature, which cannot be weakened to
`Ric ≥ 0`.
-/

public section

open Bundle CovariantDerivative Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold TauCeti

noncomputable section

namespace TauCeti.Manifold.SphereCircle

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : E₃) 1
local notation "S¹" => sphere (0 : E₂) 1
local notation "I" => ModelWithCorners.prod (𝓡 2) (𝓡 1)

/-- `ℝ³` has dimension `2 + 1`, so its unit sphere is a surface. -/
local instance instFactFinrankThreeSphereCircle : Fact (finrank ℝ E₃ = 2 + 1) :=
  ⟨by simp⟩

/-- `ℝ²` has dimension `1 + 1`, so its unit sphere is a curve. -/
local instance instFactFinrankTwoSphereCircle : Fact (finrank ℝ E₂ = 1 + 1) :=
  ⟨by simp⟩

/-- The Ricci tensor of `S² × S¹` is the round metric of the factor `S²`. -/
theorem ricciTensor_eq (p : S² × S¹) (u v : TangentSpace I p) :
    (leviCivitaConnection I (S² × S¹)).ricciTensor p u v =
      ⟪(tangentSpaceProdEquiv p u).1, (tangentSpaceProdEquiv p v).1⟫_ℝ := by
  rw [ricciTensor_leviCivitaConnection_prod, ricciTensor_sphere, ricciTensor_sphere]
  norm_num

/-- The Ricci curvature of `S² × S¹` is nonnegative. -/
theorem ricciTensor_nonneg (p : S² × S¹) (v : TangentSpace I p) :
    0 ≤ (leviCivitaConnection I (S² × S¹)).ricciTensor p v v := by
  rw [ricciTensor_eq]
  exact real_inner_self_nonneg

/-- The Ricci curvature of `S² × S¹` vanishes in the directions of the circle. -/
theorem ricciTensor_zero_mk (p : S² × S¹) (w : TangentSpace (𝓡 1) p.2) :
    (leviCivitaConnection I (S² × S¹)).ricciTensor p ((tangentSpaceProdEquiv p).symm (0, w))
      ((tangentSpaceProdEquiv p).symm (0, w)) = 0 := by
  rw [ricciTensor_eq, ContinuousLinearEquiv.apply_symm_apply]
  exact inner_zero_left _

/-- The Ricci curvature of `S² × S¹` is not positive. -/
theorem not_forall_ricciTensor_pos :
    ¬ ∀ (p : S² × S¹) (v : TangentSpace I p), v ≠ 0 →
      0 < (leviCivitaConnection I (S² × S¹)).ricciTensor p v v := by
  intro h
  let x : S² := ⟨EuclideanSpace.single 0 1, by simp⟩
  let θ : S¹ := ⟨EuclideanSpace.single 0 1, by simp⟩
  let w : TangentSpace (𝓡 1) θ := EuclideanSpace.single 0 1
  have hw : w ≠ 0 := by
    have : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by simp
    exact this
  have hv : ((tangentSpaceProdEquiv (x, θ)).symm (0, w) : TangentSpace I (x, θ)) ≠ 0 := by
    rw [Ne, ContinuousLinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
    exact fun h ↦ hw h.2
  have := h (x, θ) _ hv
  rw [ricciTensor_zero_mk] at this
  exact lt_irrefl _ this

/-- Slices of `S² × S¹` at distinct points of the circle do not meet. -/
theorem prodMk_ne_prodMk {θ₁ θ₂ : S¹} (h : θ₁ ≠ θ₂) (x₁ x₂ : S²) : (x₁, θ₁) ≠ (x₂, θ₂) :=
  fun hx ↦ h (Prod.ext_iff.mp hx).2

/-- **Positive Ricci curvature is needed in Frankel's theorem.** For `θ₁ ≠ θ₂` in the circle, the
slices `S² × {θ₁}` and `S² × {θ₂}` are minimal isometric immersions of the closed surface `S²` into
the compact manifold `S² × S¹`, whose Ricci curvature is nonnegative but not positive, and they do
not meet. -/
theorem frankel_fails_of_ricciTensor_nonneg {θ₁ θ₂ : S¹} (h : θ₁ ≠ θ₂) :
    IsMinimalImmersion (𝓡 2) (leviCivitaConnection I (S² × S¹)) (fun x : S² ↦ (x, θ₁)) ∧
      IsMinimalImmersion (𝓡 2) (leviCivitaConnection I (S² × S¹)) (fun x : S² ↦ (x, θ₂)) ∧
      (∀ (p : S² × S¹) (v : TangentSpace I p),
        0 ≤ (leviCivitaConnection I (S² × S¹)).ricciTensor p v v) ∧
      (¬ ∀ (p : S² × S¹) (v : TangentSpace I p), v ≠ 0 →
        0 < (leviCivitaConnection I (S² × S¹)).ricciTensor p v v) ∧
      ¬ ∃ x₁ x₂ : S², (x₁, θ₁) = (x₂, θ₂) :=
  ⟨isMinimalImmersion_prodMk_const θ₁, isMinimalImmersion_prodMk_const θ₂, ricciTensor_nonneg,
    not_forall_ricciTensor_pos, fun ⟨x₁, x₂, hx⟩ ↦ prodMk_ne_prodMk h x₁ x₂ hx⟩

end TauCeti.Manifold.SphereCircle
