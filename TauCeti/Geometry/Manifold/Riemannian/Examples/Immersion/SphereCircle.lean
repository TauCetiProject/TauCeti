/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Nonnegative Ricci curvature does not suffice in Frankel's theorem: `S² × S¹`

Give `S² × S¹` the product of the round metrics. Its Ricci tensor is the sum of those of the
factors, `Ric = g_{S²} + 0`, since the round two-sphere has `Ric = g` and a circle has `Ric = 0`.
So `Ric ≥ 0`, and `Ric(∂_θ, ∂_θ) = 0` for the unit vector `∂_θ` of the circle. The slices
`S² × {θ₁}` and `S² × {θ₂}`, `θ₁ ≠ θ₂`, are totally geodesic, hence minimal, isometrically embedded
closed surfaces of the compact manifold `S² × S¹`, and they do not meet. Every hypothesis of
Frankel's theorem holds except the positivity of the Ricci curvature, which cannot be weakened to
`Ric ≥ 0`.

The embeddedness, closedness and compactness above describe the geometric context. The theorems
below certify minimal isometric immersion, disjointness and the two Ricci claims.

## References

Adapted from Giada Franz's formalization in
ColdingMinicozziTheory at commit `06591152bd92`.
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/06591152bd92

* T. Frankel, *On the fundamental group of a compact minimal submanifold*,
  Ann. of Math. (2) 83 (1966), 68–73, doi:10.2307/1970471.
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
  have hSphere : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  have hCircle : ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
  rw [ricciTensor_leviCivitaConnection_prod, ricciTensor_sphere, ricciTensor_sphere,
    hSphere, hCircle, one_mul, zero_mul, add_zero]

/-- The Ricci curvature of `S² × S¹` is nonnegative. -/
theorem ricciTensor_nonneg (p : S² × S¹) (v : TangentSpace I p) :
    0 ≤ (leviCivitaConnection I (S² × S¹)).ricciTensor p v v := by
  rw [ricciTensor_eq]
  exact real_inner_self_nonneg

/-- The Ricci curvature of `S² × S¹` vanishes in the directions of the circle. -/
theorem ricciTensor_tangentSpaceProdEquiv_symm_zero_mk (p : S² × S¹)
    (w : TangentSpace (𝓡 1) p.2) :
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
  have : Nontrivial (TangentSpace (𝓡 1) θ) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [TauCeti.finrank_tangentSpace]; norm_num)
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace (𝓡 1) θ)
  have hv : ((tangentSpaceProdEquiv (x, θ)).symm (0, w) : TangentSpace I (x, θ)) ≠ 0 := by
    rw [Ne, ContinuousLinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
    exact fun h ↦ hw h.2
  have := h (x, θ) _ hv
  rw [ricciTensor_tangentSpaceProdEquiv_symm_zero_mk] at this
  exact lt_irrefl _ this

/-- Distinct sphere slices are minimal isometric immersions with disjoint ranges in a
product whose Ricci curvature is nonnegative but not positive. -/
theorem isMinimalImmersion_prodMk_const_and_ricciTensor_nonneg_and_not_forall_pos_and_disjoint
    {θ₁ θ₂ : S¹} (h : θ₁ ≠ θ₂) :
    IsMinimalImmersion (𝓡 2) (leviCivitaConnection I (S² × S¹)) (fun x : S² ↦ (x, θ₁)) ∧
      IsMinimalImmersion (𝓡 2) (leviCivitaConnection I (S² × S¹)) (fun x : S² ↦ (x, θ₂)) ∧
      (∀ (p : S² × S¹) (v : TangentSpace I p),
        0 ≤ (leviCivitaConnection I (S² × S¹)).ricciTensor p v v) ∧
      (¬ ∀ (p : S² × S¹) (v : TangentSpace I p), v ≠ 0 →
        0 < (leviCivitaConnection I (S² × S¹)).ricciTensor p v v) ∧
      Disjoint (range (fun x : S² ↦ (x, θ₁))) (range (fun x : S² ↦ (x, θ₂))) :=
  ⟨isMinimalImmersion_prodMk_const θ₁, isMinimalImmersion_prodMk_const θ₂, ricciTensor_nonneg,
    not_forall_ricciTensor_pos, by
      rw [Set.disjoint_left]
      rintro _ ⟨x₁, rfl⟩ ⟨x₂, hx⟩
      exact h (congrArg Prod.snd hx).symm⟩

/-- There exist two disjoint minimal isometric sphere slices in `S² × S¹`, whose Ricci
curvature is nonnegative but not positive. -/
theorem
    exists_isMinimalImmersion_prodMk_const_and_ricciTensor_nonneg_and_not_forall_pos_and_disjoint :
    ∃ θ₁ θ₂ : S¹,
      IsMinimalImmersion (𝓡 2) (leviCivitaConnection I (S² × S¹)) (fun x : S² ↦ (x, θ₁)) ∧
      IsMinimalImmersion (𝓡 2) (leviCivitaConnection I (S² × S¹)) (fun x : S² ↦ (x, θ₂)) ∧
      (∀ (p : S² × S¹) (v : TangentSpace I p),
        0 ≤ (leviCivitaConnection I (S² × S¹)).ricciTensor p v v) ∧
      (¬ ∀ (p : S² × S¹) (v : TangentSpace I p), v ≠ 0 →
        0 < (leviCivitaConnection I (S² × S¹)).ricciTensor p v v) ∧
      Disjoint (range (fun x : S² ↦ (x, θ₁))) (range (fun x : S² ↦ (x, θ₂))) := by
  let θ₁ : S¹ := ⟨EuclideanSpace.single 0 1, by simp⟩
  let θ₂ : S¹ := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have h : θ₁ ≠ θ₂ := by
    intro heq
    have hc := congrArg (fun θ : S¹ ↦ θ.val 0) heq
    norm_num [θ₁, θ₂] at hc
  exact ⟨θ₁, θ₂,
    isMinimalImmersion_prodMk_const_and_ricciTensor_nonneg_and_not_forall_pos_and_disjoint h⟩

end TauCeti.Manifold.SphereCircle
