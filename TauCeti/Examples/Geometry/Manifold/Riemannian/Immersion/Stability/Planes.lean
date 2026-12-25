/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.HalfSpace
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Hyperplane
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.TotallyGeodesic

/-!
# Planes and half-planes in `ℝ³`

* The plane `ℝ² × {0} ⊂ ℝ³` is stable and not strictly stable with weight `|X|`.
* The hyperplane `ℝ³ × {0} ⊂ ℝ⁴` is strictly stable with weight `|X|`.
* The half-plane `{x₃ = 0, x₂ > 0} ⊂ ℝ³` with weight `|x₂|` is stable and not strictly stable,
  although every test vanishing on the line `{x₂ = x₃ = 0}` satisfies the strict stability
  inequality with constant `1/5`.
-/

open Bundle CovariantDerivative Manifold MeasureTheory Module TauCeti TauCeti.Manifold
open TauCeti.Manifold.Cone (ambientRadialWeight ambientRadialWeight_apply)
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti

public noncomputable section

namespace TauCeti.Examples.StabilityPlanes

attribute [local instance] instIsContinuousRiemannianBundleInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- The plane `{x₃ = 0}` of `ℝ³`. -/
abbrev plane : Submodule ℝ ℝ³ := (ℝ ∙ (EuclideanSpace.single 2 1 : ℝ³))ᗮ

private theorem single_ne_zero {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  simp

/-- The plane consists of the points with last coordinate zero. -/
example (x : ℝ³) : x ∈ plane ↔ x 2 = 0 := by
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]

/-- The plane is stable. -/
example : IsAmbientStable (I := 𝓘(ℝ, plane)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³)
    plane.subtypeₗᵢ volume :=
  isAmbientStable_of_immersionSecondFundamentalFormAt_eq_zero
    (immersionSecondFundamentalFormAt_linearIsometry _)

/-- The plane is not strictly stable with weight `|X|`. -/
example : ¬ IsAmbientStrictlyStable (I := 𝓘(ℝ, plane)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³)
    plane.subtypeₗᵢ volume ambientRadialWeight := by
  rw [isAmbientStrictlyStable_orthogonal_singleton_iff (n := 2) finrank_euclideanSpace_fin
    (single_ne_zero 2)]
  norm_num

/-- The hyperplane `{x₄ = 0}` of `ℝ⁴` is strictly stable with weight `|X|`. -/
example : IsAmbientStrictlyStable
    (I := 𝓘(ℝ, (ℝ ∙ (EuclideanSpace.single 3 1 : ℝ⁴))ᗮ)) (leviCivitaConnection 𝓘(ℝ, ℝ⁴) ℝ⁴)
    (ℝ ∙ (EuclideanSpace.single 3 1 : ℝ⁴))ᗮ.subtypeₗᵢ volume ambientRadialWeight :=
  (isAmbientStrictlyStable_orthogonal_singleton_iff (n := 3) finrank_euclideanSpace_fin
    (single_ne_zero 3)).2 le_rfl

/-! ### The half-plane -/

/-- The second basis vector, in the plane. -/
def e₂ : plane := ⟨EuclideanSpace.single 1 1, by
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]⟩

/-- The weight `|x₂|` on `ℝ³`. -/
def weight : C(ℝ³, ℝ≥0) := ⟨fun x ↦ ‖x 1‖₊, by fun_prop⟩

private theorem norm_e₂ : ‖e₂‖ = 1 := by
  simp [e₂]

private theorem e₂_ne_zero : e₂ ≠ 0 :=
  norm_ne_zero_iff.1 (norm_e₂.trans_ne one_ne_zero)

private theorem inner_e₂ (x : plane) : ⟪e₂, x⟫_ℝ = (x : ℝ³) 1 := by
  simp [e₂, Submodule.coe_inner, EuclideanSpace.inner_single_left]

private theorem weight_apply (x : plane) :
    weight (plane.subtypeₗᵢ x) = ‖⟪e₂, x⟫_ℝ‖₊ := by
  rw [inner_e₂, weight, ContinuousMap.coe_mk, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply]

/-- The half-plane is `{x₂ > 0}` in the plane `{x₃ = 0}`. -/
example (x : plane) : x ∈ openHalfSpace e₂ ↔ 0 < (x : ℝ³) 1 := by
  rw [mem_openHalfSpace, inner_e₂]

/-- The half-plane is stable in `ℝ³`. -/
example : IsAmbientStable (I := 𝓘(ℝ, plane)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³)
    (plane.subtypeₗᵢ ∘ (Subtype.val : openHalfSpace e₂ → plane))
    (riemannianVolume 𝓘(ℝ, plane) (openHalfSpace e₂)) :=
  isAmbientStable_openHalfSpace _

/-- The half-plane is not strictly stable with weight `|x₂|`. -/
example : ¬ IsAmbientStrictlyStable (I := 𝓘(ℝ, plane)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³)
    (plane.subtypeₗᵢ ∘ (Subtype.val : openHalfSpace e₂ → plane))
    (riemannianVolume 𝓘(ℝ, plane) (openHalfSpace e₂)) weight :=
  not_isAmbientStrictlyStable_openHalfSpace _ e₂_ne_zero weight_apply

/-- Every test vanishing on the line `{x₂ = x₃ = 0}` satisfies the strict stability inequality on
the half-plane with constant `1/5`. -/
example (ζ : C^∞⟮𝓘(ℝ, ℝ³), ℝ³; ℝ⟯) (hζ : HasCompactSupport ζ)
    (h0 : ∀ x : ℝ³, x 1 = 0 → x 2 = 0 → ζ x = 0) :
    ((ambientTestSecondFundamentalEnergy (I := 𝓘(ℝ, plane)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³)
          (plane.subtypeₗᵢ ∘ (Subtype.val : openHalfSpace e₂ → plane))
          (riemannianVolume 𝓘(ℝ, plane) (openHalfSpace e₂)) ζ +
        ((1 / 5 : ℝ≥0) : ℝ≥0∞) * ambientTestWeightedEnergy 𝓘(ℝ, plane)
          (plane.subtypeₗᵢ ∘ (Subtype.val : openHalfSpace e₂ → plane))
          (riemannianVolume 𝓘(ℝ, plane) (openHalfSpace e₂)) weight ζ : ℝ≥0∞) : EReal) ≤
      (ambientTestDirichletSubRicci (I := 𝓘(ℝ, plane)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³)
        (plane.subtypeₗᵢ ∘ (Subtype.val : openHalfSpace e₂ → plane))
        (riemannianVolume 𝓘(ℝ, plane) (openHalfSpace e₂)) ζ : EReal) := by
  refine ambientTest_strictStability_openHalfSpace _ norm_e₂ weight_apply ζ hζ fun x hx ↦ ?_
  refine h0 _ ((inner_e₂ x).symm.trans hx) ?_
  have := x.property
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  simpa [EuclideanSpace.inner_single_left] using this

end TauCeti.Examples.StabilityPlanes
