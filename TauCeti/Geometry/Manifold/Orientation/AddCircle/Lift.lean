/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
public import TauCeti.Geometry.Manifold.Orientation.AddCircle

/-!
# Orientation and lifts of circle diffeomorphisms

The positive orientation of `AddCircle T` agrees with the sign of the derivative of a real lift.
For a circle diffeomorphism, preservation of orientation at one point selects the degree-one
branch of the lift theorem. The resulting increasing lift can be used to interpolate the
diffeomorphism to the identity in collar coordinates.
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {T : ℝ} [Fact (0 < T)] {n : ℕ∞ω}

/-- A `C^n` circle diffeomorphism preserves the positive orientation at a given point exactly
when it has a `C^n` lift of degree one with positive derivative everywhere. -/
theorem isOrientationPreservingAt_iff_exists_addCircle_lift_deriv_pos
    (φ : AddCircle T ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle T) (hn : n ≠ 0) (θ : AddCircle T) :
    (AddCircle.orientation T).IsOrientationPreservingAt (AddCircle.orientation T) φ θ ↔
      ∃ F : ℝ → ℝ, ContDiff ℝ n F ∧ (∀ x : ℝ, φ x = F x) ∧
        (∀ x, F (x + T) = F x + T) ∧ ∀ x, 0 < deriv F x := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hderiv (F : ℝ → ℝ) (hF : ContDiff ℝ n F) (hφ : ∀ y : ℝ, φ y = F y) :
      mfderiv 𝓘(ℝ) 𝓘(ℝ) φ (x : AddCircle T) = deriv F x • ContinuousLinearMap.id ℝ ℝ := by
    rw [(AddCircle.hasMFDerivAt_of_comp_coe_eq (funext hφ)
      ((hF.differentiable hn x).hasDerivAt.hasFDerivAt)).mfderiv]
    exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
  constructor
  · intro ho
    obtain ⟨F, hF, hφ, ⟨hper, hpos⟩ | ⟨_, hneg⟩⟩ := φ.exists_addCircle_lift hn
    · exact ⟨F, hF, hφ, hper, hpos⟩
    · exact (TauCeti.Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
        _ _ _ _ ⟨ho, AddCircle.isOrientationReversingAt_of_mfderiv_eq_smul
          (hneg x) (hderiv F hF hφ)⟩).elim
  · rintro ⟨F, hF, hφ, _, hpos⟩
    exact AddCircle.isOrientationPreservingAt_of_mfderiv_eq_smul (hpos x) (hderiv F hF hφ)

end Diffeomorph
