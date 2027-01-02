/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.Multivector.Poisson.Symplectic
public import TauCeti.Geometry.Symplectic.Manifold.Plane

/-!
# Example: the symplectic form `dx ∧ dp` and the bivector field `∂_x ∧ ∂_p`

On the plane `ℝ × ℝ` with coordinates `(x, p)`, the bivector field of the standard symplectic form
`dx ∧ dp` is `∂_x ∧ ∂_p` (`TauCeti.toBivector_constSmooth_stdSymplecticForm`). So the
Poisson bracket `{f, g} = σ(X_f, X_g)` of `dx ∧ dp` has `{x, p} = 1`, as the bracket of
`∂_x ∧ ∂_p` does. This fixes the sign in `π♯ = -(σ♭)⁻¹`: the opposite sign gives `-∂_x ∧ ∂_p`, whose
bracket has `{x, p} = -1`.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

open MultivectorField SmoothTwoForm

/-- The bivector field of the symplectic form `dx ∧ dp` is `∂_x ∧ ∂_p`. -/
theorem toBivector_constSmooth_stdSymplecticForm :
    (stdSymplecticForm (V := ℝ)).constSmooth.toBivector
      (stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth.isInvertible_flat =
        planeBivector := by
  ext z α
  -- The tangent space of the plane at `z` is `ℝ × ℝ` only by definition, so covectors are first
  -- regarded as functionals on `ℝ × ℝ`.
  let γ (i : Fin 2) : ℝ × ℝ →L[ℝ] ℝ := α i
  have hγ (i : Fin 2) (w : ℝ × ℝ) : γ i w = w.1 * γ i (1, 0) + w.2 * γ i (0, 1) := by
    conv_lhs => rw [show w = w.1 • (1, 0) + w.2 • (0, 1) by ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ) z := (γ 0 (0, 1), -γ 0 (1, 0))
  have hinv : ((stdSymplecticForm (V := ℝ)).constSmooth.flat z).inverse (α 0) = v := by
    refine ((stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth.isInvertible_flat z
      ).inverse_apply_eq.2 (ContinuousLinearMap.ext fun w ↦ ?_)
    rw [flat_apply, eval₂_constSmooth_stdSymplecticForm]
    refine (hγ 0 w).trans ?_
    ring
  rw [← FinVec.etaExpand_eq α]
  refine (toBivector_apply_eq_neg
    (stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth.isInvertible_flat
    z (α 0) (α 1)).trans (Eq.trans ?_ (constWedge_apply _ _ z _).symm)
  rw [hinv]
  refine (congrArg Neg.neg (hγ 1 v)).trans ?_
  -- This unfolds the local definition of `v` and the coordinates of the two basis vectors.
  change -(γ 0 (0, 1) * γ 1 (1, 0) + -γ 0 (1, 0) * γ 1 (0, 1)) =
    γ 0 (1, 0) * γ 1 (0, 1) - γ 1 (1, 0) * γ 0 (0, 1)
  ring

/-- `{x, p} = 1` for the Poisson bracket of the symplectic form `dx ∧ dp`. -/
example (z : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).constSmooth.poissonBracket planeX planeP z = 1 := by
  rw [← coe_toBivector_poissonBracket
      (stdSymplecticForm (V := ℝ)).isNondegenerate_constSmooth.isInvertible_flat,
    toBivector_constSmooth_stdSymplecticForm, constWedge_poissonBracket_apply]
  simp

/-- With the opposite sign of the sharp map the bracket would be `{x, p} = -1`. -/
example : (-planeBivector).poissonBracket planeX planeP = -1 := by
  ext z
  rw [MultivectorField.neg_poissonBracket, ContMDiffMap.coe_neg, Pi.neg_apply,
    constWedge_poissonBracket_apply]
  simp

end TauCeti
