/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.LieAlgebroid.Cotangent
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Example: the cotangent Lie algebroid of the canonical plane

On the plane `ℝ × ℝ` with coordinates `(x, p)` and the canonical Poisson bivector field `∂_x ∧ ∂_p`,
the anchor of the cotangent Lie algebroid takes `dx` to `∂_p` and `dp` to `-∂_x`, and
`[dx, dp] = d{x, p} = 0`. The bivector field is nondegenerate
(`TauCeti.LieAlgebroid.isInvertible_sharpBundleMap_planeBivector`), so the anchor is an isomorphism
to the tangent Lie algebroid.
-/

public section

noncomputable section

open Manifold TauCeti.MultivectorField
open scoped ContDiff

namespace TauCeti.LieAlgebroid

/-- The anchor of the cotangent Lie algebroid of `∂_x ∧ ∂_p` takes `dx` to `∂_p`. -/
example : (cotangent isPoisson_planeBivector).anchorField
    (mvfderivDerivation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeX) =
      constVectorFieldSection ∞ ((0, 1) : ℝ × ℝ) := by
  rw [cotangent_anchorField, sharp_constWedge_mvfderivDerivation]
  norm_num

/-- The anchor of the cotangent Lie algebroid of `∂_x ∧ ∂_p` takes `dp` to `-∂_x`. -/
example : (cotangent isPoisson_planeBivector).anchorField
    (mvfderivDerivation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeP) =
      constVectorFieldSection ∞ (-(1, 0) : ℝ × ℝ) := by
  rw [cotangent_anchorField, sharp_constWedge_mvfderivDerivation]
  norm_num

/-- In the cotangent Lie algebroid of `∂_x ∧ ∂_p`, the bracket of `dx` and `dp` is
`d{x, p} = d1 = 0`. -/
example : (cotangent isPoisson_planeBivector).bracket
    (mvfderivDerivation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeX)
    (mvfderivDerivation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeP) = 0 := by
  have h : planeBivector.poissonBracket planeX planeP = 1 := by
    ext z
    rw [constWedge_poissonBracket_apply]
    simp
  rw [cotangent_bracket_mvfderivDerivation, h, Derivation.map_one_eq_zero]

/-- The canonical bivector field `∂_x ∧ ∂_p` on the plane is nondegenerate. -/
theorem isInvertible_sharpBundleMap_planeBivector (z : ℝ × ℝ) :
    (planeBivector.sharpBundleMap z).IsInvertible := by
  refine (planeBivector.isInvertible_sharpBundleMap_iff z).2 fun α hα ↦ ?_
  -- Every covector `ℓ` at `z` is the differential of a linear function, so the bracket of linear
  -- functions computes the pairing of `α` with `dx` and `dp`, its two components up to sign.
  let α' : ℝ × ℝ →L[ℝ] ℝ := α
  have hd (ℓ : ℝ × ℝ →L[ℝ] ℝ) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (ContMDiffMap.ofContDiff (n := ∞) ℓ ℓ.contDiff) z = ℓ := by
    ext v
    rw [mvfderiv_eq_fderiv_apply, ContMDiffMap.coe_ofContDiff]
    exact congr($(ℓ.fderiv) v)
  have h (ℓ : ℝ × ℝ →L[ℝ] ℝ) : α' (1, 0) * ℓ (0, 1) - ℓ (1, 0) * α' (0, 1) = 0 := by
    rw [← constWedge_poissonBracket_apply (1, 0) (0, 1) α' ℓ z, poissonBracket_apply, hd, hd]
    exact hα ℓ
  have h₁ : α' (1, 0) = 0 := by simpa using h (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h₂ : α' (0, 1) = 0 := by simpa using h (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hα' : α' = 0 := by
    ext
    · simpa using h₁
    · simpa using h₂
  exact hα'

/-- The cotangent Lie algebroid of `∂_x ∧ ∂_p` is isomorphic to the tangent Lie algebroid of the
plane by its anchor. -/
example : ∃ φ : (tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Hom (cotangent isPoisson_planeBivector),
    φ.comp (cotangent isPoisson_planeBivector).anchorHom =
        Hom.id (cotangent isPoisson_planeBivector) ∧
      (cotangent isPoisson_planeBivector).anchorHom.comp φ =
        Hom.id (tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
  ⟨tangentToCotangent isPoisson_planeBivector isInvertible_sharpBundleMap_planeBivector,
    tangentToCotangent_comp_anchorHom _ _, anchorHom_comp_tangentToCotangent _ _⟩

end TauCeti.LieAlgebroid
