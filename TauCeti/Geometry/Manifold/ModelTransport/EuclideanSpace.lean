/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Boundary.Model

/-!
# Splitting off a coordinate of a Euclidean model space

Splitting off the first coordinate is a diffeomorphism `EuclideanSpace.consDiffeomorph` from the
model `ℝ × ℝⁿ` of a cylinder `ℝ × N` over an `n`-manifold `N` to `ℝⁿ⁺¹`. Following the charts of an
`(n + 1)`-manifold by its inverse (`Homeomorph.chartedSpaceComp`,
`Diffeomorph.isManifold_chartedSpaceComp`) remodels it on `ℝ × ℝⁿ`, the model of a cylinder.
Conversely, following the charts of a cylinder `N × ℝ` by `EuclideanSpace.swapConsDiffeomorph`,
which reads the factor `ℝ` as the first coordinate, remodels the cylinder on `ℝⁿ⁺¹`.
-/

public section

open scoped Manifold ContDiff

namespace EuclideanSpace

/-- Splitting off the first coordinate, `(t, x) ↦ (t, x₀, …, xₙ₋₁)`, as a `C^k` diffeomorphism
from the model `ℝ × ℝⁿ` of a cylinder over an `n`-manifold to `ℝⁿ⁺¹`. This is
`EuclideanSpace.consEquivL` as a diffeomorphism. -/
noncomputable def consDiffeomorph (n : ℕ) (k : ℕ∞ω) :
    ModelProd ℝ (EuclideanSpace ℝ (Fin n)) ≃ₘ^k⟮𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))⟯ EuclideanSpace ℝ (Fin (n + 1)) where
  toEquiv := (consEquivL ℝ n).toEquiv
  -- The models `𝓘(ℝ, ℝ × ℝⁿ)` and `𝓘(ℝ).prod 𝓘(ℝ, ℝⁿ)` are equal, but not definitionally, so
  -- `(consEquivL ℝ n).toContDiffDiffeomorph k` does not have this type: the smoothness of the
  -- linear equivalence is transported along `modelWithCornersSelf_prod`.
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod]
    exact (consEquivL ℝ n).contDiff.contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod]
    exact (consEquivL ℝ n).symm.contDiff.contMDiff

/-- `EuclideanSpace.consDiffeomorph n k` is `EuclideanSpace.consEquivL ℝ n`. -/
@[simp]
theorem coe_consDiffeomorph (n : ℕ) (k : ℕ∞ω) : ⇑(consDiffeomorph n k) = consEquivL ℝ n :=
  (rfl)

/-- The inverse of `EuclideanSpace.consDiffeomorph n k` is the inverse of
`EuclideanSpace.consEquivL ℝ n`. -/
@[simp]
theorem coe_consDiffeomorph_symm (n : ℕ) (k : ℕ∞ω) :
    ⇑(consDiffeomorph n k).symm = (consEquivL ℝ n).symm :=
  (rfl)

/-- Splitting off the first coordinate, written last: `(x, t) ↦ (t, x₀, …, xₙ₋₁)`, as a `C^k`
diffeomorphism from the model `ℝⁿ × ℝ` of a cylinder `N × ℝ` over an `n`-manifold `N` to `ℝⁿ⁺¹`.
This is `TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n` as a diffeomorphism. -/
noncomputable def swapConsDiffeomorph (n : ℕ) (k : ℕ∞ω) :
    ModelProd (EuclideanSpace ℝ (Fin n)) ℝ ≃ₘ^k⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))⟯ EuclideanSpace ℝ (Fin (n + 1)) where
  toEquiv := (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n).toEquiv
  -- As for `consDiffeomorph`, the smoothness of the linear equivalence is transported along
  -- `modelWithCornersSelf_prod`.
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod]
    exact (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n).contDiff.contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod]
    exact (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n).symm.contDiff.contMDiff

/-- `EuclideanSpace.swapConsDiffeomorph n k` is
`TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n`. -/
@[simp]
theorem swapConsDiffeomorph_apply (n : ℕ) (k : ℕ∞ω) (p : ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) :
    swapConsDiffeomorph n k p = TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n p :=
  (rfl)

/-- The inverse of `EuclideanSpace.swapConsDiffeomorph n k` is the inverse of
`TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n`. -/
@[simp]
theorem swapConsDiffeomorph_symm_apply (n : ℕ) (k : ℕ∞ω) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (swapConsDiffeomorph n k).symm v = (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n).symm v :=
  (rfl)

end EuclideanSpace
