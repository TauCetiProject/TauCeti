/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.InnerProductSpace.Polar.Frobenius
import TauCeti.Analysis.InnerProductSpace.Polar.Isometry

/-!
# Checks: scaling, singular values and isometries of the canonical polar factor

Over `ℂ`, scaling the identity by `i` leaves the modulus `1` and multiplies the polar factor by
the phase `i`. The map `2 e₀ e₁ᵀ`, which sends `e₁` to `2 e₀`, has polar factor `e₀ e₁ᵀ` with
singular values `1, 0`, nuclear seminorm and squared Frobenius seminorm `1`, its rank. The zero
map has polar factor `0`, which is not an isometric embedding of a nonzero space, while every
isometry agrees with it on `(ker 0)ᗮ = ⊥`.
-/

open LinearMap Module TauCeti.UnitarilyInvariantSeminorm
open scoped InnerProductSpace

namespace TauCeti.Examples.PolarFactor

variable {E F : Type*}

section Phase

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Over `ℂ`, `|i • 1| = 1` and the polar factor of `i • 1` is `i • 1`: the modulus forgets the
phase of the scalar, and the polar factor keeps it. -/
example :
    (Complex.I • (1 : E →ₗ[ℂ] E)).operatorAbs = 1 ∧
      (Complex.I • (1 : E →ₗ[ℂ] E)).polarFactor = Complex.I • 1 := by
  have habs : (1 : E →ₗ[ℂ] E).operatorAbs = 1 :=
    (isPositive_one.eq_operatorAbs (by simp [Module.End.one_eq_id])).symm
  have hU : (1 : E →ₗ[ℂ] E).polarFactor = 1 :=
    ((1 : E →ₗ[ℂ] E).eq_polarFactor (by rw [habs, Module.End.one_eq_id, id_comp])
      (by simp [Module.End.one_eq_id])).symm
  simp [habs, hU]

end Phase

section RankOne

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The polar factor of `2 e₀ e₁ᵀ` has singular values `1, 0`, and nuclear seminorm and squared
Frobenius seminorm `1`, the rank of the map. -/
example (b : OrthonormalBasis (Fin 2) ℝ E) :
    let A := (2 : ℝ) • (InnerProductSpace.rankOne ℝ (b 0) (b 1)).toLinearMap
    A.polarFactor.singularValues 0 = 1 ∧ A.polarFactor.singularValues 1 = 0 ∧
      nuclear ℝ E E A.polarFactor = 1 ∧ frobenius ℝ E E A.polarFactor ^ 2 = 1 := by
  intro A
  have hrank : finrank ℝ (range A) = 1 := by
    rw [range_smul _ _ two_ne_zero]
    exact Module.rank_eq_one_iff_finrank_eq_one.mp
      (InnerProductSpace.rank_rankOne (b.orthonormal.ne_zero 0) (b.orthonormal.ne_zero 1))
  rw [singularValues_polarFactor, singularValues_polarFactor, nuclear_polarFactor,
    sq_frobenius_polarFactor, hrank]
  norm_num

end RankOne

section Zero

variable {𝕜 : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The polar factor `0` of the zero map on a nonzero space is not an isometric embedding. -/
example [Nontrivial E] :
    ¬ ∃ W : E →ₗᵢ[𝕜] F, W.toLinearMap = (0 : E →ₗ[𝕜] F).polarFactor := by
  rw [exists_linearIsometry_eq_polarFactor_iff]
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact fun h ↦ hx (h (by simp))

/-- Every isometry agrees with the polar factor of the zero map on `(ker 0)ᗮ = ⊥`. -/
example (W : E →ₗᵢ[𝕜] F) : Set.EqOn W (0 : E →ₗ[𝕜] F).polarFactor (ker (0 : E →ₗ[𝕜] F))ᗮ := by
  intro x hx
  simp_all

end Zero

end TauCeti.Examples.PolarFactor
