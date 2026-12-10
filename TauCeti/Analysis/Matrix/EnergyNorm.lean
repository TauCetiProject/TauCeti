/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Matrix energy norm

The energy of a vector `v` with respect to a square matrix `W` is `Re (v* W v)`.
`Matrix.energyNorm W v` is its square root. This expression allows comparisons between
energy norms without installing a local norm on the vector space. For positive semidefinite
`W` it agrees with Mathlib's `Matrix.toSeminormedAddCommGroup`, and for `W = 1` it gives
the Euclidean norm.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The energy norm of `v` for the matrix `W`, given by `√(Re (v* W v))`. For negative
energy the value is zero, by the convention for `Real.sqrt`. -/
noncomputable def energyNorm (W : Matrix ι ι 𝕜) (v : ι → 𝕜) : ℝ :=
  √(RCLike.re (star v ⬝ᵥ (W *ᵥ v)))

/-- The defining formula for `Matrix.energyNorm`. -/
theorem energyNorm_def (W : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    W.energyNorm v = √(RCLike.re (star v ⬝ᵥ (W *ᵥ v))) :=
  (rfl)

/-- The zero vector has energy norm zero for every weight. -/
@[simp]
theorem energyNorm_zero (W : Matrix ι ι 𝕜) : W.energyNorm 0 = 0 := by
  simp [energyNorm_def]

/-- A positive semidefinite matrix's energy norm agrees with its induced seminorm. -/
theorem energyNorm_eq_seminorm (W : Matrix ι ι 𝕜) (hW : W.PosSemidef) (v : ι → 𝕜) :
    W.energyNorm v = @Norm.norm _ (W.toSeminormedAddCommGroup hW).toNorm v := by
  rw [energyNorm_def, dotProduct_comm]
  rfl

/-- The identity matrix's energy norm is the Euclidean norm, with exponent `2`. -/
@[simp]
theorem energyNorm_one [DecidableEq ι] (v : ι → 𝕜) :
    energyNorm (1 : Matrix ι ι 𝕜) v = ‖WithLp.toLp 2 v‖ := by
  rw [energyNorm_def, one_mulVec, norm_eq_sqrt_re_inner (𝕜 := 𝕜),
    EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

end Matrix
