/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.ZeroAtInfty.ContinuousMap

/-!
# Restriction to the diagonal in `C₀(X × X)`

For a locally compact regular space, the diagonal restriction on functions vanishing at
infinity is nondegenerate and extends to multipliers by evaluating on the diagonal.
-/

public noncomputable section

open scoped MultiplierAlgebra ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable (X : Type*) [TopologicalSpace X]

variable [LocallyCompactSpace X] [RegularSpace X]

/-- Diagonal restriction is nondegenerate when viewed as a map into multipliers. -/
theorem isMultiplierNondegenerate_diagonalRestriction :
    (DoubleCentralizer.coeHom.comp (diagonalRestriction ℂ ℂ X)).IsMultiplierNondegenerate := by
  rw [diagonalRestriction_def]
  exact (CocompactMap.diagonal X).isMultiplierNondegenerate_compNonUnitalStarAlgHom

/-- The diagonal restriction on multipliers. -/
def diagonalMultiplier : 𝓜(ℂ, C₀(X × X, ℂ)) →⋆ₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) :=
  let p := (CocompactMap.diagonal X).toContinuousMap
  p.compMultiplier.extendToMultiplier p.isMultiplierNondegenerate_compMultiplier

@[simp]
theorem multiplierStarAlgEquiv_diagonalMultiplier_apply (m : 𝓜(ℂ, C₀(X × X, ℂ))) (x : X) :
    multiplierStarAlgEquiv X (diagonalMultiplier X m) x =
      multiplierStarAlgEquiv (X × X) m (x, x) := by
  simp [diagonalMultiplier]

@[simp]
theorem diagonalMultiplier_coe (f : C₀(X × X, ℂ)) :
    diagonalMultiplier X (f : 𝓜(ℂ, C₀(X × X, ℂ))) =
      (diagonalRestriction ℂ ℂ X f : 𝓜(ℂ, C₀(X, ℂ))) := by
  rw [diagonalRestriction_def]
  exact (CocompactMap.diagonal X).extendToMultiplier_compMultiplier_coe f

end ZeroAtInftyContinuousMap
