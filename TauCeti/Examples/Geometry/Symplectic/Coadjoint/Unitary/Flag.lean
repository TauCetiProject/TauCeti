/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Flag

/-!
# Checks: the regular coadjoint orbit of `U(3)` through `diag(1, 0, -1)`

Identify `𝔲(3)*` with the Hermitian `3 × 3` matrices by the trace pairing `⟨H, X⟩ = -i tr(H X)`.
The weights `s = (1, 0, -1)` (`TauCeti.Examples.UnitaryThreeFlag.regularWeight`) are pairwise
distinct, so the coadjoint orbit of `⟨diag(1, 0, -1), ·⟩` is regular. This file checks the two
predictions for it:

* **It is the full flag manifold of `ℂ³`**: the covector `⟨Π₀ - Π₂, ·⟩` of an orthogonal
  decomposition `ℂ³ = L₀ ⊕ L₁ ⊕ L₂` into lines, with projectors `Πᵢ`, is a bijection of these
  decompositions onto the orbit
  (`TauCeti.Examples.UnitaryThreeFlag.bijOn_unitaryCovector_regularWeight`).
* **It has dimension `6 = 2 · 3`**, twice the number of positive roots `xⱼ - xₖ`, `j < k`, of
  `U(3)`: the tangent model `𝔲(3)/𝔲(3)_ν` of the orbit is six-dimensional
  (`TauCeti.Examples.UnitaryThreeFlag.finrank_quotient_lieAnnihilator_regularWeight`).

For comparison, the orbit of `⟨diag(1, 0, 0), ·⟩` is the projective plane `ℂP²`, of dimension `4`
(`TauCeti.finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_single`).
-/

public section

noncomputable section

open Module Set Euclidean grassmannian

namespace TauCeti.Examples.UnitaryThreeFlag

/-- The weights `(1, 0, -1)` of the diagonal matrix `diag(1, 0, -1)`. -/
def regularWeight : Fin 3 → ℝ := ![1, 0, -1]

/-- The weights `(1, 0, -1)` are pairwise distinct. -/
theorem regularWeight_injective : Function.Injective regularWeight := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [regularWeight] at h

/-- **The regular orbit of `U(3)` through `diag(1, 0, -1)` is the full flag manifold of `ℂ³`**:
the covector `⟨Π₀ - Π₂, ·⟩` maps the orthogonal decompositions `ℂ³ = L₀ ⊕ L₁ ⊕ L₂` bijectively
onto the coadjoint orbit of `⟨diag(1, 0, -1), ·⟩`. -/
theorem bijOn_unitaryCovector_regularWeight :
    BijOn (orthogonalLines.unitaryCovector regularWeight)
      (orthogonalLines ℂ (EuclideanSpace ℂ (Fin 3)) (Fin 3))
      (range fun A : Matrix.unitaryGroup (Fin 3) ℂ ↦
        unitaryCoadjointRepresentation (Fin 3) A
          (unitaryTorusDualInclusion (Fin 3) regularWeight)) :=
  orthogonalLines.bijOn_unitaryCovector regularWeight_injective

/-- **The regular orbit of `U(3)` through `diag(1, 0, -1)` has dimension `6`**: its tangent model
`𝔲(3)/𝔲(3)_ν` is six-dimensional, twice the number of positive roots of `U(3)`. -/
theorem finrank_quotient_lieAnnihilator_regularWeight :
    finrank ℝ (unitaryLieAlgebra (Fin 3) ⧸
        (lieAnnihilator ℝ (unitaryLieAlgebra (Fin 3))
          (unitaryTorusDualInclusion (Fin 3) regularWeight)).toSubmodule) = 6 := by
  rw [finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_of_injective regularWeight
    regularWeight_injective]
  simp

end TauCeti.Examples.UnitaryThreeFlag
