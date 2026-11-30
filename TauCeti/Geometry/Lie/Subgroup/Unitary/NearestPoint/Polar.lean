/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.NearestUnitary
public import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint

/-!
# The nearest-point retraction onto `U(n)` is the unitary polar factor

For `G = U(n)`, the nearest-point retraction `π_G = ClosedSubgroup.matrixNearestPoint` sends an
invertible matrix `A = P U` (`P = √(A Aᴴ)` positive definite, `U` unitary) to its unitary polar
factor `U` (`ClosedSubgroup.matrixNearestPoint_eq_polarUnitary`); equivalently
`π_G(M) = M (Mᴴ M)^{-1/2}` for invertible `M`. More generally `π_G M = U` for every unitary `U`
with `Uᴴ M` positive definite (`ClosedSubgroup.matrixNearestPoint_eq_of_posDef`). This is a Check of
TauCetiRoadmap `YangMillsConnectionsAndCaloricGauge` §1.2.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
  (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- **`π_{U(n)}` through a positive factor.** If `G` is all of `U(n)`, `U` is unitary and `Uᴴ M`
is positive definite, then `π_G M = U`. -/
theorem matrixNearestPoint_eq_of_posDef (hG : ∀ g, g ∈ G) {M U : Matrix n n 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hP : (Uᴴ * M).PosDef) : G.matrixNearestPoint M = U := by
  obtain ⟨g, -, hgM⟩ := G.matrixNearestPoint_mem M
  have hmin : dist M (G.matrixNearestPoint M) ≤ dist M U :=
    G.isMinOn_matrixNearestPoint M ⟨⟨U, hU⟩, hG _, rfl⟩
  rw [← hgM] at hmin ⊢
  rw [dist_eq_norm, dist_eq_norm] at hmin
  exact Matrix.eq_of_frobenius_norm_sub_le_of_posDef hU g.property hP hmin

/-- **`π_{U(n)}` is the unitary polar factor.** If `G` is all of `U(n)`, then `π_G A` is the unitary
factor `U` of the polar decomposition `A = P U` of an invertible matrix `A`. -/
theorem matrixNearestPoint_eq_polarUnitary (hG : ∀ g, g ∈ G) (A : GL n 𝕜) :
    G.matrixNearestPoint A = (Units.polarUnitary A : Matrix.unitaryGroup n 𝕜) :=
  G.matrixNearestPoint_eq_of_posDef hG (Units.polarUnitary A).property
    (Matrix.GeneralLinearGroup.posDef_conjTranspose_polarUnitary_mul A)

end ClosedSubgroup
