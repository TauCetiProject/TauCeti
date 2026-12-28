/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GoodReduction.Witt
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange

/-!
# Projective spaces over `ℚ` have everywhere Witt good reduction

For a finite-dimensional `ℚ`-vector space `V`, the projective space `Proj (Sym V)` over `ℚ` is the
generic fibre of the projective space `ℙⁿ⁻¹_ℤ = Proj (Sym ℤⁿ)` with `n = dim V`, which is smooth
(`TauCeti.SymmetricAlgebra.instSmoothProjToSpec`) and proper over `ℤ`. Hence `Proj (Sym V)` has
Witt good reduction at every prime
(`TauCeti.SymmetricAlgebra.hasEverywhereWittGoodReduction_proj`). This covers `ℙⁿ_ℚ` for
every `n ≥ 0`, and also the empty scheme for `V = 0`.

Since `ℙⁿ_ℚ` has the nonzero Hodge groups `Hⁱ(ℙⁿ, Ωⁱ)` for `i ≤ n`, the vanishing of `Hʲ(X, Ωⁱ)`
in low degrees for smooth proper `ℚ`-schemes with everywhere good reduction can only hold for
`i ≠ j`.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; Theorem 1 and Remark (a).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

/-- **Projective spaces over `ℚ` have everywhere Witt good reduction.** For a finite-dimensional
`ℚ`-vector space `V`, the projective space `Proj (Sym V)` is the generic fibre of the smooth proper
`ℤ`-scheme `Proj (Sym ℤⁿ)` (that is, `ℙⁿ⁻¹_ℤ`), `n = dim V`, so it has Witt good reduction at
every prime. -/
theorem hasEverywhereWittGoodReduction_proj (V : Type) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] :
    HasEverywhereWittGoodReduction (Proj (homogeneousSubmodule ℚ V) ↘ Spec (.of ℚ)) := by
  let n := Module.finrank ℚ V
  -- the coordinates of `ℙⁿ_ℤ` become coordinates of `Proj (Sym V)` after extending scalars to `ℚ`
  let e : ℚ ⊗[ℤ] (Fin n → ℤ) ≃ₗ[ℚ] V :=
    (TensorProduct.piScalarRight ℤ ℚ ℚ (Fin n)).trans (Module.finBasis ℚ V).equivFun.symm
  rw [over_eq_projToSpec,
    hasEverywhereWittGoodReduction_iff_of_iso (Proj.symmetricAlgebraMapIso ℚ e)
      (Proj.symmetricAlgebraMapIso_hom_projToSpec ℚ e)]
  exact .of_int (projToSpec ℤ (Fin n → ℤ)) _
    (Proj.isPullback_symmetricAlgebra_baseChange ℤ ℚ (Fin n → ℤ))

end TauCeti.SymmetricAlgebra
