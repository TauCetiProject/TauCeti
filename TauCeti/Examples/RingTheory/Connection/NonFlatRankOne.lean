/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.Connection.Integrable.Basic

/-!
# Non-flat rank-one connection on the affine plane

The rank-one connection `∇(1) = y dx` on `R[x, y]` over any nontrivial commutative ring `R` has
`[∇_{∂_x}, ∇_{∂_y}](1) = -1 ≠ 0 = ∇_{[∂_x, ∂_y]}(1)` and `K_∇(1) = 1 ⊗ (dy ∧ dx) ≠ 0`, so it is
neither flat nor integrable.

## Main definitions

* `TauCeti.Examples.nonFlatPlaneConnection`: the rank-one connection `∇(1) = y dx` on `R[x, y]`.

## Main results

* `TauCeti.Examples.evalCurvature_nonFlatPlaneConnection`: `evalCurvature ∂_x ∂_y 1 = -1`.
* `TauCeti.Examples.not_isFlat_nonFlatPlaneConnection`: `∇` is not flat.
* `TauCeti.Examples.not_isIntegrable_nonFlatPlaneConnection`: `∇` is not integrable.
* `TauCeti.Examples.curvature_nonFlatPlaneConnection_one` and
  `TauCeti.Examples.curvature_nonFlatPlaneConnection_one_ne_zero`: `K_∇(1) = 1 ⊗ (dy ∧ dx) ≠ 0`.
-/

public section

open scoped KaehlerDifferential TensorProduct

namespace TauCeti.Examples

open MvPolynomial TauCeti.ModuleConnection

variable (R : Type*) [CommRing R]

/-- The rank-one connection `∇(f) = df + f · y dx` on `R[x, y]` over `R`. -/
noncomputable def nonFlatPlaneConnection :
    ModuleConnection (KaehlerDifferential.D R (MvPolynomial (Fin 2) R))
      (MvPolynomial (Fin 2) R) :=
  (KaehlerDifferential.D R (MvPolynomial (Fin 2) R)).rankOneConnection
    (X (R := R) (1 : Fin 2) •
      KaehlerDifferential.D R (MvPolynomial (Fin 2) R) (X (R := R) (0 : Fin 2)))

/-- On `1 ∈ R[x, y]`, `[∇_{∂_x}, ∇_{∂_y}] - ∇_{[∂_x, ∂_y]}` evaluates to `-1`. -/
theorem evalCurvature_nonFlatPlaneConnection :
    (nonFlatPlaneConnection R).evalCurvature (pderiv (R := R) (0 : Fin 2))
      (pderiv (R := R) (1 : Fin 2)) 1 = -1 := by
  have hlie : ⁅pderiv (R := R) (0 : Fin 2), pderiv (R := R) (1 : Fin 2)⁆ = 0 := by
    apply Derivation.ext
    intro p
    simp [Derivation.commutator_apply, pderiv_comm]
  simp [nonFlatPlaneConnection, evalCurvature_apply, evalDerivation_rankOneConnection, hlie,
    Ring.lie_def, Module.End.mul_eq_comp]

/-- For any nontrivial commutative ring `R`, `∇(1) = y dx` on `R[x, y]` is not flat. -/
theorem not_isFlat_nonFlatPlaneConnection [Nontrivial R] :
    ¬(nonFlatPlaneConnection R).IsFlat := by
  intro h
  have h0 : (-1 : MvPolynomial (Fin 2) R) = 0 := by
    rw [← evalCurvature_nonFlatPlaneConnection R]
    exact congrArg (· 1)
      ((isFlat_iff_forall_evalCurvature_eq_zero (c := nonFlatPlaneConnection R)).mp h _ _)
  exact one_ne_zero (neg_eq_zero.mp h0)

/-- For any nontrivial commutative ring `R`, `∇(1) = y dx` on `R[x, y]` is not integrable. -/
theorem not_isIntegrable_nonFlatPlaneConnection [Nontrivial R] :
    ¬(nonFlatPlaneConnection R).IsIntegrable
      (KaehlerDeRham.isExtDeriv_extDeriv R (MvPolynomial (Fin 2) R)) :=
  fun h ↦ not_isFlat_nonFlatPlaneConnection R h.isFlat

/-- The curvature of `∇(1) = y dx` at `1` is `1 ⊗ (dy ∧ dx)`. -/
theorem curvature_nonFlatPlaneConnection_one :
    (nonFlatPlaneConnection R).curvature
        (KaehlerDeRham.isExtDeriv_extDeriv R (MvPolynomial (Fin 2) R)) 1 =
      (1 : MvPolynomial (Fin 2) R) ⊗ₜ[MvPolynomial (Fin 2) R]
        (ExteriorAlgebra.ι (MvPolynomial (Fin 2) R)
            (KaehlerDifferential.D R (MvPolynomial (Fin 2) R) (X (R := R) (1 : Fin 2))) *
          ExteriorAlgebra.ι (MvPolynomial (Fin 2) R)
            (KaehlerDifferential.D R (MvPolynomial (Fin 2) R) (X (R := R) (0 : Fin 2)))) := by
  simp [nonFlatPlaneConnection, curvature_rankOneConnection, KaehlerDeRham.extDeriv_smul,
    KaehlerDeRham.extDeriv_ι_D]

/-- For any nontrivial commutative ring `R`, the curvature `K_∇(1) = 1 ⊗ (dy ∧ dx)` is nonzero. -/
theorem curvature_nonFlatPlaneConnection_one_ne_zero [Nontrivial R] :
    (nonFlatPlaneConnection R).curvature
        (KaehlerDeRham.isExtDeriv_extDeriv R (MvPolynomial (Fin 2) R)) 1 ≠ 0 := by
  intro h
  apply not_isIntegrable_nonFlatPlaneConnection R
  rw [nonFlatPlaneConnection, isIntegrable_rankOneConnection_iff]
  rw [nonFlatPlaneConnection, curvature_rankOneConnection] at h
  have h' := congrArg (TensorProduct.lid (MvPolynomial (Fin 2) R) _) h
  simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using h'

end TauCeti.Examples
