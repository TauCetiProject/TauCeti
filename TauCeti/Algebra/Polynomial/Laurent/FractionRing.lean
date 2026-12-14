/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The generic unit in the Laurent fraction field

`LaurentPolynomial.fractionGenericUnit` is the image of the Laurent variable as a unit of the
fraction field of `ℤ[v, v⁻¹]`. Its value is characterized by
`LaurentPolynomial.val_fractionGenericUnit`.
-/

public section

namespace LaurentPolynomial

/-- The generic parameter `v` of `ℤ[v, v⁻¹]`, as a unit of the fraction field `ℚ(v)`. -/
noncomputable def fractionGenericUnit : (FractionRing (LaurentPolynomial ℤ))ˣ :=
  Units.map (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) :
    LaurentPolynomial ℤ →* FractionRing (LaurentPolynomial ℤ)) (LaurentPolynomial.genericUnit ℤ)

/-- The value of `fractionGenericUnit` is the image of the generic unit `v`. -/
@[simp]
theorem val_fractionGenericUnit :
    (fractionGenericUnit : FractionRing (LaurentPolynomial ℤ)) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
        (LaurentPolynomial.genericUnit ℤ) := by
  rw [fractionGenericUnit, Units.coe_map, MonoidHom.coe_ofClass]

end LaurentPolynomial
