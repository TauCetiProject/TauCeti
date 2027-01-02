/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.FiniteFreeResolution.Ring
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.Group.Equiv.Pi
import TauCeti.Algebra.Module.FiniteFreeResolution.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.MonoidAlgebra

/-!
# Finite free resolutions over group rings

Adjoining an infinite cyclic factor to a commutative monoid amounts to adjoining a Laurent
variable. Iteration shows that finite free resolutions pass from a coefficient ring `A` to
the group algebra of a free abelian group of finite rank over `A`.
-/

public section

namespace TauCeti.Module.HasFiniteFreeResolutions

variable {A : Type*} [CommRing A]

/-- Adjoining an infinite cyclic factor preserves finite free resolutions. -/
theorem monoidAlgebra_prod_int {G : Type*} [CommMonoid G]
    (h : HasFiniteFreeResolutions (MonoidAlgebra A G)) :
    HasFiniteFreeResolutions (MonoidAlgebra A (G × Multiplicative ℤ)) :=
  h.laurentPolynomial.of_ringEquiv (laurentPolynomialRingEquivMonoidAlgebraProd A G)

/-- If every finite `A`-module has a finite free resolution, the same holds for
the group ring `A[ℤʳ]`. -/
theorem monoidAlgebra_freeAbelian (hA : HasFiniteFreeResolutions A) (r : ℕ) :
    HasFiniteFreeResolutions (MonoidAlgebra A (Multiplicative (Fin r → ℤ))) := by
  induction r with
  | zero =>
    exact hA.of_ringEquiv (MonoidAlgebra.uniqueRingEquiv (R := A)
      (Multiplicative (Fin 0 → ℤ))).symm
  | succ r ih =>
    let e := Fin.prodMultiplicativeEquiv ℤ r
    exact ih.monoidAlgebra_prod_int.of_ringEquiv (MonoidAlgebra.mapDomainRingEquiv A e)

end TauCeti.Module.HasFiniteFreeResolutions
