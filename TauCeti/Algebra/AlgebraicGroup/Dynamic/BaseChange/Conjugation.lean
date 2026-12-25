/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation

/-!
# Base change of a conjugate cocharacter

Conjugate cocharacters stay conjugate after extending scalars. The same
point works over the larger ring via its algebra map. Comparing generic
points lets the coefficient ring have finitely many units.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

variable {R H : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  (S : Type*) [CommSemiring S] [Algebra R S]

/-- Extending scalars carries conjugation by a rational point to conjugation
by the induced point over the larger ring. -/
@[simp]
theorem baseChangeCocharacter_conjCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] R)) :
    (l.conjCocharacter g).baseChangeCocharacter S =
      (l.baseChangeCocharacter S).conjCocharacter
        (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (Algebra.ofId R S) g)) := by
  apply genericPoint_injective
  rw [← baseChangePointsMulEquiv_genericPoint, genericPoint_conjCocharacter,
    ← constPoint_mapValue_ofId, map_mul, map_mul, map_inv, baseChangePointsMulEquiv_constPoint,
    baseChangePointsMulEquiv_genericPoint, genericPoint_self_conjCocharacter]

end BialgHom
