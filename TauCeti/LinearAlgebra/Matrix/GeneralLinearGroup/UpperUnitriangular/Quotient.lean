/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# The quotient of the general linear group by the upper-unitriangular matrices

For a ring `R` this file introduces the quotient `Uₘ(R) \ GLₘ(R)` by left multiplication.

## Main definitions

* `TauCeti.UpperUnitriangularQuotient`: the quotient `Uₘ(R) \ GLₘ(R)`.

## Main results

* `TauCeti.UpperUnitriangularQuotient.out_mk_of_subsingleton`: for `m` with at most one element, the
  representative of a coset is its only element.
-/

public section

open Matrix

namespace TauCeti

section Quotient

variable (m : Type*) [Fintype m] [LinearOrder m] (R : Type*) [Ring R]

/-- The quotient `Uₘ(R) \ GLₘ(R)`: the orbits of the upper-unitriangular matrices acting by left
multiplication. `GLₘ(R)` acts on it by right translation, `U x ↦ U (x g)`, written
`MulOpposite.op g • q`. -/
abbrev UpperUnitriangularQuotient : Type _ :=
  MulAction.orbitRel.Quotient (upperUnitriangularGroup m R) (GL m R)

end Quotient

/-- If `m` has at most one element, then `Uₘ(R)` is trivial, and the representative of a coset is
its only element. -/
@[simp]
theorem UpperUnitriangularQuotient.out_mk_of_subsingleton {m R : Type*} [Fintype m]
    [LinearOrder m] [Subsingleton m] [Ring R] (g : GL m R) :
    (Quotient.mk _ g : UpperUnitriangularQuotient m R).out = g := by
  obtain ⟨u, hu⟩ := MulAction.orbitRel_apply.1
    (Quotient.mk_out (s := MulAction.orbitRel (upperUnitriangularGroup m R) (GL m R)) g)
  have hu₁ : u = 1 :=
    UpperUnitriangularGroup.ext fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
  rw [← hu, hu₁]
  exact one_smul _ g

end TauCeti
