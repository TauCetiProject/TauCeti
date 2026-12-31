/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Relabel
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic

/-!
# Laurent polynomials as functions on a split torus

The Laurent ring `TauCeti.LaurentRing R sigma` is the additive monoid algebra of `sigma →₀ ℤ`, and
the coordinate ring of the split torus with coordinates `sigma` is the multiplicative one.
`AddMonoidAlgebra.toMultiplicativeAlgEquiv` identifies them. This file shows that under this
identification, permuting the variables is relabelling the characters. The variables may be infinite
in number.

## Main declarations

* `Equiv.Perm.toMultiplicativeAlgEquiv_rename`: the action of permutations.
-/

public section

open TauCeti

/-- Permuting the variables of a Laurent polynomial is relabelling the characters of the split
torus. -/
@[simp]
theorem Equiv.Perm.toMultiplicativeAlgEquiv_rename {sigma R : Type*} [CommSemiring R]
    (e : Equiv.Perm sigma) (x : LaurentRing R sigma) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ) (LaurentRing.rename e x) =
      MonoidAlgebra.domCongr R R (SplitTorus.characterRelabel e)
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ) x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r => simp [LaurentRing.rename_single, Finsupp.equivMapDomain_eq_mapDomain]
