/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Relabel
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Laurent

/-!
# Laurent polynomials as functions on a split torus

The Laurent ring `TauCeti.LaurentRing R sigma` is the additive monoid algebra of `sigma →₀ ℤ`, and
the coordinate ring of the split torus with coordinates `sigma` is the multiplicative one.
`AddMonoidAlgebra.toMultiplicativeAlgEquiv` identifies them. This file describes the two structures
used to move statements on Laurent polynomials to the torus: polynomials are evaluated at the
coordinate characters, and permutations of the variables relabel the characters.

## Main declarations

* `TauCeti.SplitTorus.toMultiplicativeAlgEquiv_algebraMap`: the image of a polynomial.
* `TauCeti.SplitTorus.toMultiplicativeAlgEquiv_laurentRenameEquiv`: the action of permutations.
-/

public section

namespace TauCeti.SplitTorus

variable {sigma R : Type*} [CommRing R]

/-- In the coordinate ring of the split torus, the value of a polynomial in the variables `sigma` is
its value at the coordinate characters. -/
theorem toMultiplicativeAlgEquiv_algebraMap (p : MvPolynomial sigma R) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ)
        (algebraMap (MvPolynomial sigma R) (LaurentRing R sigma) p) =
      MvPolynomial.aeval (fun i ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : R)) p := by
  rw [LaurentRing.algebraMap_eq_toLaurent]
  refine (AlgHom.congr_fun (LaurentRing.comp_toLaurent
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ)).toAlgHom) p).trans ?_
  simp [LaurentRing.X_def]

/-- Permuting the variables of a Laurent polynomial is relabelling the characters of the split
torus. -/
theorem toMultiplicativeAlgEquiv_laurentRenameEquiv [Fintype sigma] (e : Equiv.Perm sigma)
    (x : LaurentRing R sigma) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ)
        (laurentRenameEquiv R (LaurentRing R sigma) e x) =
      MonoidAlgebra.domCongr R R (characterRelabel e)
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R (sigma →₀ ℤ) x) := by
  rw [laurentRenameEquiv_laurentRing, LaurentRing.renameEquiv_apply]
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r => simp [LaurentRing.rename_single, Finsupp.equivMapDomain_eq_mapDomain]

end TauCeti.SplitTorus
