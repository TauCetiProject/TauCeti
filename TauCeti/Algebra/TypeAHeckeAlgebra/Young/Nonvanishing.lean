/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Sandwich
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Parabolic

/-!
# The distinguished coefficient of a row-column Hecke sandwich

Let `s` and `t` be standard tableaux of the same shape and let `d` carry the labels of `t` to
those of `s`. Use the adjacent generators preserving a row of `s` on the left, and those preserving
a column of `t` on the right. Then `C_J(a) T_d C_K(b)` has PBW coefficient `1` at `d` for any
weights `a` and `b`, without a genericity assumption on the Hecke parameter.

Taking `s` row-superstandard, `t` column-superstandard, `a = q` and `b = -q⁻¹` gives the
row-symmetrizer/column-antisymmetrizer sandwich used in the integral construction of Specht modules.
For these reading tableaux the rows and columns are consecutive label blocks, so the parabolics
are the full row and column groups. The calculation proves nonvanishing at roots of unity as well
as at generic parameters; it does not assert simplicity or construct a cellular basis.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau BraidGroup

variable {R : Type*} [CommRing R] {q : Rˣ} {μ : YoungDiagram}

/-- The row-column sandwich attached to two standard tableaux has coefficient `1` at their
relabelling permutation, over every commutative coefficient ring. In particular this applies to
the full row and column parabolics of the respective reading tableaux. -/
@[simp]
theorem basisTw_repr_row_column_sandwich (s t : StandardYoungTableau μ) (a b : R) :
    (basisTw q (permCoxeterSystem μ.card)).repr
      (parabolicEigenSum (permCoxeterSystem μ.card) (levelParabolicSet (rowIndex s.toTableau)) a *
        Tw q (permCoxeterSystem μ.card) (relabelPerm t.toTableau s.toTableau) *
          parabolicEigenSum (permCoxeterSystem μ.card)
            (levelParabolicSet (colIndex t.toTableau)) b)
      (relabelPerm t.toTableau s.toTableau) = 1 := by
  exact basisTw_repr_parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_of_disjoint
    (permCoxeterSystem μ.card) _ _ a b
    (by simpa only [relabelPerm_inv] using s.isMinimalCosetRep_relabelPerm_rowIndex t)
    (t.isMinimalCosetRep_relabelPerm_colIndex s)
    (disjoint_parabolic_rowIndex_map_conj_relabelPerm s.toTableau t.toTableau)

/-- The row-column sandwich of two standard tableaux is nonzero over every nontrivial
commutative coefficient ring, including at singular Hecke parameters. -/
theorem row_column_sandwich_ne_zero [Nontrivial R] (s t : StandardYoungTableau μ) (a b : R) :
    parabolicEigenSum (permCoxeterSystem μ.card) (levelParabolicSet (rowIndex s.toTableau)) a *
      Tw q (permCoxeterSystem μ.card) (relabelPerm t.toTableau s.toTableau) *
        parabolicEigenSum (permCoxeterSystem μ.card)
          (levelParabolicSet (colIndex t.toTableau)) b ≠ 0 := by
  exact parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_ne_zero
    (permCoxeterSystem μ.card) _ _ a b
    (by simpa only [relabelPerm_inv] using s.isMinimalCosetRep_relabelPerm_rowIndex t)
    (t.isMinimalCosetRep_relabelPerm_colIndex s)
    (disjoint_parabolic_rowIndex_map_conj_relabelPerm s.toTableau t.toTableau)

end TauCeti.TypeAHeckeAlgebra
