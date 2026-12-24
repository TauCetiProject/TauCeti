/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.Weight.PeterWeyl

/-!
# Monoid-algebra coalgebras are linearly reductive

A monoid algebra `k[G]` over a field `k` is spanned by its group-like elements, the standard
basis elements. A coalgebra over a field spanned by its group-like elements is linearly reductive
(`TauCeti.Coalgebra.isLinearlyReductive_of_groupLikeSetSpan_eq_top`), so `k[G]` is linearly
reductive, and every comodule over it is completely reducible.

For an abelian group `G`, `k[G]` is the coordinate Hopf algebra of the diagonalizable group `D(G)`.
Thus every diagonalizable group, and in particular every split torus, is linearly reductive over an
arbitrary field.

## Main declarations

* `TauCeti.Coalgebra.isLinearlyReductive_monoidAlgebra`: monoid-algebra coalgebras are linearly
  reductive over a field.
* `TauCeti.Comodule.isCompletelyReducible_monoidAlgebra`: every comodule over a monoid-algebra
  coalgebra over a field is completely reducible.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 3.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.12.
-/

public section

namespace TauCeti

universe u v w

/-- A monoid-algebra coalgebra over a field is linearly reductive. For a commutative group `G`,
this is the coordinate algebra statement that the diagonalizable group `D(G)` is linearly
reductive. -/
theorem Coalgebra.isLinearlyReductive_monoidAlgebra (k : Type u) (G : Type v) [Field k] :
    Coalgebra.IsLinearlyReductive.{u, max u v, w} k (MonoidAlgebra k G) :=
  Coalgebra.isLinearlyReductive_of_groupLikeSetSpan_eq_top
    (MonoidAlgebra.groupLikeSetSpan_eq_top k G)

/-- Every comodule over a monoid-algebra coalgebra over a field is completely reducible. -/
theorem Comodule.isCompletelyReducible_monoidAlgebra (k : Type u) (G : Type v) (V : Type w)
    [Field k] [AddCommMonoid V] [Module k V] [Comodule k (MonoidAlgebra k G) V] :
    Comodule.IsCompletelyReducible k (MonoidAlgebra k G) V :=
  (Coalgebra.isLinearlyReductive_monoidAlgebra k G).isCompletelyReducible

end TauCeti
