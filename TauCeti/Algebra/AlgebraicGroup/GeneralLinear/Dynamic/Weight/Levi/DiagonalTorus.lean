/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.DiagonalTorus
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive

/-!
# Injective-weight Levis are linearly reductive

For a weight `w : Fin n → ℤ`, the dynamic Levi subgroup of the weight cocharacter of `w` is the
weight Levi, the group scheme of the invertible matrices whose `(i,j)` entry vanishes when
`w i ≠ w j`. If `w` is injective, this is the diagonal torus
(`TauCeti.GeneralLinear.weightLeviDiagonalCoordinateIso`), so it is linearly reductive over every
field.

## Main declarations

* `TauCeti.GeneralLinear.isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter`: over a
  field, this Levi is linearly reductive in every characteristic.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12--13.
* T. A. Springer, *Linear Algebraic Groups*, Sections 6.2--6.3.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k]

/-- The dynamic Levi subgroup of `GLₙ` defined by an injective weight vector is the diagonal torus,
so it is linearly reductive in every characteristic. -/
theorem isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter {n : ℕ}
    {w : Fin n → ℤ} (hw : Function.Injective w) :
    Coalgebra.IsLinearlyReductive.{u, u, u} k
      (coordinateHopfAlgebra k n ⧸
        (Cocharacter.leviDefiningHopfIdeal (weightCocharacter (R := k) w)).toIdeal) := by
  rw [Dynamic.leviDefiningHopfIdeal_weightCocharacter]
  exact (linearlyReductiveCommHopfAlgProperty_iff k (weightLeviCoordinateHopfAlgebra k w)).mp
    ((linearlyReductiveCommHopfAlgProperty.{u, u} k).prop_of_iso
      (weightLeviDiagonalCoordinateIso k w hw).symm
      (linearlyReductiveCommHopfAlgProperty_monoidAlgebra k _))

end TauCeti.GeneralLinear
