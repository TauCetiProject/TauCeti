/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Ascent.Basic

/-!
# Linearly reductive closed subgroups under base change

Linear reductivity of a closed subgroup survives every extension of the base field, because the
quotient by the base-changed Hopf ideal is isomorphic to the scalar extension of the quotient
coalgebra.

## Main declarations

* `TauCeti.HopfIdeal.isLinearlyReductive_quotient_baseChangeHopfIdeal`: linear reductivity of a
  closed subgroup survives every extension of the base field.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.
-/

public section

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}

/-- Linear reductivity of a closed subgroup survives every extension `K / k` of the base field:
the quotient by the scalar-extended Hopf ideal is the scalar extension of the quotient
coalgebra. -/
theorem isLinearlyReductive_quotient_baseChangeHopfIdeal (I : HopfIdeal k H) (K : Type u)
    [Field K] [Algebra k K]
    (hI : Coalgebra.IsLinearlyReductive.{u, u, u} k (H ⧸ I.toIdeal)) :
    Coalgebra.IsLinearlyReductive.{u, u, u} K
      (CommHopfAlgCat.baseChange (K := K) H ⧸
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).toIdeal) :=
  (Coalgebra.isLinearlyReductive_iff_of_coalgEquiv K
    (_root_.CommHopfAlgCat.ofIso
      (CommHopfAlgCat.quotientBaseChangeIso (K := K) I)).toCoalgEquiv).mpr
    (Coalgebra.IsLinearlyReductive.baseChange K hI)

end TauCeti.HopfIdeal
