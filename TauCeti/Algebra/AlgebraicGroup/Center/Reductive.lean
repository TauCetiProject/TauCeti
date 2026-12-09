/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility

/-!
# The center of a reductive group in characteristic zero

The scheme-theoretic center of a reductive group over a field of characteristic zero is of
multiplicative type. Such a group is linearly reductive
(`TauCeti.reductiveCommHopfAlgProperty.linearlyReductive`), and the center of a linearly
reductive affine group is of multiplicative type
(`TauCeti.linearlyReductiveCommHopfAlgProperty.multiplicativeType_center`).

The characteristic-zero hypothesis is used only for linear reductivity. In positive
characteristic a connected reductive group is linearly reductive only when it is a torus, so this
argument does not reach the center of a general reductive group there.

## References

* B. Conrad, *Reductive group schemes*, Theorem 3.3.4, for the center of a reductive group.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 22, for linear reductivity in characteristic
  zero.
-/

public section

namespace TauCeti

universe u

/-- **The center of a reductive group over a field of characteristic zero is of multiplicative
type.** -/
theorem reductiveCommHopfAlgProperty.multiplicativeType_center {k : Type u} [Field k]
    [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k H) :
    multiplicativeTypeCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (CommHopfAlgCat.centerDefiningIdeal H.obj)) :=
  hH.linearlyReductive.multiplicativeType_center

end TauCeti
