/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure

/-!
# Rational points of dynamic subgroups are dense

Let `λ` be a cocharacter of a smooth affine group `G` of finite type over an algebraically closed
field `k`. The subgroups `U(λ)` and `Z(λ)` of `G` are smooth, hence reduced, so each of them is the
Zariski closure of its group of rational points.

## Main declarations

* `BialgHom.vanishingIdeal_unipotent`: the closure of `U(λ)(k)` is `U(λ)`.
* `BialgHom.vanishingIdeal_levi`: the closure of `Z(λ)(k)` is `Z(λ)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.b and Chapter 13.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.HopfIdeal

namespace BialgHom

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k)

/-- **The rational points of `U(λ)` are dense in it**, for a cocharacter `λ` of a smooth group over
an algebraically closed field. -/
@[simp]
theorem vanishingIdeal_unipotent :
    vanishingIdeal (unipotent k l) = l.unipotentDefiningHopfIdeal := by
  have : IsReduced (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) := isReduced_of_smooth k _
  rw [← vanishingIdeal_quotientPointsSubgroup l.unipotentDefiningHopfIdeal,
    quotientPointsSubgroup_unipotentDefiningHopfIdeal]

/-- **The rational points of `Z(λ)` are dense in it**, for a cocharacter `λ` of a smooth group over
an algebraically closed field. -/
@[simp]
theorem vanishingIdeal_levi : vanishingIdeal (levi k l) = leviDefiningHopfIdeal l := by
  have : IsReduced (H ⧸ (leviDefiningHopfIdeal l).toIdeal) := isReduced_of_smooth k _
  rw [← vanishingIdeal_quotientPointsSubgroup (leviDefiningHopfIdeal l),
    quotientPointsSubgroup_leviDefiningHopfIdeal]

end BialgHom
