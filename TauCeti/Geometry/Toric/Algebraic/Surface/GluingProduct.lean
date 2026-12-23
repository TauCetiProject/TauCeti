/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.LinearFactors
public import TauCeti.Geometry.Toric.Algebraic.Surface.PeriodMap

/-!
# Signed gluing product for the toric period map

The assignment `j` places each centre on a component. For a rational function `f` on
a component, take the residue norm of `f` itself at zero and of `f / X ^ d` at infinity.
Here `X` is the component coordinate and `d` is the sum of the signed multiplicities
on that component.

We use the permutation product formula imported from
`TauCeti.FieldTheory.FunctionField.Divisor.LinearFactors`. In the namespace
`TauCeti.Divisor`, the theorem
`prod_normResidueOrOne_infty_div_normResidueOrOne_adicOfIrreducible_X_of_principal_eq_sum_X_sub_C`
multiplies the residue norm ratios along any permutation of the components.

## Main result

* `TauCeti.SplitTorus.prod_normResidueOrOne_div_normResidueOrOne_eq_periodMap` identifies
  this product with the toric period character on a relation.

The formula assumes the prescribed principal divisors. Identifying the resulting
product with the geometric restriction of a line bundle is a separate step.

## References

* M. Gross, P. Hacking and S. Keel, *Birational geometry of cluster algebras*,
  arXiv:1309.2573, proof of Theorem 5.5.
-/

public section

open Polynomial TauCeti.AlgebraicGeometry TauCeti.Divisor

namespace TauCeti.SplitTorus

variable {N : Type*} [AddCommGroup N] {κ : Type*} [Fintype κ] (v : κ → N)
  {k α : Type*} [Field k] [Fintype α] [DecidableEq α]

/-- Let `j` assign each centre to its component. Suppose the divisor of each
function is the sum of those centres with multiplicities given by the relation,
minus their total multiplicity times infinity. The product over components of
the residue norm at infinity of the successor function divided there by the
corresponding power of the coordinate, over the residue norm at zero of the
current function, equals the signed period character (cf. the proof of Gross–Hacking–Keel,
Theorem 5.5). -/
theorem prod_normResidueOrOne_div_normResidueOrOne_eq_periodMap (t : κ → kˣ)
    (x : Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v)))
    (j : κ → α) (σ : Equiv.Perm α) (f : α → (RatFunc k)ˣ)
    (hf : ∀ a, principal (IsFunctionField.ratFunc k) (f a) =
      (∑ i with j i = a, x.toAdd.val i • WeilDivisor.ofPoint
        (Place.adicOfIrreducible (irreducible_X_sub_C (t i).val))) -
      (∑ i with j i = a, x.toAdd.val i) • WeilDivisor.ofPoint (Place.infty k)) :
    ∏ a, (Place.infty k).normResidueOrOne
        (f (σ a) / RatFunc.polyUnit X X_ne_zero ^ (∑ i with j i = σ a, x.toAdd.val i)) /
      (Place.adicOfIrreducible irreducible_X).normResidueOrOne (f a) = periodMap v t x := by
  rw [periodMap_apply, torusCharacter_def]
  exact
    prod_normResidueOrOne_infty_div_normResidueOrOne_adicOfIrreducible_X_of_principal_eq_sum_X_sub_C
      Finset.univ t x.toAdd.val j σ f hf

end TauCeti.SplitTorus
