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

The assignment `j` places each centre on a component. Evaluate a rational function
`f` in the frame `f` at zero and `f / X ^ d` at infinity, where `X` is the component
coordinate and `d` is the sum of the signed multiplicities on that component.

* `prod_normResidueOrOne_div_normResidueOrOne_of_principal_eq` multiplies the residue
  norm ratios along any permutation of the components.
* `prod_normResidueOrOne_div_normResidueOrOne_eq_periodMap` identifies this product
  with the toric period character on a relation.

These statements assume the divisors and the frames. Identifying them with the
geometric restriction of a line bundle is a separate step.

## References

* M. Gross, P. Hacking and S. Keel, *Birational geometry of cluster algebras*,
  arXiv:1309.2573, proof of Theorem 5.5.
-/

public section

open Polynomial TauCeti.AlgebraicGeometry TauCeti.Divisor

namespace TauCeti.Divisor

variable {k ι α : Type*} [Field k] [Fintype α] [DecidableEq α]

/-- Let `j` assign each centre to a component. On component `a`, the divisor of `f a` is
the sum of the centres with their signed multiplicities minus the total multiplicity
times infinity. Divide by the corresponding power of `X` before evaluating at infinity.
The product of ratios of normalized residue norms is `∏ i ∈ s, (-(t i)⁻¹) ^ x i`.
For a boundary cycle the permutation sends a component to its successor. -/
theorem prod_normResidueOrOne_div_normResidueOrOne_of_principal_eq
    (s : Finset ι) (t : ι → kˣ) (x : ι → ℤ)
    (j : ι → α) (σ : Equiv.Perm α) (f : α → (RatFunc k)ˣ)
    (hf : ∀ a, principal (IsFunctionField.ratFunc k) (f a) =
      (∑ i ∈ s with j i = a, x i • WeilDivisor.ofPoint
        (Place.adicOfIrreducible (irreducible_X_sub_C (t i).val))) -
      (∑ i ∈ s with j i = a, x i) • WeilDivisor.ofPoint (Place.infty k)) :
    ∏ a, (Place.infty k).normResidueOrOne
        (f (σ a) / RatFunc.polyUnit X X_ne_zero ^ (∑ i ∈ s with j i = σ a, x i)) /
      (Place.adicOfIrreducible irreducible_X).normResidueOrOne (f a) =
        ∏ i ∈ s, (-(t i)⁻¹) ^ x i := by
  let g (a : α) := (Place.infty k).normResidueOrOne
    (f a / RatFunc.polyUnit X X_ne_zero ^ (∑ i ∈ s with j i = a, x i))
  rw [Finset.prod_div_distrib, Equiv.prod_comp σ g, ← Finset.prod_div_distrib,
    ← Finset.prod_fiberwise s j]
  exact Finset.prod_congr rfl fun a _ ↦
    normResidueOrOne_div_normResidueOrOne_of_principal_eq _ t x (hf a)

end TauCeti.Divisor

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
  exact prod_normResidueOrOne_div_normResidueOrOne_of_principal_eq
    Finset.univ t x.toAdd.val j σ f hf

end TauCeti.SplitTorus
