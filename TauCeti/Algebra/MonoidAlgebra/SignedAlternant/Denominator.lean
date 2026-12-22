/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.MonoidAlgebra.SignedAlternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

/-!
# The Weyl denominator formula for signed alternants

Let `ε : ι → S` be a labelling of a finite set and `l : ι → α` a map to a linear order that is
injective on each label. For an index `a` let `δ a` be the number of the `b` with the label of `a`
and `l b < l a`. Then

`∑ sgn(w) x ^ (δ ∘ w) = ∏ (x_a - x_b)`,

where the sum is over the permutations `w` that preserve the labels, and the product over the pairs
`(a, b)` with equal labels and `l b < l a`. This is Weyl's denominator formula for a product of
general linear groups, one for each label: the signed alternant of `δ` is the product over the
positive roots.

It is the denominator formula within the fibres of `ε` at a point of a commutative ring,
`TauCeti.sum_sign_smul_prod_pow_card_lt_eq_prod`, at the point with coordinates the monomials `x_a`.

A signed alternant is also the determinant of a matrix with a block for each label
(`TauCeti.signedAlternant_eq_det`).

## Main results

* `TauCeti.signedAlternant_eq_det`: a signed alternant is a determinant.
* `TauCeti.signedAlternant_card_lt_eq_prod`: the denominator formula.

## Provenance

The denominator formula is adapted from `New.Orbital.weyl_denominator`, and the determinant from
`New.Orbital.torusEval_alternant`, in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the labels
are signs, the coefficients are complex, and the determinant is that of the values on the torus.
-/

public section

open Finset

namespace TauCeti

open AddMonoidAlgebra Equiv Function

variable {ι S R A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S] [CommRing R]

omit [DecidableEq S] in
/-- The monomial `x ^ γ` is the product of the powers `x_a ^ γ a`. -/
private theorem prod_single_piSingle [AddCommMonoid A] (γ : ι → A) :
    ∏ a, (single (Pi.single a (γ a)) 1 : AddMonoidAlgebra R (ι → A)) = single γ 1 := by
  rw [prod_single, prod_const_one, univ_sum_single]

/-- **Signed alternants are determinants.** The signed alternant of `κ` for the labelling `ε` is
the determinant of the matrix with entry the monomial `x_a ^ κ b` at `(a, b)` if `ε a = ε b`, and
`0` otherwise. -/
theorem signedAlternant_eq_det [AddCommMonoid A] (ε : ι → S) (κ : ι → A) :
    signedAlternant R ε κ = (Matrix.of fun a b ↦ if ε a = ε b then
      (single (Pi.single a (κ b)) 1 : AddMonoidAlgebra R (ι → A)) else 0).det := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply, signedAlternant_def, sum_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  have hprod : ∏ a, (single (Pi.single a (κ (w a))) 1 : AddMonoidAlgebra R (ι → A)) =
      single (κ ∘ w) 1 := prod_single_piSingle (κ ∘ w)
  simp only [Matrix.transpose_apply, Matrix.of_apply, prod_ite_zero, mem_univ, true_implies, hprod,
    mem_fiberSubgroup, eq_comm (a := ε (w _))]
  split_ifs
  · rw [Units.smul_def, smul_single]
    simp
  · simp

/-- **Weyl's denominator formula** for the permutations preserving a labelling `ε`. Let `l` be a
map to a linear order that is injective on each label, and `δ a` the number of the `b` with
`ε b = ε a` and `l b < l a`. The signed alternant of `δ` is the product of `x_a - x_b` over the
pairs with `ε b = ε a` and `l b < l a`. -/
theorem signedAlternant_card_lt_eq_prod [AddCommMonoidWithOne A] {α : Type*} [LinearOrder α]
    {ε : ι → S} {l : ι → α} (hl : Injective fun a ↦ (ε a, l a)) :
    signedAlternant R ε (fun a ↦ (#{b | ε b = ε a ∧ l b < l a} : A)) =
      ∏ a, ∏ b with ε b = ε a ∧ l b < l a,
        (single (Pi.single a 1) 1 - single (Pi.single b 1) 1) := by
  classical
  rw [← sum_sign_smul_prod_pow_card_lt_eq_prod ε (fun a b hε h ↦ hl (Prod.ext hε h)),
    signedAlternant_def]
  -- The term of `w` on the left is the term of `w⁻¹` on the right.
  refine sum_equiv (Equiv.inv (Perm ι)) (fun w ↦ ?_) fun w _ ↦ ?_
  · simp only [mem_filter_univ, Equiv.inv_apply, ← mem_fiberSubgroup, inv_mem_iff]
  · let δ (a : ι) : A := #{b | ε b = ε a ∧ l b < l a}
    have hprod : ∏ a, (single (Pi.single (w⁻¹ a) 1) 1 : AddMonoidAlgebra R (ι → A)) ^
        #{b | ε b = ε a ∧ l b < l a} = single (δ ∘ w) 1 := by
      rw [← Equiv.prod_comp w, ← prod_single_piSingle]
      simp [δ, single_pow, ← Pi.single_smul]
    rw [Equiv.inv_apply, Perm.sign_inv, hprod, Units.smul_def, smul_single]
    simp [δ]

end TauCeti
