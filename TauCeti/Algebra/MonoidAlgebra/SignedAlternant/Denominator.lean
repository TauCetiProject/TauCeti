/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.MonoidAlgebra.SignedAlternant
import TauCeti.LinearAlgebra.Vandermonde.Block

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

The signed alternant is the determinant of a matrix with a block for each label
(`TauCeti.signedAlternant_eq_det`), and for the exponents `δ` the block of a label is a Vandermonde
matrix with its indices listed by increasing `l` (`Matrix.det_of_ite_pow_card_lt`).

## Main results

* `TauCeti.signedAlternant_eq_det`: a signed alternant is a determinant.
* `TauCeti.signedAlternant_card_lt`: the denominator formula.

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
      single (κ ∘ w) 1 := by
    -- `κ ∘ w` is `fun a ↦ κ (w a)` by definition
    rw [prod_single, prod_const_one, univ_sum_single fun a ↦ κ (w a)]
    rfl
  simp only [Matrix.transpose_apply, Matrix.of_apply, prod_ite_zero, mem_univ, true_implies, hprod,
    mem_fiberSubgroup, eq_comm (a := ε (w _))]
  split_ifs
  · rw [Units.smul_def, smul_single]
    simp
  · simp

/-- **Weyl's denominator formula** for the permutations preserving a labelling `ε`. Let `l` be a
map to a linear order that is injective on each label, and `δ a` the number of the `b` with
`ε b = ε a` and `l b < l a`. The signed alternant of `δ` is the product of `x_a - x_b` over the
pairs with `ε a = ε b` and `l b < l a`. -/
theorem signedAlternant_card_lt [AddCommMonoidWithOne A] {α : Type*} [LinearOrder α] {ε : ι → S}
    {l : ι → α} (hl : Injective fun a ↦ (ε a, l a)) :
    signedAlternant R ε (fun a ↦ (#{b | ε b = ε a ∧ l b < l a} : A)) =
      ∏ a, ∏ b with ε a = ε b ∧ l b < l a,
        (single (Pi.single a 1) 1 - single (Pi.single b 1) 1) := by
  rw [signedAlternant_eq_det, ← Matrix.det_of_ite_pow_card_lt hl]
  simp only [single_pow, one_pow, ← Pi.single_smul, nsmul_one]

end TauCeti
