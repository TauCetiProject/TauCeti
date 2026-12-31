/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# Products of circle-valued additive characters and their conjugates

Complex conjugation inverts a circle-valued character, so a product of scalar multiples of
characters and of conjugates of such multiples is a scalar multiple of a single character.

## Main results

* `TauCeti.prod_mul_addChar_mul_prod_conj`: the product of the terms `d i * ψ i x` over `u` and of
  their conjugates over `v` is a multiple of `((∏ i ∈ u, ψ i) / ∏ i ∈ v, ψ i) x`.
-/

public section

open scoped ComplexConjugate

namespace TauCeti

/-- A product over `u` of the terms `d i * ψ i x` and over `v` of their conjugates is a multiple of
the value at `x` of the character `(∏ i ∈ u, ψ i) / ∏ i ∈ v, ψ i`. -/
theorem prod_mul_addChar_mul_prod_conj {G ι : Type*} [AddCommGroup G] (u v : Finset ι)
    (d : ι → ℂ) (ψ : ι → AddChar G Circle) (x : G) :
    (∏ i ∈ u, d i * ψ i x) * ∏ i ∈ v, conj (d i * ψ i x) =
      ((∏ i ∈ u, d i) * ∏ i ∈ v, conj (d i)) *
        (((∏ i ∈ u, ψ i) / ∏ i ∈ v, ψ i : AddChar G Circle) x : ℂ) := by
  rw [AddChar.div_apply', div_eq_mul_inv]
  simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, prod_apply, Circle.coe_prod, map_prod,
    map_mul, Finset.prod_mul_distrib]
  ring

end TauCeti
