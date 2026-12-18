/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Frobenius.Product
public import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Frobenius products over finite fields

The degree of the minimal polynomial gives the length of the Frobenius orbit.
Thus the product over the extension repeats the product over this orbit once
for each degree of the extension over the residue field.
-/

public section

namespace TauCeti

variable {M : Type*} [Monoid M]

/-- Over a finite extension `L / k`, the number of repetitions of the product at a point of
the multiplicative group is the extension degree divided by its residue degree. -/
theorem FiniteField.frobeniusProduct_finrank (k : Type*) [Field k] [Finite k]
    {L : Type*} [Field L] [Finite L] [Algebra k L] (C : Lˣ → M) (a : Lˣ) :
    frobeniusProduct (Nat.card k) C (Module.finrank k L) a =
      frobeniusProduct (Nat.card k) C (minpoly k (a : L)).natDegree a ^
        (Module.finrank k L / (minpoly k (a : L)).natDegree) := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  have hi := Algebra.IsIntegral.isIntegral (R := k) (a : L)
  have hfix : a ^ (Fintype.card k ^ (minpoly k (a : L)).natDegree) = a := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, pow_card_pow_natDegree_minpoly k hi]
  have hd := minpoly.degree_dvd hi
  rw [← frobeniusProduct_mul_of_pow_eq hfix, Nat.mul_div_cancel' hd]

end TauCeti
