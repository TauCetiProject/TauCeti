/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Polynomial reduction and evaluation along quotient maps

For a ring homomorphism `f : A →+* B` carrying an ideal `I` of `A` into an ideal `J` of `B`,
reducing a polynomial `P : A[X]` along `f` and modulo `J` agrees with reducing `P` modulo `I` and
mapping coefficients along `Ideal.quotientMap J f h` (`RingHom.polynomialMap_quotientMk_eq`), and
evaluation commutes accordingly (`RingHom.eval_polynomialMap_quotientMap`).
-/

public section

open scoped Polynomial

namespace RingHom

variable {A B : Type*} [Ring A] [Ring B]

/-- Reducing a polynomial `P : A[X]` along `f : A →+* B` and modulo `J : Ideal B` agrees with
reducing `P` modulo `I : Ideal A` and pushing coefficients forward along the induced residue map
`A ⧸ I →+* B ⧸ J`. -/
theorem polynomialMap_quotientMk_eq (f : A →+* B) {I : Ideal A} {J : Ideal B}
    [I.IsTwoSided] [J.IsTwoSided] (h : I ≤ J.comap f) (P : A[X]) :
    (P.map f).map (Ideal.Quotient.mk J) =
      (P.map (Ideal.Quotient.mk I)).map (Ideal.quotientMap J f h) := by
  rw [Polynomial.map_map, Polynomial.map_map, Ideal.quotientMap_comp_mk]

/-- Evaluation of the modulo-`J` reduction of `P.map f` at the image of `a : A ⧸ I` equals the
image of the evaluation of the modulo-`I` reduction of `P` at `a`. -/
theorem eval_polynomialMap_quotientMap (f : A →+* B) {I : Ideal A} {J : Ideal B}
    [I.IsTwoSided] [J.IsTwoSided] (h : I ≤ J.comap f) (P : A[X]) (a : A ⧸ I) :
    Polynomial.eval (Ideal.quotientMap J f h a) ((P.map f).map (Ideal.Quotient.mk J)) =
      Ideal.quotientMap J f h (Polynomial.eval a (P.map (Ideal.Quotient.mk I))) := by
  rw [polynomialMap_quotientMk_eq f h P, Polynomial.eval_map, ← Polynomial.eval₂_id]
  simpa only [RingHom.comp_id] using
    (Polynomial.hom_eval₂ (P.map (Ideal.Quotient.mk I)) (RingHom.id _)
      (Ideal.quotientMap J f h) a).symm

end RingHom
