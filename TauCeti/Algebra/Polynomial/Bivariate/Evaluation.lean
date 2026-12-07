/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# Naturality of bivariate polynomial evaluation

Simultaneous evaluation commutes with algebra homomorphisms and scalar extension.

## Provenance

Xiangmiao Yin proved naturality for Laurent series in
[Cox.bivariateLaurentEvalHom_map](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/LaurentPolynomialEvaluation.lean#L95-L102).
Here the coefficient and evaluation maps may form any commuting square.
-/

public section

open scoped Polynomial.Bivariate

namespace Polynomial

/-- Mapping an evaluation along a commuting square of coefficient maps agrees with evaluating
the image polynomial at the image point. -/
theorem map_aevalAeval_eq_aevalAeval_map {R S A B : Type*}
    [CommSemiring R] [CommSemiring S] [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra S B]
    {φ : R →+* S} (ψ : A →+* B) (h : (algebraMap S B).comp φ = ψ.comp (algebraMap R A))
    (a b : A) (P : R[X][Y]) :
    ψ (aevalAeval a b P) = aevalAeval (ψ a) (ψ b) (P.map (mapRingHom φ)) := by
  rw [aevalAeval_eq_eval₂, hom_eval₂, aevalAeval_eq_eval₂, eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro x
    simpa using (DFunLike.congr_fun h x).symm
  · simp

/-- Algebra homomorphisms commute with simultaneous evaluation in two variables. -/
theorem map_aevalAeval {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (a b : A) (P : R[X][Y]) :
    φ (aevalAeval a b P) = aevalAeval (φ a) (φ b) P := by
  simpa using map_aevalAeval_eq_aevalAeval_map (φ := RingHom.id R) φ.toRingHom
    (by ext; simp) a b P

/-- Mapping coefficients preserves evaluation when the two coefficient maps into the target
agree. -/
theorem aevalAeval_map_of_comp_eq {R S A : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring A] [Algebra R A] [Algebra S A] {φ : R →+* S}
    (h : (algebraMap S A).comp φ = algebraMap R A) (a b : A) (P : R[X][Y]) :
    aevalAeval a b (P.map (mapRingHom φ)) = aevalAeval a b P := by
  simpa using (map_aevalAeval_eq_aevalAeval_map (RingHom.id A) (by simpa using h) a b P).symm

end Polynomial
