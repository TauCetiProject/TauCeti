/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Moments
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Sign.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-! # Sign moments of a finite sample of monoid homomorphisms

Let `S` be a finite sample, and let each sample point `a` evaluate a commutative monoid `B`
of query inputs by a monoid homomorphism `ev a : B →* R` into a linearly ordered commutative
ring. For a tuple of tests `q : J → B`, the point `a` has the sign word
`fun j => SignType.sign (ev a (q j))`. Sign is multiplicative, so the sum over the sample of
the signs of a product `∏ j, q j ^ e j` is a moment of the occurrence counts of these sign
words (`sum_sign_prod_pow`, `mulVec_occCount_sign`). An invertible square restriction of
`fullMatrix` to covering columns therefore recovers the counts from the sign sums
(`inv_fullMatrix_submatrix_mulVec_sign`).

The points of a finite set of an ordered ring evaluating polynomials, and the algebra maps
from a finite-dimensional algebra to a real closed field, are both such samples. The
polynomial forms, such as `Finset.mulVec_signCount` and
`Finset.inv_fullMatrix_submatrix_mulVec_signSum`, are specializations of these statements.

## References

S. Basu, R. Pollack, M.-F. Roy,
[*Algorithms in Real Algebraic Geometry*, second edition]
(https://doi.org/10.1007/3-540-33099-2), Proposition 10.59 and Algorithm 10.11.
-/

public section

open scoped Matrix
open Function (occCount)

namespace TauCeti.SignDetermination

variable {S B R J : Type*} [Fintype S] [CommMonoid B] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R] [Fintype J]

/-- The sum of the signs of a product of powers of the tests is the corresponding moment of
the observed sign words. -/
theorem sum_sign_prod_pow {K : Type*} [CommRing K] (ev : S → B →* R) (q : J → B)
    (e : J → ℕ) :
    ∑ a, (SignType.sign (ev a (∏ j, q j ^ e j)) : K) =
      ∑ a, ∏ j, (SignType.sign (ev a (q j)) : K) ^ e j := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := map_prod ((SignType.castHom : SignType →*₀ K).toMonoidHom.comp
    ((signHom : R →*₀ SignType).toMonoidHom.comp (ev a))) (fun j => q j ^ e j) Finset.univ
  simp only [MonoidHom.comp_apply, map_pow] at h
  exact h

/-- **The finite-sample moment identity.** Distinct candidate columns containing every
attained sign word satisfy the moment equations for any exponent rows: the matrix with
entries `∏ j, σ_j ^ e_j` maps the vector of counts to the sums of signs of products. -/
theorem mulVec_occCount_sign {C I K : Type*} [Fintype C] [CommRing K] (ev : S → B →* R)
    (q : J → B) (columns : C → J → SignType) (rows : I → J → ℕ)
    (hinj : Function.Injective columns)
    (cover : ∀ a, ∃ c, columns c = fun j => SignType.sign (ev a (q j))) :
    (Matrix.of fun i c => ∏ j, (columns c j : K) ^ rows i j) *ᵥ
        (fun c => (occCount (fun a j => SignType.sign (ev a (q j))) (columns c) : K)) =
      fun i => ∑ a, (SignType.sign (ev a (∏ j, q j ^ rows i j)) : K) := by
  simp_rw [sum_sign_prod_pow]
  exact Function.mulVec_occCount _ columns hinj cover fun i σ => ∏ j, (σ j : K) ^ rows i j

/-- An invertible square restriction of `fullMatrix` to columns containing every attained
sign word recovers their counts from the sums of signs on its rows. -/
theorem inv_fullMatrix_submatrix_mulVec_sign {C : Type*} [Fintype C] [DecidableEq C]
    (ev : S → B →* R) (q : J → B) (columns : C → J → SignType) (rows : C → J → Fin 3)
    (cover : ∀ a, ∃ c, columns c = fun j => SignType.sign (ev a (q j)))
    (hunit : IsUnit ((fullMatrix J).submatrix rows columns)) :
    ((fullMatrix J).submatrix rows columns)⁻¹ *ᵥ
        (fun c => ∑ a, (SignType.sign (ev a (∏ j, q j ^ (rows c j).val)) : ℚ)) =
      fun c => (occCount (fun a j => SignType.sign (ev a (q j))) (columns c) : ℚ) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hm := mulVec_occCount_sign (K := ℚ) ev q columns (fun c j => (rows c j).val)
    (Matrix.injective_col_indices_of_det_submatrix_ne_zero hdet.ne_zero) cover
  rw [of_prod_pow_eq_fullMatrix_submatrix] at hm
  rw [← hm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end TauCeti.SignDetermination
