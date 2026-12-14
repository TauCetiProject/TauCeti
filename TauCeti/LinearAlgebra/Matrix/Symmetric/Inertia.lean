/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.Polynomial.Coeff.SignVariations
import TauCeti.Algebra.Polynomial.RuleOfSigns.Reflection
import TauCeti.LinearAlgebra.Matrix.Symmetric.RealClosed
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# The inertia of a symmetric matrix from its characteristic polynomial

Let `H` be a symmetric matrix over a real closed field `R`, with characteristic polynomial
`p = det(X • 1 - H)`. Its positive index of inertia is the number `Var(p(X))` of sign variations
of the coefficients of `p`, its negative index of inertia is `Var(p(-X))`, and its nullity is the
multiplicity `p.natTrailingDegree` of the root `0` of `p`.

The proof diagonalizes `H = P D Pᵀ` with `P` orthogonal
(`Matrix.IsSymm.exists_mem_orthogonalGroup_eq_mul_diagonal_mul_transpose`), so that `p` is the
product of the `X - dᵢ` over the diagonal entries `dᵢ` of `D` and the quadratic form of `H` is
equivalent to the weighted sum of squares with weights `dᵢ`. By Sylvester's law of inertia the
indices count the positive, negative and zero `dᵢ`. Since `p` splits, Descartes' rule of signs
is exact for `p` and for `p(-X)`
(`Polynomial.signVariations_eq_countP_pos_of_card_roots_eq_natDegree`): `Var(p(X))` counts the
positive roots and `Var(p(-X))` the negative ones.

A strictly monotone ring homomorphism `ι : K →+* R` keeps the signs of all coefficients, so for a
symmetric matrix `H` over a linearly ordered commutative ring `K` the indices of the image of `H`
in any real closed field extending the order of `K` are read off the characteristic polynomial of
`H` over `K`. In particular they do not depend on the choice of `R`.

## Main results

* `Matrix.IsSymm.sigPos_toQuadraticForm'_eq_signVariations_charpoly`,
  `Matrix.IsSymm.sigNeg_toQuadraticForm'_eq_signVariations_charpoly_comp_neg_X`,
  `Matrix.IsSymm.finrank_ker_mulVecLin_eq_natTrailingDegree_charpoly`: the three indices of a
  symmetric matrix over a real closed field.
* `Matrix.IsSymm.inertia_eq_signVariations_charpoly`: the same for the image of a symmetric
  matrix over a linearly ordered commutative ring in an ordered real closed extension.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Proposition 8.20, p. 300, and Algorithm 8.18, p. 301, which compute the signature of a
  symmetric matrix from the sign variations of its characteristic polynomial.
-/

public section

namespace Matrix

open Polynomial

variable {R n : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Fintype n] [DecidableEq n]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- The roots of the characteristic polynomial of `P D Pᵀ`, for `P` orthogonal and `D` diagonal,
are the diagonal entries of `D`. -/
private theorem roots_charpoly_mul_diagonal_mul_transpose {P : Matrix n n R}
    (hP : P ∈ orthogonalGroup n R) (d : n → R) :
    (P * diagonal d * Pᵀ).charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_mul_comm, ← mul_assoc, (mem_orthogonalGroup_iff' _ _).1 hP, one_mul,
    charpoly_diagonal, Finset.prod_eq_multiset_prod,
    show (fun i ↦ X - C (d i)) = (fun a ↦ X - C a) ∘ d from rfl, ← Multiset.map_map,
    roots_multiset_prod_X_sub_C]

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [DecidableEq n] in
/-- Counting the entries of `d` with a property, as a multiset count and as a set cardinality. -/
private theorem countP_map_univ (d : n → R) (q : R → Prop) [DecidablePred q] :
    (Finset.univ.val.map d).countP q = {i | q (d i)}.ncard := by
  rw [Multiset.countP_map, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rfl

omit [IsRealClosed R] in
/-- The three indices of `P D Pᵀ` read off its characteristic polynomial. -/
private theorem inertia_mul_diagonal_mul_transpose {P : Matrix n n R}
    (hP : P ∈ orthogonalGroup n R) (d : n → R) :
    sigPos (P * diagonal d * Pᵀ).toQuadraticForm' =
        (P * diagonal d * Pᵀ).charpoly.signVariations ∧
      sigNeg (P * diagonal d * Pᵀ).toQuadraticForm' =
        ((P * diagonal d * Pᵀ).charpoly.comp (-X)).signVariations ∧
      Module.finrank R (LinearMap.ker (P * diagonal d * Pᵀ).mulVecLin) =
        (P * diagonal d * Pᵀ).charpoly.natTrailingDegree := by
  classical
  set p := (P * diagonal d * Pᵀ).charpoly
  have hroots : p.roots = Finset.univ.val.map d :=
    roots_charpoly_mul_diagonal_mul_transpose hP d
  have hcard : p.roots.card = p.natDegree := by
    rw [hroots, Multiset.card_map, charpoly_natDegree_eq_dim]
    rfl
  have hdet : IsUnit P.det := isUnit_det_of_right_inverse ((mem_orthogonalGroup_iff _ _).1 hP)
  have hQ : (P * diagonal d * Pᵀ).toQuadraticForm'.Equivalent
      (QuadraticMap.weightedSumSquares R d) := by
    rw [← toQuadraticForm'_diagonal]
    exact ⟨isometryEquivCongr hdet _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hQ,
      signVariations_eq_countP_pos_of_card_roots_eq_natDegree hcard, hroots, countP_map_univ]
  · have hcard' : (p.comp (-X)).roots.card = (p.comp (-X)).natDegree := by
      rw [roots_comp_neg_X, Multiset.card_map, natDegree_comp_neg_X, hcard]
    rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ,
      signVariations_eq_countP_pos_of_card_roots_eq_natDegree hcard', roots_comp_neg_X, hroots,
      Multiset.map_map, countP_map_univ]
    simp
  · have hrank : (P * diagonal d * Pᵀ).rank = {i | d i ≠ 0}.ncard := by
      rw [rank_mul_eq_left_of_isUnit_det _ _ (by rwa [det_transpose]),
        rank_mul_eq_right_of_isUnit_det _ _ hdet, rank_diagonal, Set.ncard_eq_toFinset_card',
        Set.toFinset_ofPred, Fintype.card_subtype]
    have hsum := LinearMap.finrank_range_add_finrank_ker (P * diagonal d * Pᵀ).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, finrank_range_mulVecLin, hrank] at hsum
    rw [← rootMultiplicity_eq_natTrailingDegree', ← count_roots, hroots, Multiset.count,
      countP_map_univ]
    have hcompl : {i | d i ≠ 0}.ncard + {i | 0 = d i}.ncard = Fintype.card n := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.ncard_union_eq]
      · congr 1
        ext i
        simp [eq_comm, em']
      · exact Set.disjoint_left.2 fun i h₁ h₂ ↦ h₁ h₂.symm
    omega

/-- **The positive index of inertia from Descartes' rule.** The positive index of inertia of a
symmetric matrix over a real closed field is the number of sign variations of the coefficients
of its characteristic polynomial. -/
theorem IsSymm.sigPos_toQuadraticForm'_eq_signVariations_charpoly {H : Matrix n n R}
    (hH : H.IsSymm) : sigPos H.toQuadraticForm' = H.charpoly.signVariations := by
  obtain ⟨P, hP, d, rfl⟩ := hH.exists_mem_orthogonalGroup_eq_mul_diagonal_mul_transpose
  exact (inertia_mul_diagonal_mul_transpose hP d).1

/-- **The negative index of inertia from Descartes' rule.** The negative index of inertia of a
symmetric matrix over a real closed field is the number of sign variations of the coefficients
of `p(-X)`, for `p` its characteristic polynomial. -/
theorem IsSymm.sigNeg_toQuadraticForm'_eq_signVariations_charpoly_comp_neg_X {H : Matrix n n R}
    (hH : H.IsSymm) : sigNeg H.toQuadraticForm' = (H.charpoly.comp (-X)).signVariations := by
  obtain ⟨P, hP, d, rfl⟩ := hH.exists_mem_orthogonalGroup_eq_mul_diagonal_mul_transpose
  exact (inertia_mul_diagonal_mul_transpose hP d).2.1

/-- **The nullity of a symmetric matrix.** Over a real closed field, the dimension of the kernel
of a symmetric matrix is the multiplicity of the root `0` of its characteristic polynomial. -/
theorem IsSymm.finrank_ker_mulVecLin_eq_natTrailingDegree_charpoly {H : Matrix n n R}
    (hH : H.IsSymm) :
    Module.finrank R (LinearMap.ker H.mulVecLin) = H.charpoly.natTrailingDegree := by
  obtain ⟨P, hP, d, rfl⟩ := hH.exists_mem_orthogonalGroup_eq_mul_diagonal_mul_transpose
  exact (inertia_mul_diagonal_mul_transpose hP d).2.2

/-- **Matrix signatures through Descartes' rule.** Let `H` be a symmetric matrix over a linearly
ordered commutative ring `K`, and `ι : K →+* R` a strictly monotone ring homomorphism into a real
closed field. The positive and negative indices of inertia of the image of `H` are the numbers of
sign variations of `p(X)` and `p(-X)`, for `p` the characteristic polynomial of `H` over `K`, and
its nullity is the multiplicity of the root `0` of `p`. In particular the three indices do not
depend on the ordered real closed extension `R`. -/
theorem IsSymm.inertia_eq_signVariations_charpoly {K : Type*} [CommRing K] [LinearOrder K]
    {H : Matrix n n K} (hH : H.IsSymm) (ι : K →+* R) (hι : StrictMono ι) :
    sigPos (H.map ι).toQuadraticForm' = H.charpoly.signVariations ∧
      sigNeg (H.map ι).toQuadraticForm' = (H.charpoly.comp (-X)).signVariations ∧
      Module.finrank R (LinearMap.ker (H.map ι).mulVecLin) = H.charpoly.natTrailingDegree := by
  have hH' : (H.map ι).IsSymm := hH.map ι
  have hcomp : (H.charpoly.comp (-X)).map ι = (H.charpoly.map ι).comp (-X) := by
    simp [Polynomial.map_comp]
  refine ⟨?_, ?_, ?_⟩
  · rw [hH'.sigPos_toQuadraticForm'_eq_signVariations_charpoly, charpoly_map,
      signVariations_map hι]
  · rw [hH'.sigNeg_toQuadraticForm'_eq_signVariations_charpoly_comp_neg_X, charpoly_map,
      ← hcomp, signVariations_map hι]
  · rw [hH'.finrank_ker_mulVecLin_eq_natTrailingDegree_charpoly, charpoly_map]
    simp [natTrailingDegree, trailingDegree, support_map_of_injective _ hι.injective]

end Matrix
