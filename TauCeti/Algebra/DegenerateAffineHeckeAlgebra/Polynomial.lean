/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DegenerateAffineHeckeAlgebra.Basic
public import TauCeti.Algebra.MvPolynomial.AevalOfCommute
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import TauCeti.RingTheory.MvPolynomial.OrderedEval

/-!
# Polynomials and permutations in the degenerate affine Hecke algebra

The degenerate affine Hecke algebra `H_n` receives algebra maps from the polynomial ring
`k[x₀, …, x_(n-1)]` and from the group algebra of the symmetric group. This file constructs both
and proves the relation between them: for a polynomial `f`,
`s i * f = (s i • f) * s i + (f - s i • f) / (x (i + 1) - x i)`,
where the quotient is the divided difference `TauCeti.demazure` of the ordered pair `(i + 1, i)`.
In particular symmetric polynomials are central.

## Main definitions

* `TauCeti.DegenerateAffineHeckeAlgebra.polynomialMap`: the algebra map from the polynomial ring.
* `TauCeti.DegenerateAffineHeckeAlgebra.ofPerm`: the multiplicative map from the symmetric group.
* `TauCeti.DegenerateAffineHeckeAlgebra.groupAlgebraMap`: the algebra map from its group algebra.

## Main results

* `TauCeti.DegenerateAffineHeckeAlgebra.s_mul_polynomialMap`: the cross relation for polynomials.
* `TauCeti.DegenerateAffineHeckeAlgebra.polynomialMap_mem_center`: symmetric polynomials are
  central.

## References

* R. Rouquier, *2-Kac-Moody algebras*, arXiv:0812.5023, Section 3.1.2.
* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov-Lauda algebras*,
  Section 3.1.
* The polynomial map, the polynomial-module structure, the cross relation and the centrality
  theorem follow the corresponding results for `TauCeti.NilHeckeAlgebra`, in
  `TauCeti.Algebra.NilHecke.Polynomial.Basic` and `TauCeti.Algebra.NilHecke.Scalars`.
-/

public section

noncomputable section

namespace TauCeti.DegenerateAffineHeckeAlgebra

open BraidGroup MvPolynomial

variable (k : Type*) [CommRing k] (n : ℕ)

section PolynomialMap

/-- Evaluation of polynomials at the commuting generators `x r`. -/
def polynomialMap : MvPolynomial (Fin n) k →ₐ[k] DegenerateAffineHeckeAlgebra k n :=
  aevalOfCommute x commute_x

/-- Evaluation at the generators sends the variable `X r` to `x r`. -/
@[simp]
theorem polynomialMap_X (r : Fin n) : polynomialMap k n (X r) = x r :=
  aevalOfCommute_X _ _ r

/-- A monomial evaluates to the product of the powers of the generators `x r`, in increasing order
of the index. -/
theorem polynomialMap_monomial (a : Fin n →₀ ℕ) (c : k) :
    polynomialMap k n (monomial a c) = c • (List.ofFn fun r ↦ x r ^ a r).prod := by
  rw [polynomialMap, ← orderedProdEval_eq_aevalOfCommute, orderedProdEval_monomial]

variable {k n}

/-- Evaluation at the generators makes the degenerate affine Hecke algebra a left module over the
polynomial ring. -/
instance polynomialModule :
    Module (MvPolynomial (Fin n) k) (DegenerateAffineHeckeAlgebra k n) :=
  Module.compHom _ (polynomialMap k n).toRingHom

/-- Polynomial scalars act by left multiplication by their evaluations. -/
theorem polynomial_smul_def (f : MvPolynomial (Fin n) k) (z : DegenerateAffineHeckeAlgebra k n) :
    f • z = polynomialMap k n f * z := (rfl)

/-- The polynomial action extends the action of the coefficient ring. -/
instance : IsScalarTower k (MvPolynomial (Fin n) k) (DegenerateAffineHeckeAlgebra k n) :=
  IsScalarTower.of_algebraMap_smul fun a z ↦ by
    simp [polynomial_smul_def, Algebra.smul_def]

/-- Right multiplication commutes with the polynomial action by left multiplication. -/
instance : IsScalarTower (MvPolynomial (Fin n) k) (DegenerateAffineHeckeAlgebra k n)
    (DegenerateAffineHeckeAlgebra k n) where
  smul_assoc f y z := by simp only [polynomial_smul_def, smul_eq_mul, mul_assoc]

/-- **The cross relation for polynomials.** Moving `s i` past a polynomial `f` exchanges the
variables `X i` and `X (i + 1)`, up to the divided difference
`(f - s i • f) / (X (i + 1) - X i)`. -/
theorem s_mul_polynomialMap (i : Fin (n - 1)) (f : MvPolynomial (Fin n) k) :
    s i * polynomialMap k n f = polynomialMap k n (rename (transposition i) f) * s i +
      polynomialMap k n (demazure k (strand_ne_strandSucc i).symm f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← algebraMap_eq, Algebra.commutes]
  | add f g hf hg =>
    simp only [map_add, mul_add, add_mul, hf, hg]
    abel
  | mul_X f r hf =>
    -- The generator `x r` itself satisfies the relation, by the three defining cross relations.
    have hr : s (k := k) i * x r = x (transposition i r) * s i +
        polynomialMap k n (demazure k (strand_ne_strandSucc i).symm (X r)) := by
      by_cases h₀ : r = strand i
      · subst h₀
        simp [transposition_eq_swap, s_mul_x_strand, sub_eq_add_neg]
      by_cases h₁ : r = strandSucc i
      · subst h₁
        simp [transposition_eq_swap, s_mul_x_strandSucc]
      · rw [demazure_X_of_ne _ h₁ h₀, transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne h₀ h₁, map_zero, add_zero, (commute_s_x h₀ h₁).eq]
    have hswap : Equiv.swap (strandSucc i) (strand i) = transposition i := by
      rw [Equiv.swap_comm, transposition_eq_swap]
    rw [demazure_mul, hswap, map_mul, ← mul_assoc, hf, add_mul, mul_assoc, polynomialMap_X, hr]
    simp only [map_mul, map_add, rename_X, polynomialMap_X, mul_add, mul_assoc]
    abel

/-- A polynomial that is symmetric in `X i` and `X (i + 1)` commutes with `s i`. -/
theorem commute_s_polynomialMap (i : Fin (n - 1)) {f : MvPolynomial (Fin n) k}
    (hf : rename (transposition i) f = f) : Commute (s i) (polynomialMap k n f) := by
  have hd : demazure k (strand_ne_strandSucc i).symm f = 0 := by
    rwa [demazure_eq_zero_iff, Equiv.swap_comm, ← transposition_eq_swap]
  rw [commute_iff_eq, s_mul_polynomialMap, hf, hd, map_zero, add_zero]

/-- **Symmetric polynomials are central** in the degenerate affine Hecke algebra. -/
theorem polynomialMap_mem_center {f : MvPolynomial (Fin n) k} (hf : f.IsSymmetric) :
    polynomialMap k n f ∈ Subalgebra.center k (DegenerateAffineHeckeAlgebra k n) := by
  rw [Subalgebra.mem_center_iff]
  intro z
  have hz : z ∈ Algebra.adjoin k (Set.range (s (k := k) (n := n)) ∪ Set.range x) := by
    rw [adjoin_range_s_union_range_x]
    exact Algebra.mem_top
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz ?_).symm.eq
  rintro _ (⟨i, rfl⟩ | ⟨r, rfl⟩)
  · exact (commute_s_polynomialMap i (hf _)).symm
  · simpa using (Commute.all f (X r)).map (polynomialMap k n)

end PolynomialMap

section GroupAlgebra

/-- The multiplicative map from the symmetric group sending the adjacent transposition of `i` and
`i + 1` to `s i`. -/
def ofPerm : Equiv.Perm (Fin n) →* DegenerateAffineHeckeAlgebra k n :=
  (permCoxeterSystem n).lift ⟨s, (CoxeterMatrix.isLiftable_iff _).2 ⟨s_mul_self,
    prod_map_braidWord_coxeterMatrixA _ (fun h ↦ (commute_s h).eq) s_braid⟩⟩

/-- The adjacent transposition of `i` and `i + 1` is sent to `s i`. -/
@[simp]
theorem ofPerm_transposition (i : Fin (n - 1)) : ofPerm k n (transposition i) = s i := by
  rw [← permCoxeterSystem_simple]
  exact (permCoxeterSystem n).lift_apply_simple _ i

/-- The product of a word in the adjacent transpositions, reduced or not, is sent to the product of
the same word in the generators `s i`. -/
theorem ofPerm_wordProd (ω : List (Fin (n - 1))) :
    ofPerm k n ((permCoxeterSystem n).wordProd ω) = (ω.map s).prod := by
  simp [CoxeterSystem.wordProd, map_list_prod, Function.comp_def]

/-- The algebra map from the group algebra of the symmetric group sending the adjacent
transposition of `i` and `i + 1` to `s i`. -/
def groupAlgebraMap :
    MonoidAlgebra k (Equiv.Perm (Fin n)) →ₐ[k] DegenerateAffineHeckeAlgebra k n :=
  MonoidAlgebra.lift k _ _ (ofPerm k n)

/-- The map from the group algebra extends the map `ofPerm` linearly. -/
@[simp]
theorem groupAlgebraMap_single (w : Equiv.Perm (Fin n)) (a : k) :
    groupAlgebraMap k n (MonoidAlgebra.single w a) = a • ofPerm k n w :=
  MonoidAlgebra.lift_single _ _ _

end GroupAlgebra

end TauCeti.DegenerateAffineHeckeAlgebra
