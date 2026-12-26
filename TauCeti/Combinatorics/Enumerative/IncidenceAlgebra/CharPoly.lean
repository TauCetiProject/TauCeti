/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Grade
public import TauCeti.Order.Grade
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Finset
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Pi
import TauCeti.Order.Grade.Height

/-!
# Characteristic polynomials of finite graded orders

The characteristic polynomial of a finite bounded order `P` graded by `ℕ` is
`∑ a : P, μ(⊥, a) X ^ (grade ℕ ⊤ - grade ℕ a)`, with integer coefficients. The exponent is the
length of the interval `[a, ⊤]`. The coefficients are the sums of the Möbius values `μ(⊥, a)` over
the elements of a given grade, the Whitney numbers of the first kind of `P`. For the lattice of
flats of a finite matroid without loops this is the characteristic polynomial of the matroid.

The grading is any `GradeOrder ℕ P`. The grade of `⊥` need not be `0`, and shifting all grades by a
constant does not change the polynomial. In fact the polynomial does not depend on the grading at
all, since the length of `[a, ⊤]` does not: it is an invariant of the order.

## Main definitions

* `TauCeti.charPoly P`: the characteristic polynomial of `P`.

## Main results

* `TauCeti.coeff_charPoly`, `TauCeti.coeff_charPoly_grade_top_sub`: the coefficients are sums of
  Möbius values over the elements of a given grade.
* `TauCeti.monic_charPoly`, `TauCeti.natDegree_charPoly`: the characteristic polynomial is monic,
  and its degree is the length of `P`.
* `TauCeti.eval_one_charPoly`: its value at `1` is `0` if `⊥ ≠ ⊤`.
* `OrderIso.charPoly_eq`: isomorphic orders have the same characteristic polynomial.
* `TauCeti.charPoly_prod`, `TauCeti.charPoly_pi`: the characteristic polynomial of a product is the
  product of the characteristic polynomials.
* `TauCeti.charPoly_finset`: for the finite subsets of a type with `n` elements it is
  `(X - 1) ^ n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.10, (3.39), p. 319.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §7, where these polynomials are studied for
  geometric lattices.
* The Lean development <https://github.com/AxiomMath/EnumerativeCombinatorics> by Colin Defant, at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). `TauCeti.charPoly` is adapted from
  its `EnumerativeCombinatorics.posetCharPoly`, in
  `EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean`, where the rank of the order is a
  parameter and the grade of an element is defined from its height.
-/

public section

open Finset IncidenceAlgebra Polynomial

namespace TauCeti

section Basic

variable (P : Type*) [PartialOrder P] [BoundedOrder P] [Fintype P] [LocallyFiniteOrder P]
  [GradeOrder ℕ P]

open Classical in
/-- The characteristic polynomial `∑ a : P, μ(⊥, a) X ^ (grade ℕ ⊤ - grade ℕ a)` of a finite
bounded order `P` graded by `ℕ`. The subtraction never truncates, since `a ≤ ⊤`. -/
noncomputable def charPoly : ℤ[X] :=
  ∑ a : P, C (mu ℤ ⊥ a) * X ^ (grade ℕ (⊤ : P) - grade ℕ a)

/-- The characteristic polynomial is the sum of `μ(⊥, a) X ^ (grade ℕ ⊤ - grade ℕ a)` over the
elements `a`, for any decidable equality on `P`. -/
theorem charPoly_def [DecidableEq P] :
    charPoly P = ∑ a : P, C (mu ℤ ⊥ a) * X ^ (grade ℕ (⊤ : P) - grade ℕ a) := by
  rw [charPoly, Subsingleton.elim (fun a b ↦ Classical.propDecidable (a = b)) ‹DecidableEq P›]

/-- The coefficient of `X ^ k` in the characteristic polynomial is the sum of `μ(⊥, a)` over the
elements `a` whose grade is `k` less than the grade of `⊤`. -/
theorem coeff_charPoly [DecidableEq P] (k : ℕ) :
    (charPoly P).coeff k = ∑ a : P with grade ℕ a + k = grade ℕ (⊤ : P), mu ℤ ⊥ a := by
  rw [charPoly_def, finsetSum_coeff, sum_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  have ha : grade ℕ a ≤ grade ℕ (⊤ : P) := grade_mono le_top
  rw [coeff_C_mul_X_pow]
  exact if_congr (by omega) rfl rfl

/-- The coefficients of the characteristic polynomial are the Whitney numbers of the first kind:
for `k ≤ grade ℕ ⊤`, the coefficient of `X ^ (grade ℕ ⊤ - k)` is the sum of `μ(⊥, a)` over the
elements `a` of grade `k`. -/
theorem coeff_charPoly_grade_top_sub [DecidableEq P] {k : ℕ} (hk : k ≤ grade ℕ (⊤ : P)) :
    (charPoly P).coeff (grade ℕ (⊤ : P) - k) = ∑ a : P with grade ℕ a = k, mu ℤ ⊥ a := by
  rw [coeff_charPoly]
  exact sum_congr (filter_congr fun a _ ↦ by omega) fun _ _ ↦ rfl

/-- The characteristic polynomial as a sum over the grades `k`, with the Whitney numbers of the
first kind as coefficients. -/
theorem charPoly_eq_sum_range [DecidableEq P] :
    charPoly P = ∑ k ∈ range (grade ℕ (⊤ : P) + 1),
      C (∑ a : P with grade ℕ a = k, mu ℤ ⊥ a) * X ^ (grade ℕ (⊤ : P) - k) := by
  rw [charPoly_def, ← sum_fiberwise_of_maps_to (g := grade ℕ)
    fun a _ ↦ mem_range.2 (Nat.lt_succ_of_le (grade_mono (le_top : a ≤ ⊤)))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, sum_mul]
  exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2]

/-- The constant coefficient of the characteristic polynomial is `μ(⊥, ⊤)`. -/
@[simp]
theorem coeff_zero_charPoly [DecidableEq P] : (charPoly P).coeff 0 = mu ℤ (⊥ : P) ⊤ := by
  simp [coeff_charPoly, sum_filter, (grade_strictMono (𝕆 := ℕ)).apply_eq_top_iff]

/-- The value of the characteristic polynomial at `x` is
`∑ a : P, μ(⊥, a) x ^ (grade ℕ ⊤ - grade ℕ a)`. -/
theorem eval_charPoly [DecidableEq P] (x : ℤ) :
    (charPoly P).eval x = ∑ a : P, mu ℤ ⊥ a * x ^ (grade ℕ (⊤ : P) - grade ℕ a) := by
  simp only [charPoly_def, eval_finsetSum, eval_C_mul, eval_X_pow]

variable {P} in
/-- If `⊥ ≠ ⊤`, then `1` is a root of the characteristic polynomial. -/
@[simp]
theorem eval_one_charPoly (h : (⊥ : P) ≠ ⊤) : (charPoly P).eval 1 = 0 := by
  classical
  have hsum := sum_Icc_mu_right (𝕜 := ℤ) (⊥ : P) ⊤
  rw [Icc_bot_top, ite_eq_right h] at hsum
  simpa [eval_charPoly] using hsum

/-- The characteristic polynomial of an order with one element is `1`. -/
@[simp]
theorem charPoly_of_subsingleton [Subsingleton P] : charPoly P = 1 := by
  classical
  rw [charPoly_def, Fintype.sum_subsingleton _ (⊥ : P), Subsingleton.elim (⊤ : P) ⊥]
  simp

private theorem natDegree_charPoly_le :
    (charPoly P).natDegree ≤ grade ℕ (⊤ : P) - grade ℕ (⊥ : P) := by
  classical
  rw [charPoly_def]
  exact natDegree_sum_le_of_forall_le _ _ fun a _ ↦ (natDegree_C_mul_X_pow_le _ _).trans
    (Nat.sub_le_sub_left (grade_mono bot_le) _)

private theorem coeff_charPoly_grade_top_sub_grade_bot :
    (charPoly P).coeff (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) = 1 := by
  classical
  rw [coeff_charPoly_grade_top_sub P (grade_mono bot_le)]
  simp [sum_filter, (grade_strictMono (𝕆 := ℕ)).apply_eq_bot_iff]

/-- The characteristic polynomial is monic. -/
theorem monic_charPoly : (charPoly P).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_charPoly_le P)
    (coeff_charPoly_grade_top_sub_grade_bot P)

/-- The degree of the characteristic polynomial is the length `grade ℕ ⊤ - grade ℕ ⊥` of `P`. -/
@[simp]
theorem natDegree_charPoly :
    (charPoly P).natDegree = grade ℕ (⊤ : P) - grade ℕ (⊥ : P) :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_charPoly_le P) <| by
    simp [coeff_charPoly_grade_top_sub_grade_bot]

end Basic

/-- Isomorphic orders have the same characteristic polynomial, whatever their gradings are. -/
theorem _root_.OrderIso.charPoly_eq {P Q : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]
    [LocallyFiniteOrder P] [GradeOrder ℕ P] [PartialOrder Q] [BoundedOrder Q] [Fintype Q]
    [LocallyFiniteOrder Q] [GradeOrder ℕ Q] (e : P ≃o Q) : charPoly P = charPoly Q := by
  classical
  rw [charPoly_def, charPoly_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_
  have hgrade : grade ℕ (⊤ : P) - grade ℕ a = grade ℕ (⊤ : Q) - grade ℕ (e a) := by
    have h := Order.coheight_orderIso e a
    rw [← grade_top_sub_grade_eq_coheight, ← grade_top_sub_grade_eq_coheight] at h
    exact_mod_cast h.symm
  rw [OrderIso.coe_toEquiv, hgrade, ← e.mu_map, e.map_bot]

/-- The characteristic polynomial of a product of two graded orders, graded by the sum of the
grades, is the product of their characteristic polynomials. -/
@[simp]
theorem charPoly_prod (P Q : Type*) [PartialOrder P] [BoundedOrder P] [Fintype P]
    [LocallyFiniteOrder P] [GradeOrder ℕ P] [PartialOrder Q] [BoundedOrder Q] [Fintype Q]
    [LocallyFiniteOrder Q] [GradeOrder ℕ Q] [inst : LocallyFiniteOrder (P × Q)] :
    charPoly (P × Q) = charPoly P * charPoly Q := by
  classical
  rw [charPoly_def, charPoly_def, charPoly_def, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  have h₁ : grade ℕ x.1 ≤ grade ℕ (⊤ : P) := grade_mono le_top
  have h₂ : grade ℕ x.2 ≤ grade ℕ (⊤ : Q) := grade_mono le_top
  have hmu : mu ℤ (⊥ : P × Q) x = mu ℤ ⊥ x.1 * mu ℤ ⊥ x.2 := by
    rw [Subsingleton.elim inst Prod.instLocallyFiniteOrder, ← mu_prod_mu,
      IncidenceAlgebra.prod_apply, Prod.fst_bot, Prod.snd_bot]
  rw [hmu, C_mul, mul_mul_mul_comm, ← pow_add]
  congr 2
  simp only [Prod.grade_eq_add, Prod.fst_top, Prod.snd_top]
  omega

/-- The characteristic polynomial of a finite product of graded orders, graded by the sum of the
grades, is the product of their characteristic polynomials. -/
@[simp]
theorem charPoly_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Type*)
    [∀ i, PartialOrder (P i)] [∀ i, BoundedOrder (P i)] [∀ i, Fintype (P i)]
    [∀ i, LocallyFiniteOrder (P i)] [∀ i, GradeOrder ℕ (P i)]
    [inst : LocallyFiniteOrder (∀ i, P i)] :
    charPoly (∀ i, P i) = ∏ i, charPoly (P i) := by
  classical
  have hmu (x : ∀ i, P i) : mu ℤ ⊥ x = ∏ i, mu ℤ ⊥ (x i) := by
    rw [Subsingleton.elim inst Pi.instLocallyFiniteOrder, mu_pi_apply]
    simp only [Pi.bot_apply]
  have hgrade (x : ∀ i, P i) :
      grade ℕ (⊤ : ∀ i, P i) - grade ℕ x = ∑ i, (grade ℕ (⊤ : P i) - grade ℕ (x i)) := by
    rw [Pi.grade_eq_sum, Pi.grade_eq_sum, sum_tsub_distrib _ fun i _ ↦ grade_mono le_top]
    simp only [Pi.top_apply]
  simp only [charPoly_def, Fintype.prod_sum, hmu, hgrade, map_prod, prod_pow_eq_pow_sum,
    prod_mul_distrib]

/-- The characteristic polynomial of the finite subsets of a type with `n` elements, graded by
cardinality, is `(X - 1) ^ n`. -/
@[simp]
theorem charPoly_finset (α : Type*) [Fintype α] [inst : LocallyFiniteOrder (Finset α)] :
    charPoly (Finset α) = (X - 1) ^ Fintype.card α := by
  classical
  have hmu (s : Finset α) : mu ℤ ⊥ s = (-1) ^ #s := by
    rw [Subsingleton.elim inst Finset.instLocallyFiniteOrder, bot_eq_empty,
      mu_eq_neg_one_pow_card_sdiff (empty_subset s), sdiff_empty]
  simp only [charPoly_def, hmu, Finset.grade_eq, top_eq_univ, card_univ, C_pow, C_neg, C_1]
  rw [Fintype.sum_pow_mul_eq_add_pow, neg_add_eq_sub]

end TauCeti
