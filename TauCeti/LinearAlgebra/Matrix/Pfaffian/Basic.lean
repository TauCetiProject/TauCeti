/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Crossings
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weight
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Interval.Finset.Fin

/-!
# The Pfaffian of a matrix

The **Pfaffian** of a square matrix `A` over a commutative ring, indexed by a finite linear
order `α`, is the signed sum over the perfect matchings `D` of `α`

`pfaffian A = ∑ D, (-1) ^ (number of crossings of D) * ∏ (arcs x < D x), A x (D x)`.

It reads only the entries above the diagonal, so it is defined for every square matrix; for an
alternating matrix (`Aᵀ = -A` with zero diagonal) its square is the determinant (Cayley; Haber,
Theorem 4). This file sets up the definition with the rules needed to compute with it: the
values on an empty type and on a type of odd cardinality, compatibility with ring
homomorphisms and scalar multiplication, invariance under order-preserving relabelling, and the
expansion along the first row,

`pfaffian A = ∑_{j = 1}^{n + 1} (-1) ^ (j - 1) * A 0 j * pfaffian A'_j`,

where `A'_j` is `A` with rows and columns `0` and `j` removed. The sign is the parity of the
number of points strictly between `0` and `j`, which is the parity of the number of arcs that
the arc `{0, j}` crosses.

## Main definitions

* `Matrix.pfaffian A`: the Pfaffian of `A`, as a signed sum over perfect matchings.

## Main results

* `Matrix.pfaffian_eq_sum_mul_pfaffian_submatrix`: expansion along the row of the least index.
* `Matrix.pfaffian_succ_row`: expansion along the first row of a matrix indexed by
  `Fin (n + 2)`.
* `Matrix.pfaffian_fin_two`, `Matrix.pfaffian_fin_four`: the Pfaffians of `2 × 2` and `4 × 4`
  matrices.
* `Matrix.pfaffian_map`, `Matrix.pfaffian_smul`, `Matrix.pfaffian_submatrix_orderIso`.

## References

* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*, (10)–(12) for the definition
  as a sum over perfect matchings.
* A. Yu. Kitaev, *Unpaired Majorana fermions in quantum wires*, Physics-Uspekhi 44 (2001),
  the example after (20) for the `4 × 4` Pfaffian.
-/

public section

open Finset TauCeti

namespace Matrix

variable {α β R S : Type*} [Fintype α] [LinearOrder α] [CommRing R]

/-- The **Pfaffian** of a square matrix indexed by a finite linear order: the sum over the
perfect matchings `D` of `α` of `(-1) ^ (number of crossings of D)` times the product of the
entries `A x (D x)` over the arcs `x < D x` of `D`. -/
def pfaffian (A : Matrix α α R) : R :=
  ∑ D : PerfectMatching α, (-1) ^ D.val.matchingCrossings * D.weight fun x y ↦ A x y

/-- The Pfaffian as the signed sum over perfect matchings of their weights. -/
theorem pfaffian_def (A : Matrix α α R) :
    A.pfaffian =
      ∑ D : PerfectMatching α, (-1) ^ D.val.matchingCrossings * D.weight fun x y ↦ A x y :=
  (rfl)

/-- The Pfaffian of a matrix indexed by an empty type is `1`. -/
@[simp]
theorem pfaffian_of_isEmpty [IsEmpty α] (A : Matrix α α R) : A.pfaffian = 1 := by
  simp [pfaffian_def, Equiv.Perm.matchingCrossings_def]

/-- The Pfaffian of a matrix indexed by a type of odd cardinality is `0`: there is no perfect
matching. -/
theorem pfaffian_eq_zero_of_odd_card (A : Matrix α α R) (h : Odd (Fintype.card α)) :
    A.pfaffian = 0 := by
  have := isEmpty_perfectMatching_of_not_even (Nat.not_even_iff_odd.mpr h)
  simp [pfaffian_def]

/-- A ring homomorphism commutes with the Pfaffian. -/
theorem pfaffian_map [CommRing S] (f : R →+* S) (A : Matrix α α R) :
    (A.map f).pfaffian = f A.pfaffian := by
  simp only [pfaffian_def, map_sum, map_mul, map_pow, map_neg, map_one,
    PerfectMatching.map_weight, map_apply]

/-- Scaling a matrix by `r` scales its Pfaffian by `r` to the number of arcs of a perfect
matching. -/
@[simp]
theorem pfaffian_smul (r : R) (A : Matrix α α R) :
    (r • A).pfaffian = r ^ (Fintype.card α / 2) * A.pfaffian := by
  simp only [pfaffian_def, mul_sum]
  refine sum_congr rfl fun D _ ↦ ?_
  have h := D.weight_mul (fun _ _ ↦ r) fun x y ↦ A x y
  simp only [PerfectMatching.weight_const] at h
  rw [D.weight_congr (v := fun x y ↦ r * A x y) fun x _ ↦ by simp, h]
  ring

/-- Relabelling the indices along an order isomorphism does not change the Pfaffian. -/
@[simp]
theorem pfaffian_submatrix_orderIso [Fintype β] [LinearOrder β] (A : Matrix α α R)
    (e : β ≃o α) : (A.submatrix e e).pfaffian = A.pfaffian := by
  rw [pfaffian_def, pfaffian_def]
  refine Fintype.sum_equiv (PerfectMatching.congr e.toEquiv) _ _ fun D ↦ ?_
  rw [PerfectMatching.congr_val, Equiv.Perm.matchingCrossings_permCongr,
    PerfectMatching.weight_congr_orderIso]
  simp only [submatrix_apply]

/-- The term of a perfect matching `D` in the Pfaffian, with the arc at the least index `a`
split off. -/
private theorem neg_one_pow_mul_weight_eq_of_isBot (A : Matrix α α R) {a : α} (ha : IsBot a)
    (D : PerfectMatching α) :
    ((-1) ^ D.val.matchingCrossings * D.weight fun x y ↦ A x y) =
      (-1) ^ #{x | a < x ∧ x < D.val a} * A a (D.val a) *
        ((-1) ^ (D.restrict (a := a) rfl).val.matchingCrossings *
          (D.restrict (a := a) rfl).weight fun x y ↦ A.submatrix Subtype.val Subtype.val x y) := by
  rw [D.weight_eq_min_max_mul_weight_restrict rfl, min_eq_left (ha _), max_eq_right (ha _),
    neg_one_pow_congr (D.even_matchingCrossings_iff ha rfl), pow_add]
  simp only [submatrix_apply]
  ring

/-- **Expansion of the Pfaffian along the row of the least index** `a`: the sum over the partner
`b` of `a` of `(-1) ^ (number of indices strictly between a and b)` times `A a b` times the
Pfaffian of the matrix with rows and columns `a` and `b` removed. -/
theorem pfaffian_eq_sum_mul_pfaffian_submatrix (A : Matrix α α R) {a : α} (ha : IsBot a) :
    A.pfaffian = ∑ b : {b : α // b ≠ a}, (-1) ^ #{x | a < x ∧ x < (b : α)} * A a b *
      (A.submatrix (Subtype.val : {x : α // x ≠ a ∧ x ≠ b} → α) Subtype.val).pfaffian := by
  let F : ((b : {b : α // b ≠ a}) × PerfectMatching {x : α // x ≠ a ∧ x ≠ b.val}) → R :=
    fun p ↦ (-1) ^ #{x | a < x ∧ x < (p.1 : α)} * A a p.1 * ((-1) ^ p.2.val.matchingCrossings *
      p.2.weight fun x y ↦ A.submatrix Subtype.val Subtype.val x y)
  have key (D : PerfectMatching α) : ((-1) ^ D.val.matchingCrossings *
      D.weight fun x y ↦ A x y) = F (PerfectMatching.partnerEquiv a D) := by
    rw [PerfectMatching.partnerEquiv_apply]
    exact neg_one_pow_mul_weight_eq_of_isBot A ha D
  rw [pfaffian_def, Fintype.sum_congr _ _ key, Equiv.sum_comp, Fintype.sum_sigma]
  simp only [F, pfaffian_def, mul_sum]
  -- The two sides agree up to the `Fintype` instances on the index types of the sums.
  congr!

/-- **Expansion of the Pfaffian along the first row.** For a matrix indexed by `Fin (n + 2)`,
the arc at `0` joins it to `j + 1` for some `j : Fin (n + 1)`, which contributes the sign
`(-1) ^ j` and the Pfaffian of the matrix with rows and columns `0` and `j + 1` removed, the
remaining indices in increasing order. -/
theorem pfaffian_succ_row {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    A.pfaffian = ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * A 0 j.succ *
      (A.submatrix (fun i ↦ (j.succAbove i).succ) fun i ↦ (j.succAbove i).succ).pfaffian := by
  rw [pfaffian_eq_sum_mul_pfaffian_submatrix A (a := 0) fun x ↦ Fin.zero_le x]
  let e : Fin (n + 1) ≃ {b : Fin (n + 2) // b ≠ 0} :=
    Equiv.ofBijective (fun j ↦ ⟨j.succ, j.succ_ne_zero⟩)
      ⟨fun i j h ↦ Fin.succ_injective _ (congrArg Subtype.val h),
        fun b ↦ ⟨b.val.pred b.property, Subtype.ext (Fin.succ_pred _ b.property)⟩⟩
  refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
  have he : ((e j : {b : Fin (n + 2) // b ≠ 0}) : Fin (n + 2)) = j.succ :=
    congrArg Subtype.val (Equiv.ofBijective_apply _ _ j)
  -- The remaining indices are `Fin n`, listed in increasing order by `i ↦ (j.succAbove i).succ`.
  let f : Fin n ≃o {x : Fin (n + 2) // x ≠ 0 ∧ x ≠ e j} :=
    StrictMono.orderIsoOfSurjective
      (fun i ↦ ⟨(j.succAbove i).succ, Fin.succ_ne_zero _,
        fun h ↦ j.succAbove_ne i (Fin.succ_injective _ (h.trans he))⟩)
      (fun i i' h ↦ by simpa using Fin.strictMono_succAbove j h)
      fun x ↦ by
        obtain ⟨y, hy⟩ := Fin.exists_succ_eq.mpr x.property.1
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (x := y) (y := j)
          fun h ↦ x.property.2 (by rw [← hy, h, he])
        exact ⟨i, Subtype.ext hy⟩
  have hf : Subtype.val ∘ f = fun i ↦ (j.succAbove i).succ :=
    congrArg (Subtype.val ∘ ·) (StrictMono.coe_orderIsoOfSurjective _ _ _)
  rw [← pfaffian_submatrix_orderIso _ f, submatrix_submatrix, hf, filter_lt_lt_eq_Ioo,
    Fin.card_Ioo, he]
  simp

/-- The Pfaffian of a `2 × 2` matrix is its entry above the diagonal. -/
theorem pfaffian_fin_two (A : Matrix (Fin 2) (Fin 2) R) : A.pfaffian = A 0 1 := by
  simp [pfaffian_succ_row]

/-- The Pfaffian of a `4 × 4` matrix. The middle term, from the matching `{0, 2}, {1, 3}`
whose two arcs cross, carries the sign `-1`. -/
theorem pfaffian_fin_four (A : Matrix (Fin 4) (Fin 4) R) :
    A.pfaffian = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  simp [pfaffian_succ_row, Fin.sum_univ_succ]
  ring

end Matrix
