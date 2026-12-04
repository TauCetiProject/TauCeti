/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Crossings
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weight
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Sum.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Order.MinMax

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
* `Matrix.pfaffian_submatrix_perm`: simultaneous permutation of rows and columns scales
  the Pfaffian by the permutation sign for skew-symmetric off-diagonal entries.
* `Matrix.pfaffian_fromBlocks_offDiagonal`: the Pfaffian of a lexicographically indexed
  off-diagonal skew block matrix is a signed determinant, by the first-row expansions of
  the Pfaffian and the determinant.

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

/-- Use matrix entries on the arcs of `D` and comparison signs between distinct arcs,
with zero on the diagonal. -/
private def arcKernel (A : Matrix α α R) (D : PerfectMatching α) (r : α → α) (i j : α) : R :=
  if i = j then 0 else if D.val i = j then A i j else if r j < r i then -1 else 1

omit [Fintype α] in
@[simp]
private theorem arcKernel_apply (A : Matrix α α R) (D : PerfectMatching α) (r : α → α)
    (i j : α) :
    arcKernel A D r i j =
      if i = j then 0 else if D.val i = j then A i j else if r j < r i then -1 else 1 :=
  rfl

/-- The kernel product gives the signed term of `D` for any ordering of the arcs. -/
private theorem prod_arcKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (D : PerfectMatching (Fin n)) (r : Fin n → Fin n)
    (hr : ∀ i, r (D.val i) = r i) (hi : ∀ i j, r i = r j → i = j ∨ D.val i = j) :
    (∏ i, ∏ j ∈ univ.filter (i < ·), arcKernel A D r i j) =
      (-1) ^ D.val.matchingCrossings * D.weight (fun i j ↦ A i j) := by
  classical
  have hsign : (∏ i, ∏ j ∈ univ.filter (i < ·), if r j < r i then (-1 : R) else 1) =
      (-1) ^ D.val.matchingCrossings := by
    have h := D.even_card_univ_inversions_iff_even_matchingCrossings r hr hi
    rw [← neg_one_pow_congr h, ← prod_const]
    rw [prod_univ_inversions r (fun _ _ ↦ (-1 : R))]
    simp only [prod_filter, ite_and]
  have hw (i : Fin n) : (∏ j ∈ Ioi i, if D.val i = j then A i j else 1) =
      if i < D.val i then A i (D.val i) else 1 := by
    simp only [Finset.prod_ite_eq, mem_Ioi]
  rw [← hsign, PerfectMatching.weight_def, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [filter_lt_eq_Ioi]
  rw [← hw, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj ↦ ?_
  have hij := mem_Ioi.mp hj
  by_cases h : D.val i = j
  · simp [arcKernel_apply, ← h, hr, (D.apply_ne i).symm]
  · simp [arcKernel_apply, hij.ne, h]

/-- For a matrix indexed by `Fin n` with skew-symmetric off-diagonal entries, simultaneously
permuting rows and columns multiplies its Pfaffian by the sign of the permutation. -/
private theorem pfaffian_submatrix_perm_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (σ : Equiv.Perm (Fin n)) (hA : ∀ i j, i ≠ j → A j i = -A i j) :
    (A.submatrix σ σ).pfaffian = ((σ.sign : ℤ) : R) * A.pfaffian := by
  simp only [pfaffian_def, mul_sum]
  refine Fintype.sum_equiv (PerfectMatching.congr σ) _ _ fun D ↦ ?_
  let E := PerfectMatching.congr σ D
  let r (i : Fin n) := min i (E.val i)
  have hr (i : Fin n) : r (E.val i) = r i := by
    simp only [r, E.apply_apply, min_comm]
  have hi (i j : Fin n) (h : r i = r j) : i = j ∨ E.val i = j :=
    E.prop.involutive.min_eq_min_iff.mp h
  have he (i : Fin n) : E.val (σ i) = σ (D.val i) :=
    PerfectMatching.congr_val_apply_apply σ D i
  have hs (i j : Fin n) : arcKernel A E r i j = -arcKernel A E r j i := by
    by_cases hij : i = j
    · simp [arcKernel_apply, hij]
    have hji : j ≠ i := Ne.symm hij
    by_cases h : E.val i = j
    · simp [arcKernel_apply, hij, hji, h, E.apply_eq_of_apply_eq h, hA i j hij]
    have h' : E.val j ≠ i := fun hh ↦ h (E.apply_eq_of_apply_eq hh)
    have hne : r i ≠ r j := fun hh ↦ (hi i j hh).elim hij h
    rcases lt_or_gt_of_ne hne with hh | hh <;>
      simp [arcKernel_apply, hij, hji, h, h', hh, hh.not_gt]
  rw [← prod_arcKernel A E r hr hi, ← prod_arcKernel (A.submatrix σ σ) D (r ∘ σ)
    (fun i ↦ (congrArg r (he i)).symm.trans (hr (σ i))) (fun i j h ↦
      (hi (σ i) (σ j) h).imp (fun hh ↦ σ.injective hh)
        (fun hh ↦ σ.injective ((he i).symm.trans hh)))]
  simp only [filter_lt_eq_Ioi]
  rw [← σ.prod_Ioi_comp_eq_sign_mul_prod hs]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  simp only [arcKernel_apply, EmbeddingLike.apply_eq_iff_eq, he,
    submatrix_apply, Function.comp_apply]

/-- Permuting the rows and columns of a matrix with skew-symmetric off-diagonal entries
multiplies its Pfaffian by the sign of the permutation. -/
theorem pfaffian_submatrix_perm (A : Matrix α α R) (σ : Equiv.Perm α)
    (hA : ∀ i j, i ≠ j → A j i = -A i j) :
    (A.submatrix σ σ).pfaffian = ((σ.sign : ℤ) : R) * A.pfaffian := by
  let e : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  let τ := e.symm.toEquiv.permCongr σ
  have he (i) : e (τ i) = σ (e i) := by
    simp [τ, Equiv.permCongr_apply]
  have hsub : (A.submatrix e e).submatrix τ τ = (A.submatrix σ σ).submatrix e e := by
    rw [submatrix_submatrix, submatrix_submatrix]
    have hcomp : (e : Fin (Fintype.card α) → α) ∘ τ = σ ∘ e := funext he
    rw [hcomp]
  have h := pfaffian_submatrix_perm_fin (A.submatrix e e) τ
    (fun i j hij ↦ hA (e i) (e j) (e.injective.ne hij))
  have hsign : τ.sign = σ.sign := Equiv.Perm.sign_permCongr _ _
  rwa [hsub, pfaffian_submatrix_orderIso, pfaffian_submatrix_orderIso, hsign] at h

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
  let e := finSuccAboveEquiv (0 : Fin (n + 2))
  refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
  have he : ((e j : {b : Fin (n + 2) // b ≠ 0}) : Fin (n + 2)) = j.succ := by
    simp [e, finSuccAboveEquiv_apply]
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

/-- Removing the first left index and a right index from the lexicographic block order
gives the block order on the two remaining copies of `Fin n`. -/
private def offDiagonalMinorOrderIso {n : ℕ} (j : Fin (n + 1)) :
    Fin n ⊕ₗ Fin n ≃o
      {x : Fin (n + 1) ⊕ₗ Fin (n + 1) // x ≠ toLex (Sum.inl 0) ∧ x ≠ toLex (Sum.inr j)} where
  toEquiv := by
    have hl (i : Fin (n + 1)) :
        i ≠ 0 ↔ (Sum.inl i : Fin (n + 1) ⊕ Fin (n + 1)) ≠ Sum.inl 0 ∧
          Sum.inl i ≠ Sum.inr j := by simp
    have hr (i : Fin (n + 1)) :
        i ≠ j ↔ Sum.inr i ≠ Sum.inl (0 : Fin (n + 1)) ∧
          (Sum.inr i : Fin (n + 1) ⊕ Fin (n + 1)) ≠ Sum.inr j := by simp
    exact ((finSuccAboveEquiv 0).sumCongr (finSuccAboveEquiv j)).trans
      (((Equiv.subtypeEquivRight hl).sumCongr (Equiv.subtypeEquivRight hr)).trans
        (Equiv.subtypeSum (p := fun x : Fin (n + 1) ⊕ Fin (n + 1) ↦
          x ≠ Sum.inl 0 ∧ x ≠ Sum.inr j)).symm)
  map_rel_iff' := by
    rintro (i | i) (k | k)
    · change toLex (Sum.inl i.succ : Fin (n + 1) ⊕ Fin (n + 1)) ≤
          toLex (Sum.inl k.succ) ↔ toLex (Sum.inl i : Fin n ⊕ Fin n) ≤ toLex (Sum.inl k)
      simp only [Sum.Lex.inl_le_inl_iff, Fin.succ_le_succ_iff]
    · exact iff_of_true (Sum.Lex.inl_le_inr _ _) (Sum.Lex.inl_le_inr _ _)
    · exact iff_of_false Sum.Lex.not_inr_le_inl Sum.Lex.not_inr_le_inl
    · change toLex (Sum.inr (j.succAbove i) : Fin (n + 1) ⊕ Fin (n + 1)) ≤
          toLex (Sum.inr (j.succAbove k)) ↔ toLex (Sum.inr i : Fin n ⊕ Fin n) ≤ toLex (Sum.inr k)
      simp only [Sum.Lex.inr_le_inr_iff, (Fin.strictMono_succAbove j).le_iff_le]

/-- There are `n + j` indices between the first left index and the right index `j`. -/
private theorem card_between_block_indices {n : ℕ} (j : Fin (n + 1)) :
    #{x : Fin (n + 1) ⊕ₗ Fin (n + 1) |
        toLex (Sum.inl 0) < x ∧ x < toLex (Sum.inr j)} = n + (j : ℕ) := by
  let p : Fin (n + 1) ⊕ₗ Fin (n + 1) → Prop :=
    fun x ↦ toLex (Sum.inl 0) < x ∧ x < toLex (Sum.inr j)
  have hleft_mem (i : Fin (n + 1)) : p (toLex (Sum.inl i)) ↔ i ≠ 0 := by
    simp [p, pos_iff_ne_zero]
  have hright_mem (i : Fin (n + 1)) : p (toLex (Sum.inr i)) ↔ i < j := by
    simp [p]
  let e : {x // p x} ≃ {i : Fin (n + 1) // i ≠ 0} ⊕ {i : Fin (n + 1) // i < j} :=
    Equiv.subtypeSum.trans
      ((Equiv.subtypeEquivRight hleft_mem).sumCongr (Equiv.subtypeEquivRight hright_mem))
  have hleft := Fintype.card_congr (finSuccAboveEquiv (0 : Fin (n + 1))).symm
  have hright : Fintype.card {i : Fin (n + 1) // i < j} = (j : ℕ) := by
    have hfilter : ({i | i < j} : Finset (Fin (n + 1))) = Iio j := by ext i; simp
    rw [Fintype.card_subtype, hfilter, Fin.card_Iio]
  rw [← Fintype.card_subtype p, Fintype.card_congr e, Fintype.card_sum]
  rw [hleft, hright, Fintype.card_fin]

/-- Expanding the Pfaffian along the first left row leaves only right partners, with the
same minors as in the determinant expansion and an extra factor of `(-1) ^ n`. -/
private theorem pfaffian_fromBlocks_offDiagonal_succ {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ((fromBlocks 0 M (-Mᵀ) 0).submatrix ofLex ofLex).pfaffian =
      ∑ j : Fin (n + 1), (-1) ^ (n + (j : ℕ)) * M 0 j *
        ((fromBlocks 0 (M.submatrix Fin.succ j.succAbove)
          (-(M.submatrix Fin.succ j.succAbove)ᵀ) 0).submatrix ofLex ofLex).pfaffian := by
  classical
  let A : Matrix (Fin (n + 1) ⊕ₗ Fin (n + 1)) (Fin (n + 1) ⊕ₗ Fin (n + 1)) R :=
    (fromBlocks 0 M (-Mᵀ) 0).submatrix ofLex ofLex
  have hbot : IsBot (toLex (Sum.inl 0) : Fin (n + 1) ⊕ₗ Fin (n + 1)) := by
    rintro (i | j)
    · exact Sum.Lex.inl_le_inl_iff.mpr (Fin.zero_le i)
    · exact Sum.Lex.inl_le_inr _ _
  rw [pfaffian_eq_sum_mul_pfaffian_submatrix A hbot]
  let e : {i : Fin (n + 1) // i ≠ 0} ⊕ Fin (n + 1) ≃
      {b : Fin (n + 1) ⊕ₗ Fin (n + 1) // b ≠ toLex (Sum.inl 0)} :=
    { toFun := fun
        | .inl i => ⟨toLex (Sum.inl i.val), by simpa using i.property⟩
        | .inr j => ⟨toLex (Sum.inr j), by simp⟩
      invFun := fun
        | ⟨.inl i, hi⟩ => .inl ⟨i, fun h ↦ hi (congrArg Sum.inl h)⟩
        | ⟨.inr j, _⟩ => .inr j
      left_inv := by rintro (i | j) <;> rfl
      right_inv := by rintro ⟨i | j, h⟩ <;> rfl }
  let term (b : {b : Fin (n + 1) ⊕ₗ Fin (n + 1) // b ≠ toLex (Sum.inl 0)}) : R :=
    (-1) ^ #{x | toLex (Sum.inl 0) < x ∧ x < b.val} * A (toLex (Sum.inl 0)) b.val *
      (A.submatrix (Subtype.val : {x // x ≠ toLex (Sum.inl 0) ∧ x ≠ b.val} → _)
        Subtype.val).pfaffian
  calc
    ∑ b, term b = ∑ s, term (e s) := (e.sum_comp term).symm
    _ = _ := ?_
  rw [Fintype.sum_sum_type]
  have hzero (i : {i : Fin (n + 1) // i ≠ 0}) :
      A (toLex (Sum.inl 0)) (e (Sum.inl i)).val = 0 := by
    simp only [A, e, Equiv.coe_fn_mk, submatrix_apply, ofLex_toLex, fromBlocks_apply₁₁,
      Matrix.zero_apply]
  simp only [term, hzero, mul_zero, zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun j _ ↦ ?_
  have hminor :
      (A.submatrix (Subtype.val :
        {x : Fin (n + 1) ⊕ₗ Fin (n + 1) // x ≠ toLex (Sum.inl 0) ∧ x ≠ toLex (Sum.inr j)} → _)
        Subtype.val).pfaffian =
      ((fromBlocks 0 (M.submatrix Fin.succ j.succAbove)
        (-(M.submatrix Fin.succ j.succAbove)ᵀ) 0).submatrix ofLex ofLex).pfaffian := by
    rw [← pfaffian_submatrix_orderIso _ (offDiagonalMinorOrderIso j), submatrix_submatrix]
    congr 1
    ext (i | i) (k | k) <;> rfl
  simp only [e, Equiv.coe_fn_mk, A, submatrix_apply, ofLex_toLex, fromBlocks_apply₁₂,
    card_between_block_indices]
  exact congrArg (_ * ·) hminor

/-- The Pfaffian of a skew block matrix with zero diagonal blocks, in lexicographic block
order, is the determinant of its upper-right block times the sign
`(-1) ^ (n * (n - 1) / 2)`, where `n = Fintype.card α` (Haber, (16)). -/
theorem pfaffian_fromBlocks_offDiagonal (M : Matrix α α R) :
    ((fromBlocks 0 M (-Mᵀ) 0).submatrix ofLex ofLex).pfaffian =
      (-1) ^ (Fintype.card α * (Fintype.card α - 1) / 2) * M.det := by
  classical
  have fin_formula (n : ℕ) (N : Matrix (Fin n) (Fin n) R) :
      ((fromBlocks 0 N (-Nᵀ) 0).submatrix ofLex ofLex).pfaffian =
        (-1) ^ n.choose 2 * N.det := by
    induction n with
    | zero =>
      have : IsEmpty (Fin 0 ⊕ₗ Fin 0) := (ofLex : (Fin 0 ⊕ₗ Fin 0) ≃ _).isEmpty
      simp
    | succ n ih =>
      rw [pfaffian_fromBlocks_offDiagonal_succ, det_succ_row_zero,
        Nat.choose_succ_succ n 1, Nat.choose_one_right, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [ih, pow_add, pow_add]
      ring
  let e := Fintype.orderIsoFinOfCardEq α rfl
  have hblock :
      ((fromBlocks 0 M (-Mᵀ) 0).submatrix ofLex ofLex).submatrix
        (e.sumLexCongr e) (e.sumLexCongr e) =
      (fromBlocks 0 (M.submatrix e e) (-(M.submatrix e e)ᵀ) 0).submatrix ofLex ofLex := by
    ext (i | i) (j | j) <;> rfl
  rw [← pfaffian_submatrix_orderIso _ (e.sumLexCongr e), hblock, fin_formula,
    Nat.choose_two_right]
  exact congrArg (_ * ·) (det_submatrix_equiv_self e.toEquiv M)

end Matrix
