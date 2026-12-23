/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.SymplecticGroup.EvenSubset
import all TauCeti.LinearAlgebra.SymplecticGroup.EvenSubset
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The involutions of `Sp₄(𝔽₂)` through the even-subset representation

The exceptional isomorphism `S₆ ≃* Sp₄(𝔽₂)` of `TauCeti.EvenSubset.permMulEquivSymplecticGroup`
sorts the involutions of `Sp₄(𝔽₂)` by the cycle types of involutions of six letters: the
identity, the transpositions, the double transpositions and the triple transpositions. This file
computes, for each of these four classes, the two invariants of an involution `A` that separate
them in `Sp₄(𝔽₂)`:

* the rank of `A - 1`, which is `0`, `1`, `2` and `2` respectively. Transpositions act by
  transvections, the involutions with `rank (A - 1) = 1`;
* whether the diagonal of `A J` vanishes, `J` being the Gram matrix of the alternating form. It is
  nonzero exactly for the transpositions and the double transpositions.

So the two classes of involutions with `rank (A - 1) = 2` are told apart by the diagonal of `A J`.
By Lemma 5.2.7 of Boxer–Calegari–Gee–Pilloni, the nonvanishing of this diagonal is the criterion
for strong residual oddness of a polarized pair whose complex conjugation acts by `A`; this file
only computes the diagonal. In the basis `e₁, …, e₄` of `TauCeti.EvenSubset.matrix`, where `J` is
`TauCeti.EvenSubset.form`, the three nontrivial classes are represented by the images

```text
(12)        ↦  I₄ + E₁₄,
(12)(34)    ↦  I₄ + E₁₄ + E₂₃,
(12)(35)(46) ↦ I₄ + E₁₂ + E₃₄,
```

and also by the image `(I₂, I₂; 0, I₂)` of `(12)(34)(56)`.

Transported to Mathlib's `Matrix.symplecticGroup (Fin 2) (ZMod 2)` with its form `Matrix.J`, this
gives `TauCeti.EvenSubset.isConj_iff_rank_sub_one_eq_and_diag_mul_J_eq_zero_iff`: two involutions
of `Sp₄(𝔽₂)` are conjugate exactly when they have the same rank of `A - 1` and the diagonals of
`A J` vanish together. In particular `Sp₄(𝔽₂)` has exactly four conjugacy classes of
involutions, counting the identity: every involution is the identity or conjugate to the image of
`(12)`, `(12)(34)` or `(12)(35)(46)` (`TauCeti.EvenSubset.eq_one_or_isConj_of_sq_eq_one`), and
the class of each is cut out by the two invariants
(`TauCeti.EvenSubset.isConj_permMulEquivSymplecticGroup_swap_zero_one_iff` and the next two
theorems), which take different values on the four classes.

## Main declarations

* `TauCeti.EvenSubset.rank_matrix_sub_one_eq_of_isConj`: `rank (A - 1)` is a class function.
* `TauCeti.EvenSubset.rank_matrix_sub_one_of_cycleType_eq_two`,
  `TauCeti.EvenSubset.rank_matrix_sub_one_of_cycleType_eq_two_two`,
  `TauCeti.EvenSubset.rank_matrix_sub_one_of_cycleType_eq_two_two_two`: the ranks `1`, `2`, `2`.
* `TauCeti.EvenSubset.diag_matrix_mul_form_ne_zero_of_cycleType_eq_two`,
  `TauCeti.EvenSubset.diag_matrix_mul_form_ne_zero_of_cycleType_eq_two_two`,
  `TauCeti.EvenSubset.diag_matrix_mul_form_eq_zero_of_cycleType_eq_two_two_two`: the diagonal
  test.
* `TauCeti.EvenSubset.rank_coe_permMulEquivSymplecticGroup_sub_one`,
  `TauCeti.EvenSubset.diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff`: both invariants
  agree with their values in Mathlib's `Sp₄(𝔽₂)`.
* `TauCeti.EvenSubset.isConj_iff_rank_sub_one_eq_and_diag_mul_J_eq_zero_iff`: the classification
  of the involutions of `Sp₄(𝔽₂)`.
* `TauCeti.EvenSubset.eq_one_or_isConj_of_sq_eq_one`: the four classes exhaust the involutions.
* `TauCeti.EvenSubset.isConj_permMulEquivSymplecticGroup_swap_zero_one_iff`,
  `TauCeti.EvenSubset.isConj_permMulEquivSymplecticGroup_swap_zero_one_mul_swap_two_three_iff` and
  `isConj_permMulEquivSymplecticGroup_swap_zero_one_mul_swap_two_four_mul_swap_three_five_iff`:
  the invariants cutting out each nontrivial class.
* `TauCeti.EvenSubset.diag_mul_J_ne_zero_iff_of_sq_eq_one`: the diagonal of `A J` is nonzero
  exactly when `rank (A - 1) = 1`, or `rank (A - 1) = 2` and `A` is in the class of `(12)(34)`.

## Implementation notes

The rank of `A - 1` only depends on the conjugacy class of `A`
(`TauCeti.EvenSubset.rank_matrix_sub_one_eq_of_isConj`), so it is computed on the representatives
above, each `A - 1` being a product through `𝔽₂ʳ` with an `r × r` identity submatrix. The
diagonal of `A J` is evaluated by the kernel over all involutions of six letters.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*, §8.1,
  Lemma 5.2.7, Remark 5.2.8 and the proof of Lemma 8.2.4.
-/

public section

namespace TauCeti.EvenSubset

open Matrix Equiv Finset

/-! ### The rank of `A - 1` -/

/-- The rank of `A - 1` is invariant under conjugation in `S₆`. -/
theorem rank_matrix_sub_one_eq_of_isConj {σ τ : Perm (Fin 6)} (h : IsConj σ τ) :
    (matrix σ - 1).rank = (matrix τ - 1).rank := by
  obtain ⟨π, rfl⟩ := isConj_iff.mp h
  have hπ : matrix π * matrix π⁻¹ = 1 := by rw [← matrix_mul, mul_inv_cancel, matrix_one]
  let u : GL (Fin 4) (ZMod 2) :=
    ⟨matrix π, matrix π⁻¹, hπ, by rw [← matrix_mul, inv_mul_cancel, matrix_one]⟩
  rw [← rank_conjAct_smul (ConjAct.toConjAct u), ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct, matrix_mul, matrix_mul]
  simp only [u, Units.inv_mk, Units.val_mk]
  rw [mul_sub, sub_mul, mul_one, hπ]

/-- If `matrix σ - 1` factors through `𝔽₂ʳ` and has an `r × r` identity submatrix, its rank
is `r`. -/
private theorem rank_matrix_sub_one_eq_of_eq_mul {σ : Perm (Fin 6)} {r : ℕ}
    (B : Matrix (Fin 4) (Fin r) (ZMod 2)) (C : Matrix (Fin r) (Fin 4) (ZMod 2))
    (rows cols : Fin r → Fin 4) (hBC : matrix σ - 1 = B * C)
    (h₁ : (matrix σ - 1).submatrix rows cols = 1) : (matrix σ - 1).rank = r := by
  refine le_antisymm ?_ ?_
  · rw [hBC]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · have h := rank_submatrix_le_of_finite_width (matrix σ - 1) rows cols
    rwa [h₁, rank_one, Fintype.card_fin] at h

private theorem rank_matrix_swap_zero_one_sub_one : (matrix (swap 0 1) - 1).rank = 1 :=
  rank_matrix_sub_one_eq_of_eq_mul !![1; 0; 0; 0] !![0, 0, 0, 1] ![0] ![3] (by decide +kernel)
    (by decide +kernel)

private theorem rank_matrix_swap_zero_one_mul_swap_two_three_sub_one :
    (matrix (swap 0 1 * swap 2 3) - 1).rank = 2 :=
  rank_matrix_sub_one_eq_of_eq_mul !![1, 0; 0, 1; 0, 0; 0, 0] !![0, 0, 0, 1; 0, 0, 1, 0]
    ![0, 1] ![3, 2] (by decide +kernel) (by decide +kernel)

private theorem rank_matrix_swap_zero_one_mul_swap_two_three_mul_swap_four_five_sub_one :
    (matrix (swap 0 1 * swap 2 3 * swap 4 5) - 1).rank = 2 :=
  rank_matrix_sub_one_eq_of_eq_mul !![1, 0; 0, 1; 0, 0; 0, 0] !![0, 0, 1, 0; 0, 0, 0, 1]
    ![0, 1] ![2, 3] (by decide +kernel) (by decide +kernel)

private theorem cycleType_swap_zero_one : (swap (0 : Fin 6) 1).cycleType = {2} :=
  Perm.isSwap_iff_cycleType.mp ⟨0, 1, by decide, rfl⟩

private theorem cycleType_swap_zero_one_mul_swap_two_three :
    (swap (0 : Fin 6) 1 * swap 2 3).cycleType = {2, 2} :=
  Perm.cycleType_swap_mul_swap_of_nodup (by decide)

private theorem cycleType_swap_zero_one_mul_swap_two_four_mul_swap_three_five :
    (swap (0 : Fin 6) 1 * swap 2 4 * swap 3 5).cycleType = {2, 2, 2} := by
  rw [Perm.Disjoint.cycleType_mul (Perm.disjoint_iff_eq_or_eq.mpr (by decide)),
    Perm.cycleType_swap_mul_swap_of_nodup (by decide),
    Perm.isSwap_iff_cycleType.mp ⟨3, 5, by decide, rfl⟩]
  rfl

private theorem cycleType_swap_zero_one_mul_swap_two_three_mul_swap_four_five :
    (swap (0 : Fin 6) 1 * swap 2 3 * swap 4 5).cycleType = {2, 2, 2} := by
  rw [Perm.Disjoint.cycleType_mul (Perm.disjoint_iff_eq_or_eq.mpr (by decide)),
    cycleType_swap_zero_one_mul_swap_two_three, Perm.isSwap_iff_cycleType.mp ⟨4, 5, by decide, rfl⟩]
  rfl

/-- **Transpositions act by transvections**: for a transposition `σ`, `rank (matrix σ - 1) = 1`. -/
theorem rank_matrix_sub_one_of_cycleType_eq_two {σ : Perm (Fin 6)} (h : σ.cycleType = {2}) :
    (matrix σ - 1).rank = 1 := by
  rw [rank_matrix_sub_one_eq_of_isConj
    (Perm.isConj_iff_cycleType_eq.mpr (h.trans cycleType_swap_zero_one.symm)),
    rank_matrix_swap_zero_one_sub_one]

/-- A double transposition `σ` has `rank (matrix σ - 1) = 2`. -/
theorem rank_matrix_sub_one_of_cycleType_eq_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2}) : (matrix σ - 1).rank = 2 := by
  rw [rank_matrix_sub_one_eq_of_isConj (Perm.isConj_iff_cycleType_eq.mpr
    (h.trans cycleType_swap_zero_one_mul_swap_two_three.symm)),
    rank_matrix_swap_zero_one_mul_swap_two_three_sub_one]

/-- A triple transposition `σ` has `rank (matrix σ - 1) = 2`. -/
theorem rank_matrix_sub_one_of_cycleType_eq_two_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2, 2}) : (matrix σ - 1).rank = 2 := by
  rw [rank_matrix_sub_one_eq_of_isConj (Perm.isConj_iff_cycleType_eq.mpr
    (h.trans cycleType_swap_zero_one_mul_swap_two_three_mul_swap_four_five.symm)),
    rank_matrix_swap_zero_one_mul_swap_two_three_mul_swap_four_five_sub_one]

/-! ### The diagonal of `A J` -/

/-- The diagonal test over all involutions of six letters: the diagonal of `matrix σ * form`
vanishes exactly for the involutions moving no letter or all six letters. -/
private theorem diag_matrix_mul_form_eq_zero_iff_card_supportFinset :
    ∀ σ : Perm (Fin 6), σ ^ 2 = 1 →
      (diag (matrix σ * form) = 0 ↔ #σ.supportFinset = 0 ∨ #σ.supportFinset = 6) := by
  decide +kernel

/-- For a transposition `σ`, the diagonal of `matrix σ * form` is nonzero. -/
theorem diag_matrix_mul_form_ne_zero_of_cycleType_eq_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2}) : diag (matrix σ * form) ≠ 0 := by
  have hcard : #σ.supportFinset = 2 := by rw [← Perm.sum_cycleType, h]; rfl
  rw [Ne, diag_matrix_mul_form_eq_zero_iff_card_supportFinset σ
    (Perm.pow_prime_eq_one_iff.mpr (by simp [h])), hcard]
  decide

/-- For a double transposition `σ`, the diagonal of `matrix σ * form` is nonzero. -/
theorem diag_matrix_mul_form_ne_zero_of_cycleType_eq_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2}) : diag (matrix σ * form) ≠ 0 := by
  have hcard : #σ.supportFinset = 4 := by rw [← Perm.sum_cycleType, h]; rfl
  rw [Ne, diag_matrix_mul_form_eq_zero_iff_card_supportFinset σ
    (Perm.pow_prime_eq_one_iff.mpr (by simp [h])), hcard]
  decide

/-- For a triple transposition `σ`, the diagonal of `matrix σ * form` vanishes. -/
theorem diag_matrix_mul_form_eq_zero_of_cycleType_eq_two_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2, 2}) : diag (matrix σ * form) = 0 := by
  have hcard : #σ.supportFinset = 6 := by rw [← Perm.sum_cycleType, h]; rfl
  rw [diag_matrix_mul_form_eq_zero_iff_card_supportFinset σ
    (Perm.pow_prime_eq_one_iff.mpr (by simp [h])), hcard]
  exact Or.inr rfl

/-! ### The four classes of involutions of `Sp₄(𝔽₂)` -/

/-- An involution of six letters is the identity, a transposition, a double transposition or a
triple transposition. -/
private theorem cycleType_of_sq_eq_one {σ : Perm (Fin 6)} (h : σ ^ 2 = 1) :
    σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {2, 2, 2} := by
  have hσ := Perm.cycleType_of_pow_prime_eq_one h
  have hle := Perm.sum_cycleType_le σ
  rw [hσ, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hle
  rw [hσ]
  generalize σ.cycleType.card = k at hle
  have hk : k ≤ 3 := by omega
  interval_cases k <;> simp [Multiset.replicate_succ]

/-- The values of the two invariants `rank (A - 1)` and the vanishing of the diagonal of `A J` on
the four classes of involutions of six letters. -/
private theorem rank_and_diag_of_sq_eq_one {σ : Perm (Fin 6)} (h : σ ^ 2 = 1) :
    σ.cycleType = 0 ∧ (matrix σ - 1).rank = 0 ∧ diag (matrix σ * form) = 0 ∨
    σ.cycleType = {2} ∧ (matrix σ - 1).rank = 1 ∧ diag (matrix σ * form) ≠ 0 ∨
    σ.cycleType = {2, 2} ∧ (matrix σ - 1).rank = 2 ∧ diag (matrix σ * form) ≠ 0 ∨
    σ.cycleType = {2, 2, 2} ∧ (matrix σ - 1).rank = 2 ∧ diag (matrix σ * form) = 0 := by
  rcases cycleType_of_sq_eq_one h with hc | hc | hc | hc
  · obtain rfl := Perm.cycleType_eq_zero.mp hc
    refine Or.inl ⟨hc, by simp, ?_⟩
    rw [matrix_one, one_mul]
    decide
  · exact Or.inr <| Or.inl ⟨hc, rank_matrix_sub_one_of_cycleType_eq_two hc,
      diag_matrix_mul_form_ne_zero_of_cycleType_eq_two hc⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨hc, rank_matrix_sub_one_of_cycleType_eq_two_two hc,
      diag_matrix_mul_form_ne_zero_of_cycleType_eq_two_two hc⟩
  · exact Or.inr <| Or.inr <| Or.inr ⟨hc, rank_matrix_sub_one_of_cycleType_eq_two_two_two hc,
      diag_matrix_mul_form_eq_zero_of_cycleType_eq_two_two_two hc⟩

/-- The rank of `A - 1` does not depend on the basis: it is the same for `matrix σ` and for its
image `permMulEquivSymplecticGroup σ` in Mathlib's `Sp₄(𝔽₂)`. -/
theorem rank_coe_permMulEquivSymplecticGroup_sub_one (σ : Perm (Fin 6)) :
    ((permMulEquivSymplecticGroup σ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank =
      (matrix σ - 1).rank := by
  rw [coe_permMulEquivSymplecticGroup_apply, ← coe_reindexAlgEquiv (ZMod 2) (ZMod 2),
    ← map_one (reindexAlgEquiv (ZMod 2) (ZMod 2) symplecticIndex), ← map_sub,
    coe_reindexAlgEquiv, rank_reindex]

/-- The diagonal of `A J` vanishes for `permMulEquivSymplecticGroup σ` and Mathlib's
`Matrix.J (Fin 2) (ZMod 2)` exactly when that of `matrix σ * form` does, the two being related by
the reordering `TauCeti.EvenSubset.symplecticIndex` of the basis. -/
theorem diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff (σ : Perm (Fin 6)) :
    diag ((permMulEquivSymplecticGroup σ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) *
      J (Fin 2) (ZMod 2)) = 0 ↔ diag (matrix σ * form) = 0 := by
  rw [coe_permMulEquivSymplecticGroup_apply, ← reindex_form,
    ← coe_reindexAlgEquiv (ZMod 2) (ZMod 2), ← map_mul, coe_reindexAlgEquiv, reindex_apply,
    diag_submatrix]
  exact symplecticIndex.symm.surjective.injective_comp_right.eq_iff' rfl

/-- Two elements of `Sp₄(𝔽₂)` are conjugate exactly when the corresponding permutations of six
letters have the same cycle type. -/
private theorem isConj_iff_cycleType_symm_eq {A B : symplecticGroup (Fin 2) (ZMod 2)} :
    IsConj A B ↔ (permMulEquivSymplecticGroup.symm A).cycleType =
      (permMulEquivSymplecticGroup.symm B).cycleType := by
  rw [← Perm.isConj_iff_cycleType_eq, permMulEquivSymplecticGroup.symm.isConj_apply_iff]

/-- The values of the two invariants `rank (A - 1)` and the vanishing of the diagonal of `A J` on
the four classes of involutions of `Sp₄(𝔽₂)`, sorted by the cycle type of the corresponding
permutation of six letters. -/
private theorem rank_and_diag_mul_J_of_sq_eq_one {A : symplecticGroup (Fin 2) (ZMod 2)}
    (hA : A ^ 2 = 1) :
    (permMulEquivSymplecticGroup.symm A).cycleType = 0 ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 0 ∧
        diag ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)) = 0 ∨
      (permMulEquivSymplecticGroup.symm A).cycleType = {2} ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 1 ∧
        diag ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)) ≠ 0 ∨
      (permMulEquivSymplecticGroup.symm A).cycleType = {2, 2} ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
        diag ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)) ≠ 0 ∨
      (permMulEquivSymplecticGroup.symm A).cycleType = {2, 2, 2} ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
        diag ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)) = 0 := by
  obtain ⟨σ, rfl⟩ := permMulEquivSymplecticGroup.surjective A
  simp only [Ne, MulEquiv.symm_apply_apply, rank_coe_permMulEquivSymplecticGroup_sub_one,
    diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff]
  exact rank_and_diag_of_sq_eq_one
    (permMulEquivSymplecticGroup.injective (by rw [map_pow, map_one]; exact hA))

/-- **The involutions of `Sp₄(𝔽₂)`.** Two involutions `A`, `B` of `Sp₄(𝔽₂)` are conjugate if and
only if `rank (A - 1) = rank (B - 1)` and the diagonals of `A J` and `B J` vanish together. There
are four classes, counting the identity: the images of the identity, the transpositions, the double
transpositions and the triple transpositions of `S₆`, on which `rank (A - 1)` is `0`, `1`, `2`, `2`
and the diagonal of `A J` is zero, nonzero, nonzero and zero. -/
theorem isConj_iff_rank_sub_one_eq_and_diag_mul_J_eq_zero_iff
    {A B : symplecticGroup (Fin 2) (ZMod 2)} (hA : A ^ 2 = 1) (hB : B ^ 2 = 1) :
    IsConj A B ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank =
        ((B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank ∧
      (diag ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)) = 0 ↔
        diag ((B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)) = 0) := by
  rw [isConj_iff_cycleType_symm_eq]
  -- Both sides only depend on the classes of `A` and `B`: compare the sixteen pairs of classes.
  rcases rank_and_diag_mul_J_of_sq_eq_one hA with
    ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
  rcases rank_and_diag_mul_J_of_sq_eq_one hB with
    ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩ <;>
  · simp only [h₁, h₂, h₃, h₄, h₅, h₆]
    decide

/-- **Every involution of `Sp₄(𝔽₂)` lies in one of four classes**: it is the identity, or it is
conjugate to the image of `(12)`, of `(12)(34)` or of `(12)(35)(46)`. These four classes are
pairwise distinct: see `TauCeti.EvenSubset.isConj_permMulEquivSymplecticGroup_swap_zero_one_iff`
and the two following theorems. -/
theorem eq_one_or_isConj_of_sq_eq_one {A : symplecticGroup (Fin 2) (ZMod 2)} (hA : A ^ 2 = 1) :
    A = 1 ∨ IsConj A (permMulEquivSymplecticGroup (swap 0 1)) ∨
      IsConj A (permMulEquivSymplecticGroup (swap 0 1 * swap 2 3)) ∨
      IsConj A (permMulEquivSymplecticGroup (swap 0 1 * swap 2 4 * swap 3 5)) := by
  rw [← permMulEquivSymplecticGroup.symm.map_eq_one_iff, ← Perm.cycleType_eq_zero,
    isConj_iff_cycleType_symm_eq, isConj_iff_cycleType_symm_eq, isConj_iff_cycleType_symm_eq,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    cycleType_swap_zero_one, cycleType_swap_zero_one_mul_swap_two_three,
    cycleType_swap_zero_one_mul_swap_two_four_mul_swap_three_five]
  rcases rank_and_diag_mul_J_of_sq_eq_one hA with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
  simp only [h, true_or, or_true]

/-- An involution `A` of `Sp₄(𝔽₂)` is conjugate to the image `I₄ + E₁₄` of the transposition `(12)`
exactly when `rank (A - 1) = 1`, that is, when `A` is a transvection. -/
theorem isConj_permMulEquivSymplecticGroup_swap_zero_one_iff
    {A : symplecticGroup (Fin 2) (ZMod 2)} (hA : A ^ 2 = 1) :
    IsConj A (permMulEquivSymplecticGroup (swap 0 1)) ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 1 := by
  rw [isConj_iff_cycleType_symm_eq, MulEquiv.symm_apply_apply, cycleType_swap_zero_one]
  rcases rank_and_diag_mul_J_of_sq_eq_one hA with
    ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ <;>
  simp only [h₁, h₂] <;> decide

/-- An involution `A` of `Sp₄(𝔽₂)` is conjugate to the image `I₄ + E₁₄ + E₂₃` of the double
transposition `(12)(34)` exactly when `rank (A - 1) = 2` and the diagonal of `A J` is nonzero. -/
theorem isConj_permMulEquivSymplecticGroup_swap_zero_one_mul_swap_two_three_iff
    {A : symplecticGroup (Fin 2) (ZMod 2)} (hA : A ^ 2 = 1) :
    IsConj A (permMulEquivSymplecticGroup (swap 0 1 * swap 2 3)) ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
        diag ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)) ≠ 0 := by
  rw [isConj_iff_cycleType_symm_eq, MulEquiv.symm_apply_apply,
    cycleType_swap_zero_one_mul_swap_two_three]
  rcases rank_and_diag_mul_J_of_sq_eq_one hA with
    ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
  · simp only [Ne, h₁, h₂, h₃]
    decide

/-- An involution `A` of `Sp₄(𝔽₂)` is conjugate to the image `I₄ + E₁₂ + E₃₄` of the triple
transposition `(12)(35)(46)` exactly when `rank (A - 1) = 2` and the diagonal of `A J`
vanishes. -/
theorem isConj_permMulEquivSymplecticGroup_swap_zero_one_mul_swap_two_four_mul_swap_three_five_iff
    {A : symplecticGroup (Fin 2) (ZMod 2)} (hA : A ^ 2 = 1) :
    IsConj A (permMulEquivSymplecticGroup (swap 0 1 * swap 2 4 * swap 3 5)) ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
        diag ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)) = 0 := by
  rw [isConj_iff_cycleType_symm_eq, MulEquiv.symm_apply_apply,
    cycleType_swap_zero_one_mul_swap_two_four_mul_swap_three_five]
  rcases rank_and_diag_mul_J_of_sq_eq_one hA with
    ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
  · simp only [h₁, h₂, h₃]
    decide

/-- **The diagonal test for the involutions of `Sp₄(𝔽₂)`.** For an involution `A`, the diagonal
of `A J` is nonzero exactly when `rank (A - 1) = 1`, or `rank (A - 1) = 2` and `A` is conjugate to
the image `I₄ + E₁₄ + E₂₃` of `(12)(34)`. -/
theorem diag_mul_J_ne_zero_iff_of_sq_eq_one {A : symplecticGroup (Fin 2) (ZMod 2)}
    (hA : A ^ 2 = 1) :
    diag ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)) ≠ 0 ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 1 ∨
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
          IsConj A (permMulEquivSymplecticGroup (swap 0 1 * swap 2 3)) := by
  rw [isConj_iff_cycleType_symm_eq, MulEquiv.symm_apply_apply,
    cycleType_swap_zero_one_mul_swap_two_three]
  rcases rank_and_diag_mul_J_of_sq_eq_one hA with
    ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
  · simp only [Ne, h₁, h₂, h₃]
    decide

end TauCeti.EvenSubset
