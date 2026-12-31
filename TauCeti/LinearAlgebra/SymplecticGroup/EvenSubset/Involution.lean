/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.SymplecticGroup.EvenSubset
import all TauCeti.LinearAlgebra.SymplecticGroup.EvenSubset
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Group.Conj
import TauCeti.GroupTheory.Perm.Involution
import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.SymplecticGroup.Involution

/-!
# Involutions of `Sp₄(𝔽₂)` under the even-subset isomorphism

Write `ι : S₆ ≃* Sp₄(𝔽₂)` for the even-subset isomorphism of
`TauCeti.LinearAlgebra.SymplecticGroup.EvenSubset`, in the basis
`e₁ = r₁ + r₂, e₂ = r₃ + r₄, e₃ = r₃ + r₅, e₄ = r₁ + r₆` where the alternating form has Gram matrix
`J = TauCeti.EvenSubset.form`; on matrices it is `TauCeti.EvenSubset.matrix`. The involutions of
`Sp₄(𝔽₂)` are therefore the images of those of `S₆`: the transpositions, the double
transpositions and the triple transpositions, which with the identity form four conjugacy
classes. This file separates them by two conjugation invariants of a symplectic involution `A`:

* the rank of `A - 1`, which is `1` for a transposition and `2` for a double or a triple
  transposition;
* whether `A J` has a nonzero diagonal entry. This holds for transpositions and double
  transpositions, and fails for triple transpositions and the identity.

Through `TauCeti.EvenSubset.permMulEquivSymplecticGroup`, the diagonal test is a conjugation
invariant of involutions (`TauCeti.EvenSubset.diag_matrix_mul_form_eq_zero_iff_of_isConj`), by
the same statement for any symplectic group
(`SymplecticGroup.diag_coe_mul_J_eq_zero_iff_of_isConj`). It is not one for general elements:
`(123)(456)` and `(145)(236)` are conjugate, but only the first gives a nonzero diagonal.

Transported to Mathlib's `Matrix.symplecticGroup (Fin 2) (ZMod 2)` with its form `Matrix.J`, the
two invariants classify the involutions: two involutions of `Sp₄(𝔽₂)` are conjugate exactly when
they have the same rank of `A - 1` and the diagonals of `A J` vanish together. So `Sp₄(𝔽₂)` has
exactly four conjugacy classes of involutions, counting the identity: every involution is the
identity or conjugate to the image of `(12)`, `(12)(34)` or `(12)(35)(46)`, and the class of each
is cut out by the two invariants. Moreover `rank (A - 1) = 1`, or `rank (A - 1) = 2` together with
a vanishing diagonal of `A J`, forces `A` to be an involution: for every permutation that is not an
involution the kernel finds a nonzero `2 × 2` minor of `A - 1`, and for every such permutation for
which the diagonal of `A J` also vanishes a nonzero `3 × 3` minor. So the classes of `(12)` and
`(12)(35)(46)` are cut out by the two invariants among all elements of `Sp₄(𝔽₂)`, not only among
its involutions.

A nonzero diagonal of `A J` is the criterion of Boxer–Calegari–Gee–Pilloni (Remark 5.2.8) for a
complex conjugation acting by `A` to be strongly residually odd. Every nontrivial involution of
`A₅ ⊂ S₆` passes it, being a double transposition
(`TauCeti.EvenSubset.diag_matrix_mul_form_ne_zero_of_mem_alternatingGroup`).

## Main declarations

* `TauCeti.EvenSubset.rank_matrix_sub_one_of_isSwap`,
  `TauCeti.EvenSubset.rank_matrix_sub_one_of_cycleType_eq_two_two`,
  `TauCeti.EvenSubset.rank_matrix_sub_one_of_cycleType_eq_two_two_two`: the ranks `1`, `2`, `2` of
  `A - 1` for the three nontrivial classes.
* `TauCeti.EvenSubset.diag_matrix_mul_form_ne_zero_iff`: for an involution `σ`, the matrix
  `ι(σ) J` has a nonzero diagonal entry exactly when `σ` is a transposition or a double
  transposition.
* `TauCeti.EvenSubset.diag_mul_form_ne_zero_iff`: a symplectic involution `A` has `A J` of nonzero
  diagonal exactly when `rank (A - 1) = 1`, or `rank (A - 1) = 2` and `A` is conjugate to
  `I₄ + E₁₄ + E₂₃`, the image of `(12)(34)`.
* `TauCeti.EvenSubset.diag_matrix_mul_form_ne_zero_of_mem_alternatingGroup`: every nontrivial
  involution of `A₆` passes the diagonal test.
* `TauCeti.EvenSubset.rank_coe_permMulEquivSymplecticGroup_sub_one`,
  `TauCeti.EvenSubset.diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff`: both invariants
  agree with their values in Mathlib's `Sp₄(𝔽₂)`.
* `TauCeti.EvenSubset.isConj_iff_rank_sub_one_eq_and_diag_mul_J_eq_zero_iff`: the classification
  of the involutions of `Sp₄(𝔽₂)` by the two invariants.
* `TauCeti.EvenSubset.eq_one_or_isConj_of_sq_eq_one`: the four classes exhaust the involutions.
* `TauCeti.EvenSubset.isConj_permMulEquivSymplecticGroup_swap_zero_one_iff`,
  `TauCeti.EvenSubset.isConj_permMulEquivSymplecticGroup_swap_zero_one_mul_swap_two_three_iff` and
  `isConj_permMulEquivSymplecticGroup_swap_zero_one_mul_swap_two_four_mul_swap_three_five_iff`:
  the invariants cutting out each nontrivial class.
* `TauCeti.EvenSubset.diag_mul_J_ne_zero_iff_of_sq_eq_one`: for an involution `A` of `Sp₄(𝔽₂)`,
  the diagonal of `A J` is nonzero exactly when `rank (A - 1) = 1`, or `rank (A - 1) = 2` and `A`
  is in the class of `(12)(34)`.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  Remark 5.2.8, Lemma 8.1.3 and Lemma 8.2.4.
-/

public section

namespace TauCeti.EvenSubset

open Matrix Equiv Equiv.Perm

/-! ### The rank of `A - 1` -/

/-- The rank of `ι(σ) - 1` is a class function on `S₆`. -/
theorem rank_matrix_sub_one_eq_of_isConj {σ τ : Perm (Fin 6)} (h : IsConj σ τ) :
    (matrix σ - 1).rank = (matrix τ - 1).rank := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  have hconj : matrix (c * σ * c⁻¹) - 1 = matrix c * (matrix σ - 1) * matrix c⁻¹ := by
    rw [matrix_mul, matrix_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      matrix_mul_matrix_inv]
  rw [hconj, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_matrix _),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_matrix _)]

/-- A transposition acts by a transvection: `ι(σ) - 1` has rank one. -/
theorem rank_matrix_sub_one_of_isSwap {σ : Perm (Fin 6)} (h : σ.IsSwap) :
    (matrix σ - 1).rank = 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := h
  rw [← rank_matrix_sub_one_eq_of_isConj (isConj_swap (by decide : (0 : Fin 6) ≠ 1) hxy)]
  have hM : matrix (swap 0 1) - 1 = diagonal ![1, 0, 0, 0] * form := by
    rw [matrix_swap_zero_one, form_def]
    decide +kernel
  rw [hM, rank_mul_eq_left_of_isUnit_det _ _ isUnit_det_form, rank_diagonal]
  decide

/-- A double transposition `σ` has `ι(σ) - 1` of rank two. -/
theorem rank_matrix_sub_one_of_cycleType_eq_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2}) : (matrix σ - 1).rank = 2 := by
  rw [← rank_matrix_sub_one_eq_of_isConj (isConj_iff_cycleType_eq.mpr
    ((cycleType_swap_mul_swap_of_nodup (by decide : [(0 : Fin 6), 1, 2, 3].Nodup)).trans h.symm))]
  have hM : matrix (swap 0 1 * swap 2 3) - 1 = diagonal ![1, 1, 0, 0] * form := by
    rw [matrix_swap_zero_one_mul_swap_two_three, form_def]
    decide +kernel
  rw [hM, rank_mul_eq_left_of_isUnit_det _ _ isUnit_det_form, rank_diagonal]
  decide

/-- A triple transposition `σ` has `ι(σ) - 1` of rank two. -/
theorem rank_matrix_sub_one_of_cycleType_eq_two_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2, 2}) : (matrix σ - 1).rank = 2 := by
  rw [← rank_matrix_sub_one_eq_of_isConj (isConj_iff_cycleType_eq.mpr
    ((cycleType_swap_mul_swap_mul_swap_of_nodup
      (by decide : [(0 : Fin 6), 1, 2, 4, 3, 5].Nodup)).trans h.symm))]
  -- `ι((12)(35)(46)) - 1 = E₁₂ + E₃₄` is `diag(1, 0, 1, 0)` times the permutation matrix `P` of
  -- `(12)(34)`, and `P P = 1`.
  have hP : (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) (ZMod 2)) *
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] = 1 := by
    decide +kernel
  have hM : matrix (swap 0 1 * swap 2 4 * swap 3 5) - 1 =
      diagonal ![1, 0, 1, 0] * !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
    rw [matrix_swap_zero_one_mul_swap_two_four_mul_swap_three_five]
    decide +kernel
  rw [hM, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_right_inverse hP), rank_diagonal]
  decide

/-! ### The diagonal of `A J` -/

/-- The diagonal test for the image of `σ` in Mathlib's `Matrix.symplecticGroup (Fin 2) (ZMod 2)`,
with its form `Matrix.J`, is the diagonal test for `ι(σ)`: the two are related by the reordering
`TauCeti.EvenSubset.symplecticIndex` of the basis. -/
theorem diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff {σ : Perm (Fin 6)} :
    ((permMulEquivSymplecticGroup σ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) *
        J (Fin 2) (ZMod 2)).diag = 0 ↔ (matrix σ * form).diag = 0 := by
  rw [Iff.comm]
  rw [coe_permMulEquivSymplecticGroup_apply, ← reindex_form, reindex_apply, reindex_apply,
    submatrix_mul_equiv, diag_submatrix, Equiv.comp_symm_eq, Pi.zero_comp]

/-- For involutions, whether `ι(σ) J` has zero diagonal is a class function on `S₆`. This fails
for general elements: `(123)(456)` and `(145)(236)` are conjugate, but only the first gives a
nonzero diagonal. -/
theorem diag_matrix_mul_form_eq_zero_iff_of_isConj {σ τ : Perm (Fin 6)} (hσ : σ ^ 2 = 1)
    (h : IsConj σ τ) : (matrix σ * form).diag = 0 ↔ (matrix τ * form).diag = 0 := by
  rw [← diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff,
    ← diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff]
  exact SymplecticGroup.diag_coe_mul_J_eq_zero_iff_of_isConj (by rw [← map_pow, hσ, map_one])
    (permMulEquivSymplecticGroup.toMonoidHom.map_isConj h)

/-- A transposition `σ` has `ι(σ) J` of nonzero diagonal. -/
theorem diag_matrix_mul_form_ne_zero_of_isSwap {σ : Perm (Fin 6)} (h : σ.IsSwap) :
    (matrix σ * form).diag ≠ 0 := by
  obtain ⟨x, y, hxy, rfl⟩ := h
  rw [Ne, ← diag_matrix_mul_form_eq_zero_iff_of_isConj (by decide +kernel)
    (isConj_swap (by decide : (0 : Fin 6) ≠ 1) hxy), matrix_swap_zero_one, form_def]
  decide +kernel

/-- A double transposition `σ` has `ι(σ) J` of nonzero diagonal. -/
theorem diag_matrix_mul_form_ne_zero_of_cycleType_eq_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2}) : (matrix σ * form).diag ≠ 0 := by
  rw [Ne, ← diag_matrix_mul_form_eq_zero_iff_of_isConj (by decide +kernel)
    (isConj_iff_cycleType_eq.mpr ((cycleType_swap_mul_swap_of_nodup
      (by decide : [(0 : Fin 6), 1, 2, 3].Nodup)).trans h.symm)),
    matrix_swap_zero_one_mul_swap_two_three, form_def]
  decide +kernel

/-- A triple transposition `σ` has `ι(σ) J` of zero diagonal. -/
theorem diag_matrix_mul_form_eq_zero_of_cycleType_eq_two_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2, 2}) : (matrix σ * form).diag = 0 := by
  rw [← diag_matrix_mul_form_eq_zero_iff_of_isConj (by decide +kernel)
    (isConj_iff_cycleType_eq.mpr ((cycleType_swap_mul_swap_mul_swap_of_nodup
      (by decide : [(0 : Fin 6), 1, 2, 4, 3, 5].Nodup)).trans h.symm)),
    matrix_swap_zero_one_mul_swap_two_four_mul_swap_three_five, form_def]
  decide +kernel

/-- **The diagonal test for involutions of `S₆`.** For an involution `σ`, the matrix `ι(σ) J`
has a nonzero diagonal entry exactly when `σ` is a transposition or a double transposition. -/
theorem diag_matrix_mul_form_ne_zero_iff {σ : Perm (Fin 6)} (hσ : σ ^ 2 = 1) :
    (matrix σ * form).diag ≠ 0 ↔ σ.IsSwap ∨ σ.cycleType = {2, 2} := by
  rw [isSwap_iff_cycleType]
  rcases cycleType_eq_of_sq_eq_one_of_card_le_six (Fintype.card_fin 6).le hσ with h | h | h | h
  · refine iff_of_false ?_ (by rw [h]; decide)
    rw [cycleType_eq_zero.mp h, matrix_one, Matrix.one_mul, not_not, form_def]
    decide +kernel
  · exact iff_of_true (diag_matrix_mul_form_ne_zero_of_isSwap (isSwap_iff_cycleType.mpr h))
      (Or.inl h)
  · exact iff_of_true (diag_matrix_mul_form_ne_zero_of_cycleType_eq_two_two h) (Or.inr h)
  · exact iff_of_false (not_not.mpr (diag_matrix_mul_form_eq_zero_of_cycleType_eq_two_two_two h))
      (by rw [h]; decide)

/-- Every nontrivial involution `σ` of `A₆`, in particular of `A₅`, is a double transposition, so
`ι(σ) J` has a nonzero diagonal entry. -/
theorem diag_matrix_mul_form_ne_zero_of_mem_alternatingGroup {σ : Perm (Fin 6)}
    (hA : σ ∈ alternatingGroup (Fin 6)) (hσ : σ ^ 2 = 1) (h1 : σ ≠ 1) :
    (matrix σ * form).diag ≠ 0 := by
  rw [mem_alternatingGroup, sign_of_cycleType] at hA
  rcases cycleType_eq_of_sq_eq_one_of_card_le_six (Fintype.card_fin 6).le hσ with h | h | h | h
  · exact absurd (cycleType_eq_zero.mp h) h1
  · rw [h] at hA
    exact absurd hA (by decide)
  · exact diag_matrix_mul_form_ne_zero_of_cycleType_eq_two_two h
  · rw [h] at hA
    exact absurd hA (by decide)

/-! ### Involutions of `Sp₄(𝔽₂)` -/

/-- A matrix preserving the form is conjugate, by a matrix preserving the form, to the image
`I₄ + E₁₄ + E₂₃` of `(12)(34)` exactly when it is the image of a double transposition. -/
private theorem exists_mul_eq_iff_cycleType_eq_two_two (σ : Perm (Fin 6)) :
    (∃ g, gᵀ * form * g = form ∧
        matrix σ * g = g * !![1, 0, 0, 1; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1]) ↔
      σ.cycleType = {2, 2} := by
  rw [← matrix_swap_zero_one_mul_swap_two_three]
  constructor
  · rintro ⟨g, hg, hσg⟩
    obtain ⟨c, rfl⟩ := exists_matrix_eq_iff.mpr hg
    rw [← matrix_mul, ← matrix_mul] at hσg
    have hc : c * (swap 0 1 * swap 2 3) * c⁻¹ = σ := by
      rw [← matrix_injective hσg, mul_inv_cancel_right]
    rw [← isConj_iff_cycleType_eq.mp (isConj_iff.mpr ⟨c, hc⟩),
      cycleType_swap_mul_swap_of_nodup (by decide)]
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr ((cycleType_swap_mul_swap_of_nodup
      (by decide : [(0 : Fin 6), 1, 2, 3].Nodup)).trans h.symm))
    refine ⟨matrix c, transpose_matrix_mul_form_mul_matrix c, ?_⟩
    rw [← matrix_mul, ← matrix_mul, ← hc, inv_mul_cancel_right]

/-- **The diagonal test for involutions of `Sp₄(𝔽₂)`.** Let `A` be an involution preserving the
form `J`. Then `A J` has a nonzero diagonal entry exactly when either `A - 1` has rank one, or
`A - 1` has rank two and `A` is conjugate under the isometry group of `J` to
`I₄ + E₁₄ + E₂₃`, the image of `(12)(34)`. -/
theorem diag_mul_form_ne_zero_iff {A : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hA : Aᵀ * form * A = form) (hA₂ : A * A = 1) :
    (A * form).diag ≠ 0 ↔ (A - 1).rank = 1 ∨ ((A - 1).rank = 2 ∧ ∃ g, gᵀ * form * g = form ∧
      A * g = g * !![1, 0, 0, 1; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1]) := by
  obtain ⟨σ, rfl⟩ := exists_matrix_eq_iff.mpr hA
  have hσ : σ ^ 2 = 1 := matrix_injective (by rw [sq, matrix_mul, hA₂, matrix_one])
  rw [exists_mul_eq_iff_cycleType_eq_two_two, diag_matrix_mul_form_ne_zero_iff hσ,
    isSwap_iff_cycleType]
  rcases cycleType_eq_of_sq_eq_one_of_card_le_six (Fintype.card_fin 6).le hσ with h | h | h | h
  · rw [cycleType_eq_zero.mp h, matrix_one, sub_self, rank_zero, cycleType_one]
    decide
  · rw [rank_matrix_sub_one_of_isSwap (isSwap_iff_cycleType.mpr h), h]
    decide
  · rw [rank_matrix_sub_one_of_cycleType_eq_two_two h, h]
    decide
  · rw [rank_matrix_sub_one_of_cycleType_eq_two_two_two h, h]
    decide

/-! ### The four classes of involutions of `Sp₄(𝔽₂)` -/

private theorem cycleType_swap_zero_one : (swap (0 : Fin 6) 1).cycleType = {2} :=
  isSwap_iff_cycleType.mp ⟨0, 1, by decide, rfl⟩

private theorem cycleType_swap_zero_one_mul_swap_two_three :
    (swap (0 : Fin 6) 1 * swap 2 3).cycleType = {2, 2} :=
  cycleType_swap_mul_swap_of_nodup (by decide)

private theorem cycleType_swap_zero_one_mul_swap_two_four_mul_swap_three_five :
    (swap (0 : Fin 6) 1 * swap 2 4 * swap 3 5).cycleType = {2, 2, 2} :=
  cycleType_swap_mul_swap_mul_swap_of_nodup (by decide)

/-- A permutation of six letters that is not an involution has a nonzero `2 × 2` minor of
`ι(σ) - 1`, checked by the kernel over all permutations. -/
private theorem exists_minor_two_ne_zero_of_sq_ne_one :
    ∀ σ : Perm (Fin 6), σ ^ 2 ≠ 1 →
      ∃ i j k l : Fin 4, (matrix σ - 1).pairMinor (i, j) (k, l) ≠ 0 := by
  simp only [pairMinor_eq]
  decide +kernel

/-- A permutation of six letters that is not an involution, and for which `ι(σ) J` has zero
diagonal, has a nonzero `3 × 3` minor of `ι(σ) - 1`, checked by the kernel over all
permutations. -/
private theorem exists_minor_three_ne_zero_of_sq_ne_one :
    ∀ σ : Perm (Fin 6), σ ^ 2 ≠ 1 → (matrix σ * form).diag = 0 →
      ∃ i k : Fin 4, ((matrix σ - 1).submatrix i.succAbove k.succAbove).det ≠ 0 := by
  simp only [det_fin_three, submatrix_apply]
  decide +kernel

/-- A permutation `σ` of six letters with `rank (ι(σ) - 1) = 1` is an involution. -/
private theorem sq_eq_one_of_rank_matrix_sub_one_eq_one {σ : Perm (Fin 6)}
    (h : (matrix σ - 1).rank = 1) : σ ^ 2 = 1 := by
  by_contra hσ
  obtain ⟨i, j, k, l, hikjl⟩ := exists_minor_two_ne_zero_of_sq_ne_one σ hσ
  have hdet := rank_le_iff_forall_det_submatrix_eq_zero'.mp h.le ![i, j] ![k, l]
  rw [det_fin_two] at hdet
  exact hikjl (by simpa [pairMinor_eq] using hdet)

/-- A permutation `σ` of six letters with `rank (ι(σ) - 1) = 2` and `ι(σ) J` of zero diagonal is
an involution. -/
private theorem sq_eq_one_of_rank_matrix_sub_one_eq_two {σ : Perm (Fin 6)}
    (h : (matrix σ - 1).rank = 2) (hdiag : (matrix σ * form).diag = 0) : σ ^ 2 = 1 := by
  by_contra hσ
  obtain ⟨i, k, hik⟩ := exists_minor_three_ne_zero_of_sq_ne_one σ hσ hdiag
  exact hik (rank_le_iff_forall_det_submatrix_eq_zero.mp h.le i.succAboveEmb k.succAboveEmb)

/-- The values of the two invariants `rank (A - 1)` and the vanishing of the diagonal of `A J` on
the four classes of involutions of six letters. -/
private theorem rank_and_diag_of_sq_eq_one {σ : Perm (Fin 6)} (h : σ ^ 2 = 1) :
    σ.cycleType = 0 ∧ (matrix σ - 1).rank = 0 ∧ (matrix σ * form).diag = 0 ∨
    σ.cycleType = {2} ∧ (matrix σ - 1).rank = 1 ∧ (matrix σ * form).diag ≠ 0 ∨
    σ.cycleType = {2, 2} ∧ (matrix σ - 1).rank = 2 ∧ (matrix σ * form).diag ≠ 0 ∨
    σ.cycleType = {2, 2, 2} ∧ (matrix σ - 1).rank = 2 ∧ (matrix σ * form).diag = 0 := by
  rcases cycleType_eq_of_sq_eq_one_of_card_le_six (Fintype.card_fin 6).le h with
    hc | hc | hc | hc
  · obtain rfl := cycleType_eq_zero.mp hc
    refine Or.inl ⟨hc, by rw [matrix_one, sub_self, rank_zero], ?_⟩
    rw [matrix_one, Matrix.one_mul, form_def]
    decide +kernel
  · exact Or.inr <| Or.inl ⟨hc, rank_matrix_sub_one_of_isSwap (isSwap_iff_cycleType.mpr hc),
      diag_matrix_mul_form_ne_zero_of_isSwap (isSwap_iff_cycleType.mpr hc)⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨hc, rank_matrix_sub_one_of_cycleType_eq_two_two hc,
      diag_matrix_mul_form_ne_zero_of_cycleType_eq_two_two hc⟩
  · exact Or.inr <| Or.inr <| Or.inr ⟨hc, rank_matrix_sub_one_of_cycleType_eq_two_two_two hc,
      diag_matrix_mul_form_eq_zero_of_cycleType_eq_two_two_two hc⟩

/-- The rank of `A - 1` does not depend on the basis: it is the same for `ι(σ)` and for its
image `permMulEquivSymplecticGroup σ` in Mathlib's `Sp₄(𝔽₂)`. -/
theorem rank_coe_permMulEquivSymplecticGroup_sub_one {σ : Perm (Fin 6)} :
    ((permMulEquivSymplecticGroup σ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank =
      (matrix σ - 1).rank := by
  rw [coe_permMulEquivSymplecticGroup_apply, ← coe_reindexAlgEquiv (ZMod 2) (ZMod 2),
    ← map_one (reindexAlgEquiv (ZMod 2) (ZMod 2) symplecticIndex), ← map_sub,
    coe_reindexAlgEquiv, rank_reindex]

/-- Two elements of `Sp₄(𝔽₂)` are conjugate exactly when the corresponding permutations of six
letters have the same cycle type. -/
private theorem isConj_iff_cycleType_symm_eq {A B : symplecticGroup (Fin 2) (ZMod 2)} :
    IsConj A B ↔ (permMulEquivSymplecticGroup.symm A).cycleType =
      (permMulEquivSymplecticGroup.symm B).cycleType := by
  rw [← isConj_iff_cycleType_eq, permMulEquivSymplecticGroup.symm.isConj_apply_iff]

/-- The values of the two invariants `rank (A - 1)` and the vanishing of the diagonal of `A J` on
the four classes of involutions of `Sp₄(𝔽₂)`, sorted by the cycle type of the corresponding
permutation of six letters. -/
private theorem rank_and_diag_mul_J_of_sq_eq_one {A : symplecticGroup (Fin 2) (ZMod 2)}
    (hA : A ^ 2 = 1) :
    (permMulEquivSymplecticGroup.symm A).cycleType = 0 ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 0 ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)).diag = 0 ∨
      (permMulEquivSymplecticGroup.symm A).cycleType = {2} ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 1 ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)).diag ≠ 0 ∨
      (permMulEquivSymplecticGroup.symm A).cycleType = {2, 2} ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)).diag ≠ 0 ∨
      (permMulEquivSymplecticGroup.symm A).cycleType = {2, 2, 2} ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)).diag = 0 := by
  obtain ⟨σ, rfl⟩ := permMulEquivSymplecticGroup.surjective A
  simp only [Ne, MulEquiv.symm_apply_apply, rank_coe_permMulEquivSymplecticGroup_sub_one,
    diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff]
  exact rank_and_diag_of_sq_eq_one
    (permMulEquivSymplecticGroup.injective (by rw [map_pow, map_one]; exact hA))

/-- An element of `Sp₄(𝔽₂)` conjugate to the image of an involution of six letters is an
involution. -/
private theorem sq_eq_one_of_isConj {A : symplecticGroup (Fin 2) (ZMod 2)} {σ : Perm (Fin 6)}
    (h : IsConj A (permMulEquivSymplecticGroup σ)) (hσ : σ ^ 2 = 1) : A ^ 2 = 1 := by
  rw [← isConj_one_left, ← map_one permMulEquivSymplecticGroup, ← hσ, map_pow]
  exact h.pow 2

/-- An element `A` of `Sp₄(𝔽₂)` with `rank (A - 1) = 1` is an involution. -/
private theorem sq_eq_one_of_rank_sub_one_eq_one {A : symplecticGroup (Fin 2) (ZMod 2)}
    (h : ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 1) : A ^ 2 = 1 := by
  obtain ⟨σ, rfl⟩ := permMulEquivSymplecticGroup.surjective A
  rw [rank_coe_permMulEquivSymplecticGroup_sub_one] at h
  rw [← map_pow, sq_eq_one_of_rank_matrix_sub_one_eq_one h, map_one]

/-- An element `A` of `Sp₄(𝔽₂)` with `rank (A - 1) = 2` and `A J` of zero diagonal is an
involution. -/
private theorem sq_eq_one_of_rank_sub_one_eq_two {A : symplecticGroup (Fin 2) (ZMod 2)}
    (h : ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2)
    (hdiag : ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) *
      J (Fin 2) (ZMod 2)).diag = 0) : A ^ 2 = 1 := by
  obtain ⟨σ, rfl⟩ := permMulEquivSymplecticGroup.surjective A
  rw [rank_coe_permMulEquivSymplecticGroup_sub_one] at h
  rw [diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff] at hdiag
  rw [← map_pow, sq_eq_one_of_rank_matrix_sub_one_eq_two h hdiag, map_one]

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
      (((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)).diag = 0 ↔
        ((B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)).diag = 0) := by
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
  rw [← permMulEquivSymplecticGroup.symm.map_eq_one_iff, ← cycleType_eq_zero,
    isConj_iff_cycleType_symm_eq, isConj_iff_cycleType_symm_eq, isConj_iff_cycleType_symm_eq,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    cycleType_swap_zero_one, cycleType_swap_zero_one_mul_swap_two_three,
    cycleType_swap_zero_one_mul_swap_two_four_mul_swap_three_five]
  exact cycleType_eq_of_sq_eq_one_of_card_le_six (Fintype.card_fin 6).le
    (by rw [← map_pow, hA, map_one])

/-- An element `A` of `Sp₄(𝔽₂)` is conjugate to the image of the transposition `(12)` (whose
matrix in the basis `e₁, …, e₄` of `TauCeti.EvenSubset.matrix` is `I₄ + E₁₄`) exactly when
`rank (A - 1) = 1`, that is, when `A` is a transvection. Both sides force `A` to be an
involution. -/
theorem isConj_permMulEquivSymplecticGroup_swap_zero_one_iff
    {A : symplecticGroup (Fin 2) (ZMod 2)} :
    IsConj A (permMulEquivSymplecticGroup (swap 0 1)) ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 1 := by
  have key (hA : A ^ 2 = 1) : IsConj A (permMulEquivSymplecticGroup (swap 0 1)) ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 1 := by
    rw [isConj_iff_cycleType_symm_eq, MulEquiv.symm_apply_apply, cycleType_swap_zero_one]
    rcases rank_and_diag_mul_J_of_sq_eq_one hA with
      ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩ <;>
    simp only [h₁, h₂] <;> decide
  exact ⟨fun h ↦ (key (sq_eq_one_of_isConj h (by rw [sq, Equiv.swap_mul_self]))).mp h,
    fun h ↦ (key (sq_eq_one_of_rank_sub_one_eq_one h)).mpr h⟩

/-- An involution `A` of `Sp₄(𝔽₂)` is conjugate to the image of the double transposition
`(12)(34)` (whose matrix in the basis `e₁, …, e₄` of `TauCeti.EvenSubset.matrix` is
`I₄ + E₁₄ + E₂₃`) exactly when `rank (A - 1) = 2` and the diagonal of `A J` is nonzero. -/
theorem isConj_permMulEquivSymplecticGroup_swap_zero_one_mul_swap_two_three_iff
    {A : symplecticGroup (Fin 2) (ZMod 2)} (hA : A ^ 2 = 1) :
    IsConj A (permMulEquivSymplecticGroup (swap 0 1 * swap 2 3)) ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)).diag ≠ 0 := by
  rw [isConj_iff_cycleType_symm_eq, MulEquiv.symm_apply_apply,
    cycleType_swap_zero_one_mul_swap_two_three]
  rcases rank_and_diag_mul_J_of_sq_eq_one hA with
    ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
  · simp only [Ne, h₁, h₂, h₃]
    decide

/-- An element `A` of `Sp₄(𝔽₂)` is conjugate to the image of the triple transposition
`(12)(35)(46)` (whose matrix in the basis `e₁, …, e₄` of `TauCeti.EvenSubset.matrix` is
`I₄ + E₁₂ + E₃₄`) exactly when `rank (A - 1) = 2` and the diagonal of `A J` vanishes. Both sides
force `A` to be an involution. -/
theorem isConj_permMulEquivSymplecticGroup_swap_zero_one_mul_swap_two_four_mul_swap_three_five_iff
    {A : symplecticGroup (Fin 2) (ZMod 2)} :
    IsConj A (permMulEquivSymplecticGroup (swap 0 1 * swap 2 4 * swap 3 5)) ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)).diag = 0 := by
  have key (hA : A ^ 2 = 1) :
      IsConj A (permMulEquivSymplecticGroup (swap 0 1 * swap 2 4 * swap 3 5)) ↔
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
          ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) *
            J (Fin 2) (ZMod 2)).diag = 0 := by
    rw [isConj_iff_cycleType_symm_eq, MulEquiv.symm_apply_apply,
      cycleType_swap_zero_one_mul_swap_two_four_mul_swap_three_five]
    rcases rank_and_diag_mul_J_of_sq_eq_one hA with
      ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    · simp only [h₁, h₂, h₃]
      decide
  exact ⟨fun h ↦ (key (sq_eq_one_of_isConj h (by decide))).mp h,
    fun h ↦ (key (sq_eq_one_of_rank_sub_one_eq_two h.1 h.2)).mpr h⟩

/-- **The diagonal test for the involutions of `Sp₄(𝔽₂)`.** For an involution `A`, the diagonal
of `A J` is nonzero exactly when `rank (A - 1) = 1`, or `rank (A - 1) = 2` and `A` is conjugate to
the image of `(12)(34)`. -/
theorem diag_mul_J_ne_zero_iff_of_sq_eq_one {A : symplecticGroup (Fin 2) (ZMod 2)}
    (hA : A ^ 2 = 1) :
    ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) * J (Fin 2) (ZMod 2)).diag ≠ 0 ↔
      ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 1 ∨
        ((A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) - 1).rank = 2 ∧
          IsConj A (permMulEquivSymplecticGroup (swap 0 1 * swap 2 3)) := by
  obtain ⟨σ, rfl⟩ := permMulEquivSymplecticGroup.surjective A
  have hσ : σ ^ 2 = 1 := permMulEquivSymplecticGroup.injective (by rw [map_pow, map_one, hA])
  rw [Ne, diag_coe_permMulEquivSymplecticGroup_mul_J_eq_zero_iff, ← Ne,
    rank_coe_permMulEquivSymplecticGroup_sub_one, isConj_iff_cycleType_symm_eq,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    cycleType_swap_zero_one_mul_swap_two_three, ← exists_mul_eq_iff_cycleType_eq_two_two]
  exact diag_mul_form_ne_zero_iff (transpose_matrix_mul_form_mul_matrix σ)
    (by rw [← matrix_mul, ← sq, hσ, matrix_one])

end TauCeti.EvenSubset
