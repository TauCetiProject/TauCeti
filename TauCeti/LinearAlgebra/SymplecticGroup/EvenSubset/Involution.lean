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
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal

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

For an involution `A` the matrix `A J` is symmetric, and congruence `M ↦ g M gᵀ` preserves
symmetric matrices of zero diagonal in characteristic two (`Matrix.IsAltMod.transpose_mul_mul`).
Since `(g A g⁻¹) J = g (A J) gᵀ` for `g` preserving `J`, the diagonal test is a conjugation
invariant of involutions (`TauCeti.EvenSubset.diag_matrix_mul_form_eq_zero_iff_of_isConj`). It is
not one for general elements: `(123)(456)` and `(145)(236)` are conjugate, but only the first gives
a nonzero diagonal.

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

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  Remark 5.2.8, Lemma 8.1.3 and Lemma 8.2.4.
-/

public section

namespace TauCeti.EvenSubset

open Matrix Equiv Equiv.Perm

/-! ### Preliminaries on `TauCeti.EvenSubset.form` and `TauCeti.EvenSubset.matrix` -/

private theorem form_mul_form : form * form = 1 := by
  rw [form_def]
  decide +kernel

private theorem transpose_form : formᵀ = form := by
  rw [form_def]
  decide +kernel

private theorem isUnit_det_form : IsUnit form.det :=
  isUnit_det_of_right_inverse form_mul_form

private theorem matrix_mul_matrix_inv (τ : Perm (Fin 6)) : matrix τ * matrix τ⁻¹ = 1 := by
  rw [← matrix_mul, mul_inv_cancel, matrix_one]

private theorem isUnit_det_matrix (τ : Perm (Fin 6)) : IsUnit (matrix τ).det :=
  isUnit_det_of_right_inverse (matrix_mul_matrix_inv τ)

/-! ### The conjugacy classes of involutions of `S₆` -/

/-- An involution of six letters is the identity, a transposition, a double transposition or a
triple transposition. -/
private theorem cycleType_eq_of_sq_eq_one {σ : Perm (Fin 6)} (hσ : σ ^ 2 = 1) :
    σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {2, 2, 2} := by
  have h := cycleType_of_pow_prime_eq_one hσ
  have hle := σ.sum_cycleType_le
  rw [h, Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul] at hle
  rw [h]
  generalize Multiset.card σ.cycleType = k at hle ⊢
  have hk : k ≤ 3 := by omega
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem isConj_swap_zero_one {σ : Perm (Fin 6)} (h : σ.IsSwap) : IsConj (swap 0 1) σ := by
  obtain ⟨x, y, hxy, rfl⟩ := h
  exact isConj_swap (by decide) hxy

private theorem isConj_swap_zero_one_mul_swap_two_three {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2}) : IsConj (swap 0 1 * swap 2 3) σ :=
  isConj_iff_cycleType_eq.mpr ((cycleType_swap_mul_swap_of_nodup (by decide)).trans h.symm)

/-- The permutation `(12)(35)(46)` is a triple transposition. -/
private theorem cycleType_swap_zero_one_mul_swap_two_four_mul_swap_three_five :
    (swap (0 : Fin 6) 1 * swap 2 4 * swap 3 5).cycleType = {2, 2, 2} := by
  have hd : Disjoint (swap (0 : Fin 6) 1 * swap 2 4) (swap 3 5) := by
    intro x
    fin_cases x <;> decide
  rw [hd.cycleType_mul, cycleType_swap_mul_swap_of_nodup (by decide),
    isSwap_iff_cycleType.mp ⟨3, 5, by decide, rfl⟩]
  rfl

private theorem isConj_swap_zero_one_mul_swap_two_four_mul_swap_three_five {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2, 2}) : IsConj (swap 0 1 * swap 2 4 * swap 3 5) σ :=
  isConj_iff_cycleType_eq.mpr
    (cycleType_swap_zero_one_mul_swap_two_four_mul_swap_three_five.trans h.symm)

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
  rw [← rank_matrix_sub_one_eq_of_isConj (isConj_swap_zero_one h)]
  have hM : matrix (swap 0 1) - 1 = diagonal ![1, 0, 0, 0] * form := by
    rw [matrix_swap_zero_one, form_def]
    decide +kernel
  rw [hM, rank_mul_eq_left_of_isUnit_det _ _ isUnit_det_form, rank_diagonal]
  decide

/-- A double transposition `σ` has `ι(σ) - 1` of rank two. -/
theorem rank_matrix_sub_one_of_cycleType_eq_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2}) : (matrix σ - 1).rank = 2 := by
  rw [← rank_matrix_sub_one_eq_of_isConj (isConj_swap_zero_one_mul_swap_two_three h)]
  have hM : matrix (swap 0 1 * swap 2 3) - 1 = diagonal ![1, 1, 0, 0] * form := by
    rw [matrix_swap_zero_one_mul_swap_two_three, form_def]
    decide +kernel
  rw [hM, rank_mul_eq_left_of_isUnit_det _ _ isUnit_det_form, rank_diagonal]
  decide

/-- A triple transposition `σ` has `ι(σ) - 1` of rank two. -/
theorem rank_matrix_sub_one_of_cycleType_eq_two_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2, 2}) : (matrix σ - 1).rank = 2 := by
  rw [← rank_matrix_sub_one_eq_of_isConj
    (isConj_swap_zero_one_mul_swap_two_four_mul_swap_three_five h)]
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

/-- For an involution `σ`, the matrix `ι(σ) J` is symmetric. -/
theorem transpose_matrix_mul_form_of_sq_eq_one {σ : Perm (Fin 6)} (hσ : σ ^ 2 = 1) :
    (matrix σ * form)ᵀ = matrix σ * form := by
  have hinv : matrix σ * matrix σ = 1 := by rw [← matrix_mul, ← sq, hσ, matrix_one]
  -- From `Aᵀ J A = J` and `A A = 1` we get `Aᵀ J = J A`, hence `J Aᵀ = A J` as `J J = 1`.
  have h : (matrix σ)ᵀ * form = form * matrix σ := by
    calc (matrix σ)ᵀ * form = (matrix σ)ᵀ * form * (matrix σ * matrix σ) := by
          rw [hinv, Matrix.mul_one]
      _ = form * matrix σ := by
          rw [← Matrix.mul_assoc, transpose_matrix_mul_form_mul_matrix]
  rw [transpose_mul, transpose_form]
  calc form * (matrix σ)ᵀ = form * ((matrix σ)ᵀ * form) * form := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, form_mul_form, Matrix.mul_one]
    _ = matrix σ * form := by
        rw [h, ← Matrix.mul_assoc, form_mul_form, Matrix.one_mul]

/-- Conjugating by `ι(c)` acts on `ι(σ) J` by the congruence `M ↦ ι(c) M ι(c)ᵀ`. -/
private theorem matrix_conj_mul_form (σ c : Perm (Fin 6)) :
    matrix (c * σ * c⁻¹) * form = matrix c * (matrix σ * form) * (matrix c)ᵀ := by
  -- `g⁻¹ J = J gᵀ` for `g = ι(c)`, from `gᵀ J g = J` and `J J = 1`.
  have h₁ : (matrix c)ᵀ * form = form * matrix c⁻¹ := by
    calc (matrix c)ᵀ * form = (matrix c)ᵀ * form * (matrix c * matrix c⁻¹) := by
          rw [matrix_mul_matrix_inv, Matrix.mul_one]
      _ = form * matrix c⁻¹ := by
          rw [← Matrix.mul_assoc, transpose_matrix_mul_form_mul_matrix]
  have h₂ : matrix c⁻¹ * form = form * (matrix c)ᵀ := by
    calc matrix c⁻¹ * form = form * (form * matrix c⁻¹) * form := by
          rw [← Matrix.mul_assoc, form_mul_form, Matrix.one_mul]
      _ = form * (matrix c)ᵀ := by
          rw [← h₁, Matrix.mul_assoc, Matrix.mul_assoc, form_mul_form, Matrix.mul_one]
  rw [matrix_mul, matrix_mul, Matrix.mul_assoc, h₂]
  simp only [Matrix.mul_assoc]

/-- One direction of `TauCeti.EvenSubset.diag_matrix_mul_form_eq_zero_iff_of_isConj`: over `𝔽₂`
a congruence of a symmetric matrix of zero diagonal has zero diagonal. -/
private theorem diag_matrix_conj_mul_form_eq_zero {σ : Perm (Fin 6)} (hσ : σ ^ 2 = 1)
    (h : (matrix σ * form).diag = 0) (c : Perm (Fin 6)) :
    (matrix (c * σ * c⁻¹) * form).diag = 0 := by
  have hsymm := transpose_matrix_mul_form_of_sq_eq_one hσ
  have halt : IsAltMod ⊥ (matrix σ * form) := by
    refine IsAltMod.of_mem (fun i ↦ ?_) fun i j ↦ ?_
    · rw [Ideal.mem_bot]
      exact congrFun h i
    · rw [Ideal.mem_bot, ← transpose_apply (matrix σ * form) j i, hsymm]
      exact CharTwo.add_self_eq_zero _
  have hc := halt.transpose_mul_mul (matrix c)ᵀ
  rw [transpose_transpose, ← matrix_conj_mul_form] at hc
  exact funext fun i ↦ Ideal.mem_bot.mp (hc.diag_mem i)

/-- For involutions, whether `ι(σ) J` has zero diagonal is a class function on `S₆`. This fails
for general elements: `(123)(456)` and `(145)(236)` are conjugate, but only the first gives a
nonzero diagonal. -/
theorem diag_matrix_mul_form_eq_zero_iff_of_isConj {σ τ : Perm (Fin 6)} (hσ : σ ^ 2 = 1)
    (h : IsConj σ τ) : (matrix σ * form).diag = 0 ↔ (matrix τ * form).diag = 0 := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  refine ⟨fun h ↦ diag_matrix_conj_mul_form_eq_zero hσ h c, fun h ↦ ?_⟩
  have hσ' : (c * σ * c⁻¹) ^ 2 = 1 := by rw [conj_pow, hσ, mul_one, mul_inv_cancel]
  simpa [mul_assoc] using diag_matrix_conj_mul_form_eq_zero hσ' h c⁻¹

/-- A transposition `σ` has `ι(σ) J` of nonzero diagonal. -/
theorem diag_matrix_mul_form_ne_zero_of_isSwap {σ : Perm (Fin 6)} (h : σ.IsSwap) :
    (matrix σ * form).diag ≠ 0 := by
  rw [Ne, ← diag_matrix_mul_form_eq_zero_iff_of_isConj (by decide +kernel)
    (isConj_swap_zero_one h), matrix_swap_zero_one, form_def]
  decide +kernel

/-- A double transposition `σ` has `ι(σ) J` of nonzero diagonal. -/
theorem diag_matrix_mul_form_ne_zero_of_cycleType_eq_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2}) : (matrix σ * form).diag ≠ 0 := by
  rw [Ne, ← diag_matrix_mul_form_eq_zero_iff_of_isConj (by decide +kernel)
    (isConj_swap_zero_one_mul_swap_two_three h), matrix_swap_zero_one_mul_swap_two_three, form_def]
  decide +kernel

/-- A triple transposition `σ` has `ι(σ) J` of zero diagonal. -/
theorem diag_matrix_mul_form_eq_zero_of_cycleType_eq_two_two_two {σ : Perm (Fin 6)}
    (h : σ.cycleType = {2, 2, 2}) : (matrix σ * form).diag = 0 := by
  rw [← diag_matrix_mul_form_eq_zero_iff_of_isConj (by decide +kernel)
    (isConj_swap_zero_one_mul_swap_two_four_mul_swap_three_five h),
    matrix_swap_zero_one_mul_swap_two_four_mul_swap_three_five, form_def]
  decide +kernel

/-- **The diagonal test for involutions of `S₆`.** For an involution `σ`, the matrix `ι(σ) J`
has a nonzero diagonal entry exactly when `σ` is a transposition or a double transposition. -/
theorem diag_matrix_mul_form_ne_zero_iff {σ : Perm (Fin 6)} (hσ : σ ^ 2 = 1) :
    (matrix σ * form).diag ≠ 0 ↔ σ.IsSwap ∨ σ.cycleType = {2, 2} := by
  rw [isSwap_iff_cycleType]
  rcases cycleType_eq_of_sq_eq_one hσ with h | h | h | h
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
  rcases cycleType_eq_of_sq_eq_one hσ with h | h | h | h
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
    obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_swap_zero_one_mul_swap_two_three h)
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
  rcases cycleType_eq_of_sq_eq_one hσ with h | h | h | h
  · rw [cycleType_eq_zero.mp h, matrix_one, sub_self, rank_zero, cycleType_one]
    decide
  · rw [rank_matrix_sub_one_of_isSwap (isSwap_iff_cycleType.mpr h), h]
    decide
  · rw [rank_matrix_sub_one_of_cycleType_eq_two_two h, h]
    decide
  · rw [rank_matrix_sub_one_of_cycleType_eq_two_two_two h, h]
    decide

end TauCeti.EvenSubset
