/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.LinearAlgebra.CoordTensor.Basic

/-!
# Three-party tensors given by arrays

A three-party coordinate tensor is an array `T : Fin a → Fin b → Fin c → F`: the tensor
`ofArray3 F a b c T` has dimensions `a`, `b`, `c` and coordinate `T i j k` at `(i, j, k)`. This
is how bilinear maps are written as tensors (the coefficient of `x_i y_j` in the `k`-th output),
and it lets the three factor matrices of a decomposition be named separately: a decomposition with
`r` terms is a triple of matrices `A`, `B`, `C` with `r` columns and
`T i j k = ∑ l, A i l * B j l * C k l`.

In this form the parties are easy to permute. Rotating the parties, `(i, j, k) ↦ (j, k, i)`, and
exchanging the first two, `(i, j, k) ↦ (j, i, k)`, permute the factor matrices, so they keep the
decompositions and the tensor rank. Relabelling the indices of each party by bijections gives an
equivalent tensor for restriction, and the Kronecker product of two arrays is the array of products
of their coordinates, its indices read as pairs by `Fin.divNat` and `Fin.modNat`.

## Main definitions

* `TauCeti.CoordTensor.ofArray3`: the three-party tensor with a given array of coordinates.

## Main results

* `TauCeti.CoordTensor.hasDecomposition_ofArray3_iff`: a decomposition of `ofArray3 F a b c T`
  with `r` terms is a triple of factor matrices with `r` columns.
* `TauCeti.CoordTensor.tensorRank_ofArray3_rotate`, `TauCeti.CoordTensor.tensorRank_ofArray3_swap`:
  rotating the parties and exchanging the first two keep the tensor rank.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_ofArray3`,
  `TauCeti.CoordTensor.tensorRank_ofArray3_equiv`: relabelling the indices by bijections gives an
  equivalent tensor, of the same tensor rank.
* `TauCeti.CoordTensor.ofArray3_mul_ofArray3`: the Kronecker product of two arrays.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5 (2013),
  §4–§5.
-/

public section

namespace TauCeti

namespace CoordTensor

variable {F : Type*} {a b c a' b' c' : ℕ}

/-- The three-party tensor with dimensions `a`, `b`, `c` and coordinate `T i j k` at the index
`(i, j, k)`. The body is exposed: an index of the tensor at the party `0` is an element of
`Fin a`, and so on, which statements about the coordinates use. -/
@[expose]
def ofArray3 (F : Type*) (a b c : ℕ) (T : Fin a → Fin b → Fin c → F) : CoordTensor F (Fin 3) where
  dim := ![a, b, c]
  coeff x := T (x 0) (x 1) (x 2)

@[simp]
theorem dim_ofArray3 (T : Fin a → Fin b → Fin c → F) : (ofArray3 F a b c T).dim = ![a, b, c] :=
  rfl

@[simp]
theorem coeff_ofArray3 (T : Fin a → Fin b → Fin c → F)
    (x : ∀ p, Fin ((ofArray3 F a b c T).dim p)) :
    (ofArray3 F a b c T).coeff x = T (x 0) (x 1) (x 2) :=
  rfl

/-- The Kronecker product of two arrays is the array of the products of their coordinates, an
index of `Fin (a * a')` being read as the pair `(i.divNat, i.modNat)`. -/
theorem ofArray3_mul_ofArray3 [Mul F] (T : Fin a → Fin b → Fin c → F)
    (T' : Fin a' → Fin b' → Fin c' → F) :
    ofArray3 F a b c T * ofArray3 F a' b' c' T' =
      ofArray3 F (a * a') (b * b') (c * c') fun i j k =>
        T i.divNat j.divNat k.divNat * T' i.modNat j.modNat k.modNat :=
  ext (funext fun p => by fin_cases p <;> rfl) fun x => by
    simp only [coeff_mul, coeff_ofArray3]
    -- `ext` reads the index of the right side through `Fin.cast`, which keeps the value.
    rfl

section CommSemiring

variable [CommSemiring F]

/-- A decomposition of `ofArray3 F a b c T` with `r` terms is a triple of factor matrices `A`, `B`,
`C` with `r` columns such that `T i j k = ∑ l, A i l * B j l * C k l`. -/
theorem hasDecomposition_ofArray3_iff {T : Fin a → Fin b → Fin c → F} {r : ℕ} :
    (ofArray3 F a b c T).HasDecomposition r ↔
      ∃ (A : Matrix (Fin a) (Fin r) F) (B : Matrix (Fin b) (Fin r) F)
        (C : Matrix (Fin c) (Fin r) F), ∀ i j k, T i j k = ∑ l, A i l * B j l * C k l := by
  -- The family `Fin.cons A (Fin.cons B (Fin.cons C finZeroElim))` is dependent, as the factor
  -- matrices have different numbers of rows, so `simp` cannot rewrite its values at `0`, `1`, `2`;
  -- they are `A`, `B`, `C` by unfolding `Fin.cons`, and the same holds for index tuples.
  rw [hasDecomposition_iff]
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A 0, A 1, A 2, fun i j k =>
      (congrFun hA (Fin.cons i (Fin.cons j (Fin.cons k finZeroElim)))).trans
        (Finset.sum_congr rfl fun _ _ => Fin.prod_univ_three _)⟩
  · rintro ⟨A, B, C, h⟩
    refine ⟨Fin.cons A (Fin.cons B (Fin.cons C finZeroElim)),
      funext fun x => (h (x 0) (x 1) (x 2)).trans ?_⟩
    simp only [Fin.prod_univ_three]
    rfl

/-- Rotating the parties of an array, `(i, j, k) ↦ (j, k, i)`, keeps its decompositions: the
factor matrices are rotated along. -/
theorem hasDecomposition_ofArray3_rotate_iff {T : Fin a → Fin b → Fin c → F} {r : ℕ} :
    (ofArray3 F b c a fun j k i => T i j k).HasDecomposition r ↔
      (ofArray3 F a b c T).HasDecomposition r := by
  simp only [hasDecomposition_ofArray3_iff]
  constructor
  · rintro ⟨B, C, A, h⟩
    exact ⟨A, B, C, fun i j k => by rw [h j k i]; simp only [mul_comm, mul_left_comm]⟩
  · rintro ⟨A, B, C, h⟩
    exact ⟨B, C, A, fun j k i => by rw [h i j k]; simp only [mul_comm, mul_left_comm]⟩

/-- Exchanging the first two parties of an array, `(i, j, k) ↦ (j, i, k)`, keeps its
decompositions: the first two factor matrices are exchanged. -/
theorem hasDecomposition_ofArray3_swap_iff {T : Fin a → Fin b → Fin c → F} {r : ℕ} :
    (ofArray3 F b a c fun j i k => T i j k).HasDecomposition r ↔
      (ofArray3 F a b c T).HasDecomposition r := by
  simp only [hasDecomposition_ofArray3_iff]
  constructor
  · rintro ⟨B, A, C, h⟩
    exact ⟨A, B, C, fun i j k => by rw [h j i k]; simp only [mul_comm]⟩
  · rintro ⟨A, B, C, h⟩
    exact ⟨B, A, C, fun j i k => by rw [h i j k]; simp only [mul_comm]⟩

/-- Rotating the parties of an array, `(i, j, k) ↦ (j, k, i)`, keeps its tensor rank. -/
theorem tensorRank_ofArray3_rotate (T : Fin a → Fin b → Fin c → F) :
    (ofArray3 F b c a fun j k i => T i j k).tensorRank = (ofArray3 F a b c T).tensorRank := by
  simp only [tensorRank_def, hasDecomposition_ofArray3_rotate_iff]

/-- Exchanging the first two parties of an array, `(i, j, k) ↦ (j, i, k)`, keeps its tensor
rank. -/
theorem tensorRank_ofArray3_swap (T : Fin a → Fin b → Fin c → F) :
    (ofArray3 F b a c fun j i k => T i j k).tensorRank = (ofArray3 F a b c T).tensorRank := by
  simp only [tensorRank_def, hasDecomposition_ofArray3_swap_iff]

/-- Relabelling the indices of the three parties of an array by bijections gives an equivalent
tensor: if `T' i j k = T (e₀ i) (e₁ j) (e₂ k)`, then `ofArray3 F a' b' c' T'` and
`ofArray3 F a b c T` are restrictions of each other. -/
theorem antisymmRel_restrictLE_ofArray3 {T : Fin a → Fin b → Fin c → F}
    {T' : Fin a' → Fin b' → Fin c' → F} (e₀ : Fin a' ≃ Fin a) (e₁ : Fin b' ≃ Fin b)
    (e₂ : Fin c' ≃ Fin c) (h : ∀ i j k, T' i j k = T (e₀ i) (e₁ j) (e₂ k)) :
    AntisymmRel restrictLE (ofArray3 F a' b' c' T') (ofArray3 F a b c T) :=
  -- As in `hasDecomposition_ofArray3_iff`, the dependent family `Fin.cons e₀ (…)` is `e₀`, `e₁`,
  -- `e₂` at `0`, `1`, `2` by unfolding `Fin.cons`, so `h` gives the coordinate equation.
  antisymmRel_restrictLE_of_coeff_eq
    (Fin.cons e₀ (Fin.cons e₁ (Fin.cons e₂ finZeroElim)) :
      ∀ p : Fin 3, Fin (![a', b', c'] p) ≃ Fin (![a, b, c] p))
    fun x => h (x 0) (x 1) (x 2)

/-- Relabelling the indices of the three parties of an array by bijections keeps its tensor
rank. -/
theorem tensorRank_ofArray3_equiv (T : Fin a → Fin b → Fin c → F) (e₀ : Fin a' ≃ Fin a)
    (e₁ : Fin b' ≃ Fin b) (e₂ : Fin c' ≃ Fin c) :
    (ofArray3 F a' b' c' fun i j k => T (e₀ i) (e₁ j) (e₂ k)).tensorRank =
      (ofArray3 F a b c T).tensorRank :=
  tensorRank_eq_of_antisymmRel (antisymmRel_restrictLE_ofArray3 e₀ e₁ e₂ fun _ _ _ => rfl)

end CommSemiring

end CoordTensor

end TauCeti
