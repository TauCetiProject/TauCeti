/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.LinearAlgebra.CoordTensor.BorderRank

/-!
# Three-party tensors given by arrays

A three-party coordinate tensor is an array `T : Fin a → Fin b → Fin c → F`: the tensor
`ofArray3 F a b c T` has dimensions `a`, `b`, `c` and coordinate `T i j k` at `(i, j, k)`. This
is how bilinear maps are written as tensors (the coefficient of `x_i y_j` in the `k`-th output),
and it lets the three factor matrices of a decomposition be named separately: a decomposition with
`r` terms is a triple of matrices `A`, `B`, `C` with `r` columns and
`T i j k = ∑ l, A i l * B j l * C k l`. For a `2 × 2 × 2` array with two terms, eliminating
either term gives a determinant identity relating the two output slices.

In this form the parties are easy to permute. Rotating the parties, `(i, j, k) ↦ (j, k, i)`, and
exchanging the first two, `(i, j, k) ↦ (j, i, k)`, permute the factor matrices, so they keep the
decompositions and the tensor rank. Reading the indices of each party through maps gives a
restriction, and relabelling them by bijections gives an equivalent tensor. The direct sum places
the two arrays in disjoint blocks and vanishes on mixed triples. The Kronecker product multiplies
their coordinates, its indices read as pairs by `Fin.divNat` and `Fin.modNat`.

Over a commutative semiring, a degree-`h` approximation of `T` amounts to an exact decomposition
of a polynomial array with coefficient `T` at degree `h` and zero coefficients below it.
Rotating the parties or exchanging the first two preserves both conditions and the number
of terms.

For border rank, choosing rows at one party and pairs of indices at the other two lets us
test for an identity submatrix directly in the array.

## Main definitions

* `TauCeti.CoordTensor.ofArray3`: the three-party tensor with a given array of coordinates.

## Main results

* `TauCeti.CoordTensor.hasDecomposition_ofArray3_iff`: a decomposition of `ofArray3 F a b c T`
  with `r` terms is a triple of factor matrices with `r` columns.
* `TauCeti.CoordTensor.slice_det_identity_of_two_term_decomposition`: the determinant identity
  for two terms, written without subtraction over a commutative semiring.
* `TauCeti.CoordTensor.hasDecomposition_ofArray3_equiv_iff`: the factors may use arbitrary
  index types equivalent to the three coordinate ranges and any finite type of terms.
* `TauCeti.CoordTensor.tensorRank_ofArray3_rotate`, `TauCeti.CoordTensor.tensorRank_ofArray3_swap`:
  rotating the parties and exchanging the first two keep the tensor rank.
* `TauCeti.CoordTensor.hasBorderDecomposition_ofArray3_iff`,
  `TauCeti.CoordTensor.hasBorderDecomposition_ofArray3_rotate_iff`,
  `TauCeti.CoordTensor.hasBorderDecomposition_ofArray3_swap_iff`: the polynomial array
  criterion and invariance under party permutations at fixed degree and number of terms.
* `TauCeti.CoordTensor.ofArray3_restrictLE_ofArray3`: reading the indices through maps gives a
  restriction.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_ofArray3`,
  `TauCeti.CoordTensor.tensorRank_ofArray3_equiv`: relabelling the indices by bijections gives an
  equivalent tensor, of the same tensor rank.
* `TauCeti.CoordTensor.ofArray3_add_ofArray3`: the direct sum of two arrays.
* `TauCeti.CoordTensor.ofArray3_mul_ofArray3`: the Kronecker product of two arrays.
* `TauCeti.CoordTensor.card_le_borderRank_ofArray3_of_eq_ite`: an identity submatrix of a
  flattening bounds the border rank from below over a nontrivial commutative semiring.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5 (2013),
  §4–§5.
  See Definition 6.1 for approximate decompositions and Theorem 6.6 for the use of rotation
  in Bini's theorem.
* D. Bini, *Relations between exact and approximate bilinear algorithms. Applications*,
  Calcolo 17 (1980), 87–97.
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

/-- Applying `f` to the coordinates of the tensor of an array applies it to the array. -/
@[simp]
theorem map_ofArray3 {G : Type*} (T : Fin a → Fin b → Fin c → F) (f : F → G) :
    (ofArray3 F a b c T).map f = ofArray3 G a b c fun i j k => f (T i j k) :=
  rfl

/-- The direct sum of two arrays reads the indices through `finSumFinEquiv`. It agrees with
each array on its own block and is zero on mixed triples. -/
theorem ofArray3_add_ofArray3 [AddZeroClass F] (T : Fin a → Fin b → Fin c → F)
    (T' : Fin a' → Fin b' → Fin c' → F) :
    ofArray3 F a b c T + ofArray3 F a' b' c' T' =
      ofArray3 F (a + a') (b + b') (c + c') fun i j k =>
        match finSumFinEquiv.symm i, finSumFinEquiv.symm j, finSumFinEquiv.symm k with
        | .inl x, .inl y, .inl z => T x y z
        | .inr x, .inr y, .inr z => T' x y z
        | _, _, _ => 0 := by
  refine ext (funext fun p => by fin_cases p <;> simp) fun x => ?_
  have h3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
    simp [Fin.forall_fin_succ]
  obtain ⟨i, hi⟩ := (finSumFinEquiv (m := a) (n := a')).surjective (x 0)
  obtain ⟨j, hj⟩ := (finSumFinEquiv (m := b) (n := b')).surjective (x 1)
  obtain ⟨k, hk⟩ := (finSumFinEquiv (m := c) (n := c')).surjective (x 2)
  simp only [coeff_add, coeff_ofArray3, h3, ← hi, ← hj, ← hk]
  cases i <;> cases j <;> cases k <;> simp [Nat.not_le_of_lt (Fin.isLt _)]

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

/-- Write `Sₖ i j = T i j k` for the output slices of a `2 × 2 × 2` array. In a two-term
decomposition over a commutative ring, `C 0 l • S₁ - C 1 l • S₀` has determinant zero,
since term `l` cancels and the other term is a scaled outer product. The expanded identity
holds over any commutative semiring. -/
theorem slice_det_identity_of_two_term_decomposition {T : Fin 2 → Fin 2 → Fin 2 → F}
    {A B C : Matrix (Fin 2) (Fin 2) F}
    (h : ∀ i j k, T i j k = ∑ t, A i t * B j t * C k t) (l : Fin 2) :
    C 0 l ^ 2 * (T 0 1 1 * T 1 0 1) + C 1 l ^ 2 * (T 0 1 0 * T 1 0 0) +
        C 0 l * C 1 l * (T 0 0 1 * T 1 1 0 + T 0 0 0 * T 1 1 1) =
      C 0 l ^ 2 * (T 0 0 1 * T 1 1 1) + C 1 l ^ 2 * (T 0 0 0 * T 1 1 0) +
        C 0 l * C 1 l * (T 0 1 1 * T 1 0 0 + T 0 1 0 * T 1 0 1) := by
  fin_cases l <;> simp only [h, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one] <;> ring

/-- A decomposition of a relabelled array with `Fintype.card κ` terms is equivalent to
three factors on the original index types, with terms indexed by `κ`. -/
theorem hasDecomposition_ofArray3_equiv_iff {α β γ : Type*} (κ : Type*) [Fintype κ]
    (e₀ : α ≃ Fin a) (e₁ : β ≃ Fin b) (e₂ : γ ≃ Fin c) (T : α → β → γ → F) :
    (ofArray3 F a b c fun i j k => T (e₀.symm i) (e₁.symm j) (e₂.symm k)).HasDecomposition
        (Fintype.card κ) ↔
      ∃ (A : α → κ → F) (B : β → κ → F) (D : γ → κ → F),
        ∀ x y z, ∑ t, A x t * B y t * D z t = T x y z := by
  rw [hasDecomposition_ofArray3_iff]
  let e := Fintype.equivFin κ
  constructor
  · rintro ⟨A, B, D, h⟩
    refine ⟨fun x t => A (e₀ x) (e t), fun y t => B (e₁ y) (e t),
      fun z t => D (e₂ z) (e t), fun x y z => ?_⟩
    rw [Equiv.sum_comp e (fun t => A _ t * B _ t * D _ t), ← h]
    simp only [Equiv.symm_apply_apply]
  · rintro ⟨A, B, D, h⟩
    refine ⟨Matrix.of fun i t => A (e₀.symm i) (e.symm t),
      Matrix.of fun j t => B (e₁.symm j) (e.symm t),
      Matrix.of fun p t => D (e₂.symm p) (e.symm t), fun i j p => ?_⟩
    simp only [Matrix.of_apply]
    rw [Equiv.sum_comp e.symm (fun t => A _ t * B _ t * D _ t), h]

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

open Polynomial in
/-- A three-party array admits a degree-`h` approximation with `r` terms if and only if some
polynomial array with an exact `r`-term decomposition has the given array as its coefficient
at degree `h` and vanishing lower coefficients. -/
theorem hasBorderDecomposition_ofArray3_iff {T : Fin a → Fin b → Fin c → F} {h r : ℕ} :
    (ofArray3 F a b c T).HasBorderDecomposition h r ↔
      ∃ P : Fin a → Fin b → Fin c → F[X], (ofArray3 F[X] a b c P).HasDecomposition r ∧
        ∀ i j k, (P i j k).coeff h = T i j k ∧ ∀ d < h, (P i j k).coeff d = 0 := by
  -- Evaluate both arrays on the same triples. Write 2 as a successor so that
  -- `Fin.cons_succ` also evaluates the last component of each dependent tuple.
  simp only [hasBorderDecomposition_iff, hasDecomposition_iff, funext_iff, coeff_ofArray3]
  simp only [dim_ofArray3, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    ← Fin.succ_one_eq_two, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  constructor
  · rintro ⟨A, hA⟩
    -- Take the polynomial array given by the sum of products of the same factors.
    exact ⟨_, ⟨A, fun _ _ _ => rfl⟩, hA⟩
  · rintro ⟨P, ⟨A, hA⟩, hP⟩
    exact ⟨A, fun i j k => by simpa only [hA] using hP i j k⟩

/-- Rotating the parties of an array preserves approximate decompositions of each degree
and term count. -/
theorem hasBorderDecomposition_ofArray3_rotate_iff {T : Fin a → Fin b → Fin c → F} {h r : ℕ} :
    (ofArray3 F b c a fun j k i => T i j k).HasBorderDecomposition h r ↔
      (ofArray3 F a b c T).HasBorderDecomposition h r := by
  simp only [hasBorderDecomposition_ofArray3_iff]
  constructor
  · rintro ⟨P, hP, hc⟩
    exact ⟨fun i j k => P j k i, hasDecomposition_ofArray3_rotate_iff.mp hP,
      fun i j k => hc j k i⟩
  · rintro ⟨P, hP, hc⟩
    exact ⟨fun j k i => P i j k, hasDecomposition_ofArray3_rotate_iff.mpr hP,
      fun j k i => hc i j k⟩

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

/-- Exchanging the first two parties of an array preserves approximate decompositions of
each degree and term count. -/
theorem hasBorderDecomposition_ofArray3_swap_iff {T : Fin a → Fin b → Fin c → F} {h r : ℕ} :
    (ofArray3 F b a c fun j i k => T i j k).HasBorderDecomposition h r ↔
      (ofArray3 F a b c T).HasBorderDecomposition h r := by
  simp only [hasBorderDecomposition_ofArray3_iff]
  -- `piComm` sends the polynomial witness `P` to `fun i j k => P j i k`.
  refine (Equiv.piComm fun _ _ => _).exists_congr fun P => ?_
  exact and_congr hasDecomposition_ofArray3_swap_iff forall_comm

/-- Rotating the parties of an array, `(i, j, k) ↦ (j, k, i)`, keeps its tensor rank. -/
theorem tensorRank_ofArray3_rotate (T : Fin a → Fin b → Fin c → F) :
    (ofArray3 F b c a fun j k i => T i j k).tensorRank = (ofArray3 F a b c T).tensorRank := by
  simp only [tensorRank_def, hasDecomposition_ofArray3_rotate_iff]

/-- Exchanging the first two parties of an array, `(i, j, k) ↦ (j, i, k)`, keeps its tensor
rank. -/
theorem tensorRank_ofArray3_swap (T : Fin a → Fin b → Fin c → F) :
    (ofArray3 F b a c fun j i k => T i j k).tensorRank = (ofArray3 F a b c T).tensorRank := by
  simp only [tensorRank_def, hasDecomposition_ofArray3_swap_iff]

/-- Reading the coordinates of an array through maps of the indices of the three parties gives a
restriction of it: if `T' i j k = T (f₀ i) (f₁ j) (f₂ k)`, then `ofArray3 F a' b' c' T'` is a
restriction of `ofArray3 F a b c T`. -/
theorem ofArray3_restrictLE_ofArray3 {T : Fin a → Fin b → Fin c → F}
    {T' : Fin a' → Fin b' → Fin c' → F} (f₀ : Fin a' → Fin a) (f₁ : Fin b' → Fin b)
    (f₂ : Fin c' → Fin c) (h : ∀ i j k, T' i j k = T (f₀ i) (f₁ j) (f₂ k)) :
    (ofArray3 F a' b' c' T').restrictLE (ofArray3 F a b c T) :=
  -- As in `hasDecomposition_ofArray3_iff`, the dependent family `Fin.cons f₀ (…)` is `f₀`, `f₁`,
  -- `f₂` at `0`, `1`, `2` by unfolding `Fin.cons`, so `h` gives the coordinate equation.
  restrictLE_of_coeff_eq
    (Fin.cons f₀ (Fin.cons f₁ (Fin.cons f₂ finZeroElim)) :
      ∀ p : Fin 3, Fin (![a', b', c'] p) → Fin (![a, b, c] p))
    fun x => h (x 0) (x 1) (x 2)

/-- Relabelling the indices of the three parties of an array by bijections gives an equivalent
tensor: if `T' i j k = T (e₀ i) (e₁ j) (e₂ k)`, then `ofArray3 F a' b' c' T'` and
`ofArray3 F a b c T` are restrictions of each other. -/
theorem antisymmRel_restrictLE_ofArray3 {T : Fin a → Fin b → Fin c → F}
    {T' : Fin a' → Fin b' → Fin c' → F} (e₀ : Fin a' ≃ Fin a) (e₁ : Fin b' ≃ Fin b)
    (e₂ : Fin c' ≃ Fin c) (h : ∀ i j k, T' i j k = T (e₀ i) (e₁ j) (e₂ k)) :
    AntisymmRel restrictLE (ofArray3 F a' b' c' T') (ofArray3 F a b c T) :=
  ⟨ofArray3_restrictLE_ofArray3 e₀ e₁ e₂ h,
    ofArray3_restrictLE_ofArray3 e₀.symm e₁.symm e₂.symm fun i j k => by simp [h]⟩

/-- Relabelling the indices of the three parties of an array by bijections keeps its tensor
rank. -/
theorem tensorRank_ofArray3_equiv (T : Fin a → Fin b → Fin c → F) (e₀ : Fin a' ≃ Fin a)
    (e₁ : Fin b' ≃ Fin b) (e₂ : Fin c' ≃ Fin c) :
    (ofArray3 F a' b' c' fun i j k => T (e₀ i) (e₁ j) (e₂ k)).tensorRank =
      (ofArray3 F a b c T).tensorRank :=
  tensorRank_eq_of_antisymmRel (antisymmRel_restrictLE_ofArray3 e₀ e₁ e₂ fun _ _ _ => rfl)

end CommSemiring

/-- An identity submatrix in the flattening at party `p` gives a lower bound on the border
rank of an array over a nontrivial commutative semiring. Row `i` supplies the index at `p`,
column `j` the other two indices. -/
theorem card_le_borderRank_ofArray3_of_eq_ite [CommSemiring F] [Nontrivial F]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Fin a → Fin b → Fin c → F) (p : Fin 3)
    (x : κ → Fin a) (y : κ → Fin b) (z : κ → Fin c)
    (h : ∀ i j, T (if p = 0 then x i else x j) (if p = 1 then y i else y j)
      (if p = 2 then z i else z j) = if i = j then 1 else 0) :
    Fintype.card κ ≤ (ofArray3 F a b c T).borderRank := by
  -- As in hasDecomposition_ofArray3_iff, the dependent tuple reduces at 0, 1 and 2
  -- to the three supplied indices.
  let u (i : κ) : ∀ q, Fin ((ofArray3 F a b c T).dim q) :=
    Fin.cons (x i) (Fin.cons (y i) (Fin.cons (z i) finZeroElim))
  have hu : (Matrix.of fun i j => (ofArray3 F a b c T).coeff
      fun q => if p = q then u i q else u j q) = 1 := by
    ext i j
    rw [Matrix.of_apply, coeff_ofArray3, Matrix.one_apply]
    exact h i j
  apply card_le_borderRank_of_detp_ne _ (p = ·) u (a := 1) (b := -1)
  rw [hu, Matrix.detp_one_one, Matrix.detp_neg_one_one]
  exact one_ne_zero

end CoordTensor

end TauCeti
