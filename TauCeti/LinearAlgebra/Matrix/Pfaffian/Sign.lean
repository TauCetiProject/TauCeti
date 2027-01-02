/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Determinant
import TauCeti.LinearAlgebra.Vandermonde

/-!
# The Pfaffian of a matrix of signs

For an even number of points `x 0, …, x (n - 1)` of a linearly ordered commutative ring, the
Pfaffian of the skew matrix `[sign (x j - x i)]` is the product `∏_{i < j} sign (x j - x i)`, that
is, the sign of the Vandermonde determinant of `x`. Hence the absolute value of a Vandermonde
determinant, the interaction of the orthogonal (`β = 1`) ensembles of random matrix theory, is the
product of a determinant and a Pfaffian.

## Main results

* `Matrix.pfaffian_eq_one_of_forall_lt`: a matrix of even size with ones above the diagonal has
  Pfaffian `1`.
* `Matrix.pfaffian_of_sign_sub`: the Pfaffian of `[sign (x j - x i)]`.
* `Matrix.pfaffian_of_sign_sub_cons`: the same for an odd number of points completed by a point
  above them.
* `Matrix.det_vandermonde_mul_pfaffian_of_sign_sub`: for an even number of points, the product of
  the Vandermonde determinant and the Pfaffian is the absolute value of that determinant.
* `Matrix.pfaffian_of_sign_sub_swap_div_two`: the Pfaffian of `[sign (x i - x j) / 2]`.

## References

* N. G. de Bruijn, *On some multiple integrals involving determinants*, J. Indian Math. Soc. 19
  (1955), 133–151.
-/

public section

open Finset

namespace Matrix

/-- If all the entries above the diagonal of a matrix of even size are `1`, its Pfaffian is `1`. -/
theorem pfaffian_eq_one_of_forall_lt {R : Type*} [CommRing R] {n : ℕ} (hn : Even n)
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, i < j → A i j = 1) : A.pfaffian = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp at hn
  | more n ih _ =>
    have hn' : Even n := by simpa [Nat.even_add] using hn
    have hminor (j : Fin (n + 1)) :
        (A.submatrix (fun i ↦ (j.succAbove i).succ) fun i ↦ (j.succAbove i).succ).pfaffian = 1 :=
      ih hn' _ fun i k hik ↦ hA _ _ (Fin.succ_lt_succ_iff.2 (j.strictMono_succAbove hik))
    rw [pfaffian_succ_row]
    simp_rw [hminor, hA 0 _ (Fin.succ_pos _), mul_one]
    rw [Fin.sum_univ_eq_sum_range fun j ↦ (-1 : R) ^ j, neg_one_geom_sum]
    simp [Nat.even_add_one, hn']

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- **The Pfaffian of the matrix of signs** `[sign (x j - x i)]` for an even number of points is the
sign of their Vandermonde determinant, that is `∏_{i < j} sign (x j - x i)`. -/
theorem pfaffian_of_sign_sub (hn : Even n) (x : Fin n → R) :
    (of fun i j ↦ (SignType.sign (x j - x i) : R)).pfaffian =
      SignType.sign (vandermonde x).det := by
  have hskew (i j : Fin n) : (SignType.sign (x i - x j) : R) = -SignType.sign (x j - x i) := by
    rw [← neg_sub, Left.sign_neg, SignType.coe_neg]
  by_cases hx : Function.Injective x
  · -- Sort the points: both sides change by the sign of the sorting permutation.
    let σ := Tuple.sort x
    have hmono : StrictMono (x ∘ σ) :=
      (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
    have h1 : ((σ.sign : ℤ) : R) * (of fun i j ↦ (SignType.sign (x j - x i) : R)).pfaffian = 1 := by
      rw [← pfaffian_submatrix_perm (of fun i j ↦ (SignType.sign (x j - x i) : R)) σ
        fun i j _ ↦ hskew i j]
      refine pfaffian_eq_one_of_forall_lt hn _ fun i j hij ↦ ?_
      have h : SignType.sign (x (σ j) - x (σ i)) = 1 := sign_pos (sub_pos.2 (hmono hij))
      simp [h]
    have h2 : ((σ.sign : ℤ) : R) * SignType.sign (vandermonde x).det = 1 := by
      have hpos : 0 < (vandermonde (x ∘ σ)).det := by
        rw [det_vandermonde]
        exact prod_pos fun i _ ↦ prod_pos fun j hj ↦ sub_pos.2 (hmono (mem_Ioi.1 hj))
      have h := sign_pos hpos
      rw [TauCeti.det_vandermonde_comp_perm] at h
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · simp only [hs, Units.val_one, Int.cast_one, one_mul] at h ⊢
        rw [h, SignType.coe_one]
      · simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          Left.sign_neg] at h ⊢
        rw [← SignType.coe_neg, h, SignType.coe_one]
    have hu : IsUnit ((σ.sign : ℤ) : R) := IsUnit.of_mul_eq_one _ h1
    exact hu.mul_left_cancel (h1.trans h2.symm)
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hx
    have hdet : (of fun i j ↦ (SignType.sign (x j - x i) : R)).det = 0 :=
      det_zero_of_row_eq hne (by ext k; simp [hij])
    have hV : (vandermonde x).det = 0 := det_zero_of_row_eq hne (by ext k; simp [hij])
    rw [hV, sign_zero, SignType.coe_zero]
    rw [← pfaffian_sq _ (by ext k l; simpa using hskew k l) (by simp)] at hdet
    exact pow_eq_zero_iff two_ne_zero |>.1 hdet

/-- **The Pfaffian of the matrix of signs for an odd number of points.** Completed by a point `z`
above all of them, an odd number of points `x` have a matrix of signs of even size, whose Pfaffian
is the negative of the sign of the Vandermonde determinant of `x`. -/
theorem pfaffian_of_sign_sub_cons (hn : Odd n) {x : Fin n → R} {z : R} (hz : ∀ i, x i < z) :
    (of fun i j ↦ (SignType.sign ((Fin.cons z x : Fin (n + 1) → R) j -
      (Fin.cons z x : Fin (n + 1) → R) i) : R)).pfaffian = -SignType.sign (vandermonde x).det := by
  have hdet : (vandermonde (Fin.cons z x : Fin (n + 1) → R)).det =
      (∏ i, (x i - z)) * (vandermonde x).det := by
    rw [det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero, det_vandermonde]
    simp [Fin.prod_Ioi_succ]
  have hneg : SignType.sign (∏ i, (x i - z)) = -1 := by
    have h : ∏ i, (x i - z) = -∏ i, (z - x i) := by
      rw [← Finset.prod_congr rfl fun i _ ↦ neg_sub z (x i), Finset.prod_neg, card_univ,
        Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
    rw [h, sign_neg (neg_neg_of_pos (prod_pos fun i _ ↦ sub_pos.2 (hz i)))]
  rw [pfaffian_of_sign_sub hn.add_one, hdet, sign_mul, hneg, neg_one_mul, SignType.coe_neg]

/-- For an even number of points, `|∏_{i < j} (x j - x i)|` is the product of the Vandermonde
determinant and the Pfaffian of the matrix `[sign (x j - x i)]`. -/
theorem det_vandermonde_mul_pfaffian_of_sign_sub (hn : Even n) (x : Fin n → R) :
    (vandermonde x).det * (of fun i j ↦ (SignType.sign (x j - x i) : R)).pfaffian =
      |(vandermonde x).det| := by
  rw [pfaffian_of_sign_sub hn, self_mul_sign]

/-- The Pfaffian of the matrix `[sign (x i - x j) / 2]` of `n` points is `(-1 / 2) ^ (n / 2)` times
the Pfaffian of `[sign (x j - x i)]`. -/
theorem pfaffian_of_sign_sub_swap_div_two {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (x : ι → K) :
    (of fun i j ↦ (SignType.sign (x i - x j) : K) / 2).pfaffian = (-1 / 2) ^ (Fintype.card ι / 2) *
      (of fun i j ↦ (SignType.sign (x j - x i) : K)).pfaffian := by
  have h : (of fun i j ↦ (SignType.sign (x i - x j) : K) / 2) =
      (-1 / 2 : K) • of fun i j ↦ (SignType.sign (x j - x i) : K) := by
    ext i j
    rw [Matrix.smul_apply, of_apply, of_apply, ← neg_sub, Left.sign_neg, SignType.coe_neg,
      smul_eq_mul]
    ring
  rw [h, pfaffian_smul]

end Matrix
