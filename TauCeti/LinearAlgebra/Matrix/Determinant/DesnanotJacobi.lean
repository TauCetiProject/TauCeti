/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi

/-!
# Desnanot–Jacobi identity

The Desnanot–Jacobi identity (also known as Lewis Carroll's identity) expresses the product of the
determinant of an `(n + 2) × (n + 2)` matrix `A` and the minor obtained by deleting two rows
`i < i'` and two columns `j < j'` in terms of the four `(n + 1) × (n + 1)` minors formed by
deleting one row from `{i, i'}` and one column from `{j, j'}`:

`det A * det (A[Iᶜ, Jᶜ]) = det (A[iᶜ, jᶜ]) * det (A[i'ᶜ, j'ᶜ])`
`- det (A[iᶜ, j'ᶜ]) * det (A[i'ᶜ, jᶜ])`.

It holds over an arbitrary commutative ring `R`. We derive it from Jacobi's complementary minor
theorem (`Matrix.det_mul_det_submatrix_adjugate`) applied to `Iᶜ` and `Jᶜ`, expanding the
resulting `2 × 2` adjugate minor via `Matrix.adjugate_fin_succ_eq_det_submatrix`, cancelling one
factor of `det A` over the universal polynomial ring `MvPolynomial _ ℤ` using
`Matrix.det_mvPolynomialX_ne_zero`, and specializing back to `A`.

## Main results

* `Matrix.desnanot_jacobi`: the Desnanot–Jacobi identity over any commutative ring.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Section 0.8.4.
* D. M. Bressoud, *Proofs and Confirmations: The Story of the Alternating Sign Matrix Conjecture*,
  Cambridge University Press, 1999, Chapter 3.
-/

public section

open Finset

namespace Matrix

/-- The increasing enumeration of `({i, i'} : Finset (Fin (n + 2)))ᶜᶜ` composed with `Fin 2 ≃o
Fin (n + 2 - n)` for `i < i'` is `![i, i']`. -/
private theorem orderEmbOfFin_compl_compl_pair {n : ℕ} {i i' : Fin (n + 2)} (hi : i < i')
    (hIcc : #({i, i'} : Finset (Fin (n + 2)))ᶜᶜ = n + 2 - n) :
    ⇑(({i, i'} : Finset (Fin (n + 2)))ᶜᶜ.orderEmbOfFin hIcc) ∘
        ⇑(Fin.castOrderIso (show 2 = n + 2 - n by omega)) = ![i, i'] := by
  let e : Fin 2 ≃o Fin (n + 2 - n) := Fin.castOrderIso (by omega)
  have hf : StrictMono ![i, i'] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  refine ((Finset.orderEmbOfFin _ hIcc).strictMono.comp e.strictMono).eq_of_range_eq hf ?_
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, Finset.range_orderEmbOfFin]
  ext x
  simp [or_comm]

/-- The increasing enumeration of `({i, i'} : Finset (Fin (n + 2)))ᶜ` for `i < i'` is
`i'.succAbove ∘ (i.castPred _).succAbove`. -/
private theorem orderEmbOfFin_compl_pair {n : ℕ} {i i' : Fin (n + 2)} (hi : i < i')
    (hIc : #({i, i'} : Finset (Fin (n + 2)))ᶜ = n) :
    ⇑(({i, i'} : Finset (Fin (n + 2)))ᶜ.orderEmbOfFin hIc) =
      i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove := by
  set f : Fin n → Fin (n + 2) :=
    i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove
  have hf : StrictMono f := (Fin.strictMono_succAbove i').comp (Fin.strictMono_succAbove _)
  refine (Finset.orderEmbOfFin _ hIc).strictMono.eq_of_range_eq hf ?_
  rw [Finset.range_orderEmbOfFin]
  ext x
  simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or,
    Set.mem_range, Function.comp_apply, f]
  constructor
  · rintro ⟨hxi, hxi'⟩
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hxi'
    have hz : z ≠ i.castPred (Fin.ne_last_of_lt hi) := by
      rintro rfl
      apply hxi
      exact Fin.succAbove_of_castSucc_lt _ _ (by simpa using hi)
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hz
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨?_, Fin.succAbove_ne _ _⟩
    intro h
    have hi' : i'.succAbove (i.castPred (Fin.ne_last_of_lt hi)) = i :=
      Fin.succAbove_of_castSucc_lt i' _ (by simpa using hi)
    exact Fin.succAbove_ne _ y (Fin.succAbove_right_injective (h.trans hi'.symm))

/-- Sum of `Fin (n + 2)` entries of `{i, i'}ᶜ` plus `i + i'` equals the total sum. -/
private theorem sum_compl_pair_add {n : ℕ} {i i' : Fin (n + 2)} (hi : i < i') :
    ∑ x ∈ ({i, i'} : Finset (Fin (n + 2)))ᶜ, (x : ℕ) + ((i : ℕ) + (i' : ℕ)) =
      ∑ x : Fin (n + 2), (x : ℕ) := by
  have hdisj : Disjoint ({i, i'} : Finset (Fin (n + 2)))ᶜ {i, i'} := disjoint_compl_left
  have hunion : ({i, i'} : Finset (Fin (n + 2)))ᶜ ∪ {i, i'} = Finset.univ := by
    ext x; simp; tauto
  rw [← Finset.sum_pair hi.ne, ← Finset.sum_union hdisj, hunion]

/-- Sign comparison between `Iᶜ`, `Jᶜ` and `{i, i'}`, `{j, j'}`. -/
private theorem neg_one_pow_sum_compl_pair {R : Type*} [CommRing R] {n : ℕ}
    {i i' j j' : Fin (n + 2)} (hi : i < i') (hj : j < j') :
    (-1 : R) ^ (∑ x ∈ ({i, i'} : Finset (Fin (n + 2)))ᶜ, (x : ℕ) +
        ∑ y ∈ ({j, j'} : Finset (Fin (n + 2)))ᶜ, (y : ℕ)) =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') := by
  set a := ∑ x ∈ ({i, i'} : Finset (Fin (n + 2)))ᶜ, (x : ℕ) +
    ∑ y ∈ ({j, j'} : Finset (Fin (n + 2)))ᶜ, (y : ℕ)
  set b := (i : ℕ) + i' + j + j'
  have hsum : a + b = 2 * ∑ x : Fin (n + 2), (x : ℕ) := by
    have h1 := sum_compl_pair_add hi
    have h2 := sum_compl_pair_add hj
    dsimp only [a, b]
    omega
  have hprod : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
    rw [← pow_add, hsum, pow_mul, neg_one_sq, one_pow]
  have hsq : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ a = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) := by rw [hsq, mul_one]
    _ = ((-1 : R) ^ a * (-1 : R) ^ b) * (-1 : R) ^ b := by ring
    _ = (-1 : R) ^ b := by rw [hprod, one_mul]

/-- Expansion of the `2 × 2` adjugate minor on `{j, j'}` and `{i, i'}` in terms of
`(n + 1) × (n + 1)` minors of `A`. -/
private theorem det_submatrix_adjugate_pair {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) {i i' j j' : Fin (n + 2)}
    (hi : i < i') (hj : j < j')
    (hIcc : #({i, i'} : Finset (Fin (n + 2)))ᶜᶜ = n + 2 - n)
    (hJcc : #({j, j'} : Finset (Fin (n + 2)))ᶜᶜ = n + 2 - n) :
    ((adjugate A).submatrix (({j, j'} : Finset (Fin (n + 2)))ᶜᶜ.orderEmbOfFin hJcc)
        (({i, i'} : Finset (Fin (n + 2)))ᶜᶜ.orderEmbOfFin hIcc)).det =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') *
        ((A.submatrix i.succAbove j.succAbove).det *
            (A.submatrix i'.succAbove j'.succAbove).det -
          (A.submatrix i.succAbove j'.succAbove).det *
            (A.submatrix i'.succAbove j.succAbove).det) := by
  let e : Fin 2 ≃ Fin (n + 2 - n) := (Fin.castOrderIso (by omega)).toEquiv
  have hsub : ((adjugate A).submatrix
      (({j, j'} : Finset (Fin (n + 2)))ᶜᶜ.orderEmbOfFin hJcc)
      (({i, i'} : Finset (Fin (n + 2)))ᶜᶜ.orderEmbOfFin hIcc)).det =
      ((adjugate A).submatrix ![j, j'] ![i, i']).det := by
    rw [← det_submatrix_equiv_self e]
    congr 1
    ext a b
    simp only [submatrix_apply]
    have ha := congrFun (orderEmbOfFin_compl_compl_pair hj hJcc) a
    have hb := congrFun (orderEmbOfFin_compl_compl_pair hi hIcc) b
    exact congrArg₂ (adjugate A) ha hb
  rw [hsub, det_fin_two]
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    adjugate_fin_succ_eq_det_submatrix]
  have hs1 : (-1 : R) ^ ((i : ℕ) + j) * (-1) ^ ((i' : ℕ) + j') =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') := by rw [← pow_add]; congr 1; omega
  have hs2 : (-1 : R) ^ ((i' : ℕ) + j) * (-1) ^ ((i : ℕ) + j') =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') := by rw [← pow_add]; congr 1; omega
  linear_combination
    (A.submatrix i.succAbove j.succAbove).det *
      (A.submatrix i'.succAbove j'.succAbove).det * hs1 -
    (A.submatrix i.succAbove j'.succAbove).det *
      (A.submatrix i'.succAbove j.succAbove).det * hs2

/-- The Desnanot–Jacobi identity multiplied by `A.det`, proved directly from Jacobi's
complementary minor theorem without cancellation. -/
private theorem det_mul_desnanot_jacobi {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) {i i' j j' : Fin (n + 2)}
    (hi : i < i') (hj : j < j') :
    A.det * (A.det * (A.submatrix (i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
        (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det) =
      A.det * ((A.submatrix i.succAbove j.succAbove).det *
          (A.submatrix i'.succAbove j'.succAbove).det -
        (A.submatrix i.succAbove j'.succAbove).det *
          (A.submatrix i'.succAbove j.succAbove).det) := by
  have hIc : #({i, i'} : Finset (Fin (n + 2)))ᶜ = n := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hi.ne]; omega
  have hJc : #({j, j'} : Finset (Fin (n + 2)))ᶜ = n := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hj.ne]; omega
  have hIcc : #({i, i'} : Finset (Fin (n + 2)))ᶜᶜ = n + 2 - n := by
    rw [Finset.card_compl, Fintype.card_fin, hIc]
  have hJcc : #({j, j'} : Finset (Fin (n + 2)))ᶜᶜ = n + 2 - n := by
    rw [Finset.card_compl, Fintype.card_fin, hJc]
  have hjac := det_mul_det_submatrix_adjugate A hIc hJc
  have hcard : n + 2 - n = 2 := by omega
  have hL := det_submatrix_adjugate_pair A hi hj hIcc hJcc
  have hsign : (-1 : R) ^ (∑ x ∈ ({i, i'} : Finset (Fin (n + 2)))ᶜ, (x : ℕ) +
      ∑ y ∈ ({j, j'} : Finset (Fin (n + 2)))ᶜ, (y : ℕ)) =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') := neg_one_pow_sum_compl_pair hi hj
  have hR : (A.submatrix (({i, i'} : Finset (Fin (n + 2)))ᶜ.orderEmbOfFin hIc)
      (({j, j'} : Finset (Fin (n + 2)))ᶜ.orderEmbOfFin hJc)).det =
      (A.submatrix (i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
        (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det := by
    rw [orderEmbOfFin_compl_pair hi hIc, orderEmbOfFin_compl_pair hj hJc]
  set ε : R := (-1 : R) ^ ((i : ℕ) + i' + j + j')
  set D := (A.submatrix (i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
      (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det
  set M := (A.submatrix i.succAbove j.succAbove).det *
      (A.submatrix i'.succAbove j'.succAbove).det -
    (A.submatrix i.succAbove j'.succAbove).det * (A.submatrix i'.succAbove j.succAbove).det
  have hε : ε * ε = 1 := by
    dsimp only [ε]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpow : A.det ^ 2 = A.det ^ (n + 2 - n) := by rw [hcard]
  have hjac' : A.det * (ε * M) = ε * A.det ^ 2 * D := by
    rw [← hL, ← hsign, ← hR, hpow]
    exact hjac
  calc
    A.det * (A.det * D) = (ε * ε) * (A.det ^ 2 * D) := by rw [hε, one_mul]; ring
    _ = ε * (ε * A.det ^ 2 * D) := by ring
    _ = ε * (A.det * (ε * M)) := by rw [hjac']
    _ = (ε * ε) * (A.det * M) := by ring
    _ = A.det * M := by rw [hε, one_mul]

/-- **Desnanot–Jacobi identity** (Lewis Carroll's identity): for an `(n + 2) × (n + 2)` matrix `A`
over a commutative ring and indices `i < i'`, `j < j'`, the product of `det A` and the minor
deleting rows `i, i'` and columns `j, j'` equals the `2 × 2` determinant of the complementary
`(n + 1) × (n + 1)` minors. -/
theorem desnanot_jacobi {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) {i i' j j' : Fin (n + 2)}
    (hi : i < i') (hj : j < j') :
    A.det * (A.submatrix (i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
        (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det =
      (A.submatrix i.succAbove j.succAbove).det * (A.submatrix i'.succAbove j'.succAbove).det -
        (A.submatrix i.succAbove j'.succAbove).det *
          (A.submatrix i'.succAbove j.succAbove).det := by
  let A' := mvPolynomialX (Fin (n + 2)) (Fin (n + 2)) ℤ
  suffices h :
      A'.det * (A'.submatrix (i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
          (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det =
        (A'.submatrix i.succAbove j.succAbove).det *
            (A'.submatrix i'.succAbove j'.succAbove).det -
          (A'.submatrix i.succAbove j'.succAbove).det *
            (A'.submatrix i'.succAbove j.succAbove).det by
    let f : MvPolynomial (Fin (n + 2) × Fin (n + 2)) ℤ →+* R :=
      MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => A p.1 p.2)
    have hf : f.mapMatrix A' = A := mvPolynomialX_map_eval₂ (Int.castRingHom R) A
    have hsub : ∀ {k : ℕ} (r c : Fin k → Fin (n + 2)),
        (f.mapMatrix A').submatrix r c = f.mapMatrix (A'.submatrix r c) := fun _ _ => rfl
    have hmap := congrArg f h
    simp only [map_mul, map_sub, RingHom.map_det] at hmap
    simpa only [← hsub, hf] using hmap
  exact mul_left_cancel₀ (det_mvPolynomialX_ne_zero (Fin (n + 2)) ℤ)
    (det_mul_desnanot_jacobi A' hi hj)

end Matrix
