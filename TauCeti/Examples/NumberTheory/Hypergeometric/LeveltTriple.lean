/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.LeveltTriple
import TauCeti.Examples.NumberTheory.Hypergeometric.Dictionary
import TauCeti.Examples.NumberTheory.Hypergeometric.Parameters

/-!
# Examples of Levelt triples

* For `α = {1/2}`, `β = {1}` (the class of `0`), the triple is `h_∞ = -1`, `h_0 = 1`, `h_1 = -1`
  and the hypergeometric group is `{1, -1}`.
* For `A = {2, 2}`, `B = {1, 1}`, the family of the Legendre curves, `h_∞` is the companion matrix
  `(0, -1; 1, -2)` of `(X + 1)²`, `h_1 - 1` has rank one and `det h_1 = 1`.
* For `α = {1/6}`, `β = {1/3}` the eigenvalue of `h_0` is `e(-1/3)` and not `e(1/3)`: the inverse
  in `h_0 = C(q_0)⁻¹` matters when `β` is not stable under negation.
-/

public section

open Matrix Polynomial TauCeti.Hypergeometric

namespace TauCeti.Hypergeometric.Examples

/-- An invertible `1 × 1` matrix is determined by its determinant. -/
private theorem GL_ext_of_det_eq {n : ℕ} (hn : n = 1) {g h : GL (Fin n) ℂ}
    (H : g.val.det = h.val.det) : g = h := by
  subst hn
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa using H

private theorem hInf_half : half.hInf = -1 :=
  GL_ext_of_det_eq degree_half <| by
    rw [Parameters.det_hInf, half_α, Multiset.sum_singleton, expCircle_one_div_two,
      Units.val_neg, Units.val_one, det_neg, det_one, Fintype.card_fin, degree_half]
    norm_num

private theorem hZero_half : half.hZero = 1 :=
  GL_ext_of_det_eq degree_half <| by
    rw [Parameters.det_hZero, half_β, Multiset.sum_singleton, neg_zero, AddChar.map_zero_eq_one,
      Units.val_one, det_one]

example : half.hInf = -1 ∧ half.hZero = 1 ∧ half.hOne = -1 :=
  ⟨hInf_half, hZero_half, by simp [Parameters.hOne_def, hInf_half, hZero_half]⟩

example : (half.hypergeometricGroup : Set (GL (Fin half.degree) ℂ)) = {1, -1} := by
  rw [Parameters.hypergeometricGroup_def, hInf_half, hZero_half, Set.pair_comm,
    Subgroup.closure_insert_one, ← Subgroup.zpowers_eq_closure]
  ext g
  simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact (Int.even_or_odd k).imp Even.neg_one_zpow Odd.neg_one_zpow
  · rintro (rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]

/-- The datum `A = {2, 2}`, `B = {1, 1}` of the Legendre family. -/
def legendre : CyclotomicData where
  A := {2, 2}
  B := {1, 1}
  pos := by decide
  disjoint := Multiset.disjoint_left.2 (by simp)
  totient_sum_eq := by decide

theorem degree_legendre : legendre.degree = 2 := by
  rw [← CyclotomicData.sum_map_totient_A]
  decide

example : (GeneralLinearGroup.reindex ℤ (finCongr degree_legendre) legendre.hInfInt).val =
    !![0, -1; 1, -2] := by
  have h : legendre.phiA ℤ = X ^ 2 + C 2 * X + 1 := by
    simp only [CyclotomicData.phiA_def, legendre, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, cyclotomic_two]
    simp only [map_ofNat]
    ring
  rw [CyclotomicData.hInfInt_def, Monic.reindex_companionGL, Monic.coe_companionGL]
  ext i j
  simp only [reindex_apply, submatrix_apply, companion_apply, CyclotomicData.natDegree_phiA,
    degree_legendre]
  simp only [h]
  fin_cases i <;> fin_cases j <;> simp [coeff_one, coeff_X]

example : (legendre.hOneInt.val - 1).rank = 1 ∧ legendre.hOneInt.val.det = 1 :=
  ⟨legendre.rank_hOneInt_sub_one_eq_one (by simp [degree_legendre]), by
    rw [CyclotomicData.det_hOneInt, ← CyclotomicData.count_one_A, ← CyclotomicData.count_one_B]
    decide⟩

example : sixthThird.hZero.val.charpoly.roots =
      {expCircle (-((1 / 3 : ℚ) : AddCircle (1 : ℚ)))} ∧
    expCircle ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) ∉ sixthThird.hZero.val.charpoly.roots := by
  have h : sixthThird.hZero.val.charpoly.roots =
      {expCircle (-((1 / 3 : ℚ) : AddCircle (1 : ℚ)))} := by
    rw [Parameters.roots_charpoly_hZero, sixthThird_β, Multiset.map_singleton]
  refine ⟨h, ?_⟩
  rw [h, Multiset.mem_singleton, expCircle_injective.eq_iff, ← AddCircle.coe_neg,
    AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := -1 / 2) (by norm_num) (by norm_num)]
  norm_num

end TauCeti.Hypergeometric.Examples
