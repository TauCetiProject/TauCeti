/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Hypergeometric.Parameters
public import TauCeti.NumberTheory.Hypergeometric.LeveltTriple
import TauCeti.Examples.NumberTheory.Hypergeometric.CyclotomicData
import TauCeti.Examples.NumberTheory.Hypergeometric.Dictionary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique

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

/-- For `α = {1/2}`, `β = {1}` the matrix `h_∞` is `-1`. -/
theorem hInf_half : half.hInf = -1 := by
  have : Subsingleton (Fin half.degree) := by rw [degree_half]; infer_instance
  refine GeneralLinearGroup.det_injective_of_subsingleton (Units.ext ?_)
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, Parameters.det_hInf,
    half_α, Multiset.sum_singleton, expCircle_one_div_two, Units.val_neg, Units.val_one, det_neg,
    det_one, Fintype.card_fin, degree_half]
  norm_num

/-- For `α = {1/2}`, `β = {1}` the matrix `h_0` is `1`. -/
theorem hZero_half : half.hZero = 1 := by
  have : Subsingleton (Fin half.degree) := by rw [degree_half]; infer_instance
  refine GeneralLinearGroup.det_injective_of_subsingleton (Units.ext ?_)
  rw [GeneralLinearGroup.val_det_apply, Parameters.det_hZero, half_β, Multiset.sum_singleton,
    neg_zero, AddChar.map_zero_eq_one, map_one, Units.val_one]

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

example : (GeneralLinearGroup.reindex ℤ (finCongr degree_legendre) legendre.hInfInt).val =
    !![0, -1; 1, -2] := by
  have h : legendre.phiA ℤ = X ^ 2 + C 2 * X + 1 := by
    rw [phiA_legendre, map_ofNat]
    ring
  rw [CyclotomicData.hInfInt_def, Monic.reindex_companionGL, Monic.coe_companionGL]
  ext i j
  simp only [reindex_apply, submatrix_apply, companion_apply, CyclotomicData.natDegree_phiA,
    degree_legendre]
  simp only [h]
  fin_cases i <;> fin_cases j <;> simp [coeff_one, coeff_X]

example : (legendre.hOneInt.val - 1).rank = 1 ∧ legendre.hOneInt.val.det = 1 :=
  ⟨legendre.rank_hOneInt_sub_one_eq_one (by simp [degree_legendre]), by
    simp [multOneA_legendre, multOneB_legendre]⟩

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
