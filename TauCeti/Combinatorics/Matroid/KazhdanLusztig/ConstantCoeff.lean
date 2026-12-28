/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Existence
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Flats
import TauCeti.Combinatorics.Matroid.Minor.Rank

/-!
# The constant coefficient of the Kazhdan–Lusztig polynomial of a matroid

The Kazhdan–Lusztig polynomial of a finite loopless matroid has constant coefficient `1`
(`Matroid.coeff_zero_kazhdanLusztigPolynomial`). Its degree is strictly less than half the rank in
positive rank, so it is equal to `1` for every matroid of rank at most two
(`Matroid.kazhdanLusztigPolynomial_eq_one_of_eRank_le_two`).

The constant coefficient of `P_M` is the coefficient of degree `r(M)` of the reflection
`t ^ r(M) P_M(t⁻¹) = ∑ F, χ_{M ↾ F} P_{M ／ F}`. The term of a flat `F ≠ E` has degree less than
`r(F) + r(M ／ F) = r(M)`, by the degree bound for `P_{M ／ F}`, and the term of `F = E` is the monic
polynomial `χ_M` of degree `r(M)`.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Proposition 2.11.
-/

public section

open Finset Polynomial TauCeti

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless]

/-- Twice the degree of the Kazhdan–Lusztig polynomial of a finite loopless matroid is at most the
rank. In positive rank the inequality is strict (`TauCeti.IsKL.two_mul_natDegree_lt`). -/
theorem two_mul_natDegree_kazhdanLusztigPolynomial_le :
    2 * M.kazhdanLusztigPolynomial.natDegree ≤ M.eRank.toNat := by
  obtain h | h := eq_zero_or_pos M.eRank
  · simp [isKL_kazhdanLusztigPolynomial.eq_one_of_eRank_eq_zero ‹_› h]
  · exact (isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt ‹_› h).le

/-- The Kazhdan–Lusztig polynomial of a finite loopless matroid has constant coefficient `1`. -/
@[simp]
theorem coeff_zero_kazhdanLusztigPolynomial : M.kazhdanLusztigPolynomial.coeff 0 = 1 := by
  have hrec := congrArg (fun p ↦ p.coeff M.eRank.toNat)
    (isKL_kazhdanLusztigPolynomial.reflect_eq_sum (M := M) ‹_›)
  simp only [coeff_reflect, revAt_le le_rfl, Nat.sub_self, finsetSum_coeff] at hrec
  rw [hrec, sum_eq_single_of_mem ⊤ (by simp) fun F _ hF ↦ ?_]
  · -- The term of the ground set is the characteristic polynomial, monic of degree the rank.
    have hE : M ／ M.E = emptyOn α := ground_eq_empty_iff.1 (by simp)
    have hχ := M.monic_characteristicPolynomial
    rw [Monic, leadingCoeff, natDegree_characteristicPolynomial] at hχ
    simpa [hE] using hχ
  · -- The term of a proper flat has degree less than the rank.
    have := F.isFlat.contract_loopless
    have := (M.restrict_isRestriction F F.coe_subset_ground).loopless
    have hpos : 0 < (M ／ (F : Set α)).eRank := by
      refine pos_iff_ne_zero.2 fun h₀ ↦ ?_
      have hlt := Flat.eRk_lt_eRk_of_lt (lt_top_iff_ne_top.2 hF) (M.isRkFinite_set _)
      rw [Flat.coe_top, eRk_ground, ← eRank_contract_add_eRk M F, h₀, zero_add] at hlt
      exact hlt.false
    have hrk : M.eRank.toNat = (M.eRk F).toNat + (M ／ (F : Set α)).eRank.toNat := by
      rw [← eRank_contract_add_eRk M F, ENat.toNat_add ((eRank_ne_top_iff _).2 inferInstance)
        (eRk_ne_top_iff.2 (M.isRkFinite_set _)), add_comm]
    have hdeg := isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt
      (M := M ／ (F : Set α)) ‹_› hpos
    refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_characteristicPolynomial, eRank_restrict]
    omega

/-- The Kazhdan–Lusztig polynomial of a finite loopless matroid of rank at most two is `1`. -/
theorem kazhdanLusztigPolynomial_eq_one_of_eRank_le_two (h : M.eRank ≤ 2) :
    M.kazhdanLusztigPolynomial = 1 := by
  have hr : M.eRank.toNat ≤ 2 := ENat.toNat_le_of_le_natCast h
  have hdeg : M.kazhdanLusztigPolynomial.natDegree = 0 := by
    obtain h₀ | h₀ := eq_zero_or_pos M.eRank
    · simp [isKL_kazhdanLusztigPolynomial.eq_one_of_eRank_eq_zero ‹_› h₀]
    · have := isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt (M := M) ‹_› h₀
      omega
  rw [eq_C_of_natDegree_eq_zero hdeg, coeff_zero_kazhdanLusztigPolynomial, C_1]

end Matroid
