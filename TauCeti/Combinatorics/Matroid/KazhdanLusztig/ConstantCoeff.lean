/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Existence
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Flats
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Tutte
import TauCeti.Combinatorics.Matroid.Flat.Interval
import TauCeti.Combinatorics.Matroid.Minor.Rank
import TauCeti.Combinatorics.Matroid.Rank.ENat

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

The three steps are stated for every coefficient `t ^ j` with `j ≤ r(M)`: the coefficient of
`t ^ j` in `P_M` is that of `t ^ (r(M) - j)` in the sum
(`Matroid.coeff_kazhdanLusztigPolynomial_eq_sum`), the term of `F = E` is `χ_M`
(`Matroid.characteristicPolynomial_restrict_mul_contract_top`), and the term of a flat `F` with
`0 < r(M ／ F)` and `2 j ≤ r(M ／ F)` has no coefficient of degree `r(M) - j`
(`Matroid.coeff_restrict_mul_contract_eq_zero`). They also give the linear and quadratic
coefficients, in `TauCeti.Combinatorics.Matroid.KazhdanLusztig.LowDegreeCoeff`.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Proposition 2.11.
-/

public section

open Finset Polynomial TauCeti

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite]

/-- The term of the top flat in the Kazhdan–Lusztig recursion is the characteristic polynomial. -/
theorem characteristicPolynomial_restrict_mul_contract_top :
    (M ↾ ((⊤ : M.Flat) : Set α)).characteristicPolynomial *
      (M ／ ((⊤ : M.Flat) : Set α)).kazhdanLusztigPolynomial = M.characteristicPolynomial := by
  have hE : M ／ M.E = emptyOn α := ground_eq_empty_iff.1 (by simp)
  simp [hE]

variable {M}

/-- If `0 < k` and `2 j ≤ k`, where `k` is the rank of `M ／ F`, the term of the flat `F` in the
Kazhdan–Lusztig recursion has no coefficient in degree `r(M) - j`, as its degree is less. If `M`
has a loop, the term is zero, as `M ↾ F` has that loop. -/
theorem coeff_restrict_mul_contract_eq_zero (F : M.Flat) {j : ℕ}
    (hk : 0 < (M ／ (F : Set α)).eRank.toNat) (hjk : 2 * j ≤ (M ／ (F : Set α)).eRank.toNat) :
    ((M ↾ (F : Set α)).characteristicPolynomial *
      (M ／ (F : Set α)).kazhdanLusztigPolynomial).coeff (M.eRank.toNat - j) = 0 := by
  by_cases hM : M.Loopless
  swap
  · obtain ⟨e, -, he⟩ : ∃ e ∈ M.E, M.IsLoop e := by
      simpa [loopless_iff_forall_not_isLoop] using hM
    rw [(M ↾ (F : Set α)).characteristicPolynomial_eq_zero_of_isLoop
      (restrict_isLoop_iff.2 ⟨F.isFlat.loops_subset he, Or.inl he⟩), zero_mul, coeff_zero]
  have := F.isFlat.contract_loopless
  have := (M.restrict_isRestriction F F.coe_subset_ground).loopless
  have hdeg := isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt (M := M ／ (F : Set α)) ‹_›
    ((M ／ (F : Set α)).toNat_eRank_pos_iff.1 hk)
  have hrk := toNat_eRank_contract_add_toNat_eRk (M := M) (F : Set α)
  refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
  rw [natDegree_characteristicPolynomial, eRank_restrict]
  omega

variable [M.Loopless]

/-- For `j ≤ r(M)`, the coefficient of `t ^ j` in the Kazhdan–Lusztig polynomial is the
coefficient of `t ^ (r(M) - j)` in the right side `∑ F, χ_{M ↾ F} P_{M ／ F}` of the recursion. -/
theorem coeff_kazhdanLusztigPolynomial_eq_sum [Fintype M.Flat] {j : ℕ}
    (hj : j ≤ M.eRank.toNat) :
    M.kazhdanLusztigPolynomial.coeff j = ∑ F : M.Flat,
      ((M ↾ (F : Set α)).characteristicPolynomial *
        (M ／ (F : Set α)).kazhdanLusztigPolynomial).coeff (M.eRank.toNat - j) := by
  have hrec := congrArg (fun p ↦ p.coeff (M.eRank.toNat - j))
    (isKL_kazhdanLusztigPolynomial.reflect_eq_sum (M := M) ‹_›)
  simp only [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj, finsetSum_coeff]
    at hrec
  rw [hrec, Icc_bot_top]

variable (M)

/-- The Kazhdan–Lusztig polynomial of a finite loopless matroid has constant coefficient `1`. -/
@[simp]
theorem coeff_zero_kazhdanLusztigPolynomial : M.kazhdanLusztigPolynomial.coeff 0 = 1 := by
  have := Fintype.ofFinite M.Flat
  -- Only the top flat contributes, with the leading coefficient of the monic polynomial `χ_M`.
  rw [coeff_kazhdanLusztigPolynomial_eq_sum (M := M) (Nat.zero_le _),
    sum_eq_single_of_mem ⊤ (mem_univ _) fun F _ hF ↦ coeff_restrict_mul_contract_eq_zero F
      (Nat.pos_of_ne_zero (mt (Flat.toNat_eRank_contract_eq_zero_iff F).1 hF)) (by omega),
    Nat.sub_zero, characteristicPolynomial_restrict_mul_contract_top]
  have hχ := M.monic_characteristicPolynomial.coeff_natDegree
  rwa [natDegree_characteristicPolynomial] at hχ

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
