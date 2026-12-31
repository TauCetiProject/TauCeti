/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Combinatorics.Matroid.Flat.Whitney
public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Existence
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Flats
import TauCeti.Combinatorics.Matroid.KazhdanLusztig.ConstantCoeff
import TauCeti.Combinatorics.Matroid.Minor.Rank
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# The linear and quadratic coefficients of the Kazhdan–Lusztig polynomial of a matroid

Let `M` be a finite loopless matroid of rank `d`, and let `W_{i,j}` be the number of pairs of flats
`F ≤ G` with `r(F) = i` and `r(G) = j` (`Matroid.doublyIndexedWhitneyNumber`). The linear and
quadratic coefficients of the Kazhdan–Lusztig polynomial `P_M` are

* `[t] P_M = W_{0,d-1} - W_{0,1}` for `d ≥ 1`
  (`Matroid.coeff_one_kazhdanLusztigPolynomial`), and
* `[t²] P_M = w_{0,2} - W_{1,d-1} + W_{0,d-2} - W_{d-3,d-2} + W_{d-3,d-1}` for `d ≥ 3`
  (`Matroid.coeff_two_kazhdanLusztigPolynomial`),

where `w_{0,2} = ∑_{r(F) = 2} μ(∅, F)` is a Whitney number of the first kind. For `d ≤ 4` the
quadratic coefficient vanishes by the degree bound, so for `d = 3, 4` the right side of the second
formula is zero (`Matroid.sum_mu_add_doublyIndexedWhitneyNumber_eq_of_eRank_le_four`).

Both come from comparing the coefficients of `t ^ (d - 1)` and `t ^ (d - 2)` in the recursion
`t ^ d P_M(t⁻¹) = ∑_F χ_{M ↾ F}(t) P_{M ／ F}(t)`. The term of a flat `F` with `r(M ／ F) = k` has
degree at most `d - k + (k - 1) / 2` when `k > 0`, so only the flats with `k ≤ 1` contribute to the
first coefficient, and only those with `k ≤ 3` to the second. Their contraction has Kazhdan–Lusztig
polynomial `1` when `k ≤ 2`, and `1 + (W_{0,2} - W_{0,1}) t` when `k = 3`, by the linear formula.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Propositions 2.12 and 2.16.
-/

public section

open Finset Polynomial TauCeti

namespace Matroid

variable {α : Type*} {M : Matroid α} [M.Finite]

/-- If the Kazhdan–Lusztig polynomial of `M ／ F` has degree at most `n`, the coefficient of the term
of `F` in degree `r(F) + n` is the coefficient of that polynomial in degree `n`, as the
characteristic polynomial of `M ↾ F` is monic of degree `r(F)`. -/
private lemma coeff_restrict_mul_contract_of_natDegree_le [M.Loopless] (F : M.Flat) {n : ℕ}
    (hn : (M ／ (F : Set α)).kazhdanLusztigPolynomial.natDegree ≤ n) :
    ((M ↾ (F : Set α)).characteristicPolynomial *
      (M ／ (F : Set α)).kazhdanLusztigPolynomial).coeff ((M.eRk F).toNat + n) =
      (M ／ (F : Set α)).kazhdanLusztigPolynomial.coeff n := by
  have := (M.restrict_isRestriction F F.coe_subset_ground).loopless
  have hdeg : (M ↾ (F : Set α)).characteristicPolynomial.natDegree = (M.eRk F).toNat := by
    rw [natDegree_characteristicPolynomial, eRank_restrict]
  rw [coeff_mul_add_eq_of_natDegree_le hdeg.le hn, ← hdeg,
    (M ↾ (F : Set α)).monic_characteristicPolynomial.coeff_natDegree, one_mul]

/-- The Kazhdan–Lusztig polynomial of the contraction by a flat of corank at most two is `1`. -/
private lemma kazhdanLusztigPolynomial_contract_eq_one (F : M.Flat)
    (hk : (M ／ (F : Set α)).eRank.toNat ≤ 2) :
    (M ／ (F : Set α)).kazhdanLusztigPolynomial = 1 := by
  have := F.isFlat.contract_loopless
  exact kazhdanLusztigPolynomial_eq_one_of_eRank_le_two _
    ((M ／ (F : Set α)).toNat_eRank_le_iff.1 hk)

/-- The terms of the Kazhdan–Lusztig recursion in degree `r(M) - 1`: the top flat contributes
`-W_{0,1}`, the flats of rank `r(M) - 1` contribute `1`, and the other flats nothing. -/
private lemma coeff_restrict_mul_contract_toNat_eRank_sub_one [M.Loopless] [DecidableEq M.Flat]
    (F : M.Flat) :
    ((M ↾ (F : Set α)).characteristicPolynomial *
      (M ／ (F : Set α)).kazhdanLusztigPolynomial).coeff (M.eRank.toNat - 1) =
      (if F = ⊤ then -(M.doublyIndexedWhitneyNumber 0 1 : ℤ) else 0) +
        if (M.eRk F).toNat = M.eRank.toNat - 1 then 1 else 0 := by
  have hrk := toNat_eRank_contract_add_toNat_eRk (M := M) (F : Set α)
  by_cases hF : F = ⊤
  · subst hF
    have htop : (M.eRk ((⊤ : M.Flat) : Set α)).toNat = M.eRank.toNat := by simp
    rw [characteristicPolynomial_restrict_mul_contract_top, ite_eq_left rfl, htop]
    obtain hd | hd := Nat.eq_zero_or_pos M.eRank.toNat
    · -- In rank zero, `χ_M = 1` and there are no flats of rank one.
      rw [M.monic_characteristicPolynomial.natDegree_eq_zero.1
          (by rw [natDegree_characteristicPolynomial, hd]),
        M.doublyIndexedWhitneyNumber_eq_zero_of_toNat_eRank_lt (i := 0) (j := 1) (by omega), hd]
      simp
    rw [coeff_characteristicPolynomial_toNat_eRank_sub_one M (M.toNat_eRank_pos_iff.1 hd),
      ite_eq_right (show M.eRank.toNat ≠ M.eRank.toNat - 1 by omega), add_zero]
  have hk := Nat.pos_of_ne_zero (mt (Flat.toNat_eRank_contract_eq_zero_iff F).1 hF)
  rw [ite_eq_right hF, zero_add]
  obtain hk₁ | hk₂ := (show (M ／ (F : Set α)).eRank.toNat = 1 ∨
    2 ≤ (M ／ (F : Set α)).eRank.toNat by omega)
  · have hP := kazhdanLusztigPolynomial_contract_eq_one F (by omega)
    rw [ite_eq_left (show (M.eRk F).toNat = M.eRank.toNat - 1 by omega),
      show M.eRank.toNat - 1 = (M.eRk F).toNat + 0 by omega,
      coeff_restrict_mul_contract_of_natDegree_le F (by simp [hP]), hP]
    simp
  · rw [coeff_restrict_mul_contract_eq_zero F hk (by omega),
      ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 1 by omega)]

/-- **The linear coefficient of the Kazhdan–Lusztig polynomial** of a finite loopless matroid of
rank `d ≥ 1` is `W_{0,d-1} - W_{0,1}`, the number of flats of rank `d - 1` minus the number of flats
of rank one. -/
theorem coeff_one_kazhdanLusztigPolynomial [M.Loopless] (h : 0 < M.eRank) :
    M.kazhdanLusztigPolynomial.coeff 1 =
      (M.doublyIndexedWhitneyNumber 0 (M.eRank.toNat - 1) : ℤ) -
        M.doublyIndexedWhitneyNumber 0 1 := by
  classical
  have := Fintype.ofFinite M.Flat
  have hd : 1 ≤ M.eRank.toNat := M.toNat_eRank_pos_iff.2 h
  rw [coeff_kazhdanLusztigPolynomial_eq_sum hd,
    sum_congr rfl fun F _ ↦ coeff_restrict_mul_contract_toNat_eRank_sub_one F, sum_add_distrib,
    sum_ite_eq', ite_eq_left (mem_univ _), sum_boole,
    ← doublyIndexedWhitneyNumber_zero_left_eq_card]
  ring

/-- The term of a hyperplane `F` in the Kazhdan–Lusztig recursion is `χ_{M ↾ F}`, whose
coefficient in degree `r(M) - 2 = r(F) - 1` is minus the number of flats of rank one below `F`. -/
private lemma coeff_restrict_mul_contract_toNat_eRank_sub_two_of_eq_one [M.Loopless]
    (hd : 2 ≤ M.eRank.toNat) (F : M.Flat) (hk : (M ／ (F : Set α)).eRank.toNat = 1) :
    ((M ↾ (F : Set α)).characteristicPolynomial *
      (M ／ (F : Set α)).kazhdanLusztigPolynomial).coeff (M.eRank.toNat - 2) =
      -((M ↾ (F : Set α)).doublyIndexedWhitneyNumber 0 1 : ℤ) := by
  have := (M.restrict_isRestriction F F.coe_subset_ground).loopless
  have hrk := toNat_eRank_contract_add_toNat_eRk (M := M) (F : Set α)
  have hrF : (M ↾ (F : Set α)).eRank.toNat = M.eRank.toNat - 1 := by
    rw [eRank_restrict]
    omega
  have hpos : 0 < (M ↾ (F : Set α)).eRank := (M ↾ (F : Set α)).toNat_eRank_pos_iff.1 (by omega)
  rw [kazhdanLusztigPolynomial_contract_eq_one F (by omega), mul_one,
    show M.eRank.toNat - 2 = (M ↾ (F : Set α)).eRank.toNat - 1 by omega,
    coeff_characteristicPolynomial_toNat_eRank_sub_one _ hpos]

/-- The terms of the Kazhdan–Lusztig recursion in degree `r(M) - 2`, for `r(M) ≥ 3`. The top flat
contributes `w_{0,2}`, a flat `F` of rank `r(M) - 1` contributes minus the number of flats of rank
one of `M ↾ F`, the flats of rank `r(M) - 2` contribute `1`, a flat `F` of rank `r(M) - 3`
contributes the linear coefficient `W_{0,2} - W_{0,1}` of `P_{M ／ F}`, and the other flats
nothing. -/
private lemma coeff_restrict_mul_contract_toNat_eRank_sub_two [M.Loopless] [Fintype M.Flat]
    [DecidableEq M.Flat] (hd : 3 ≤ M.eRank.toNat) (F : M.Flat) :
    ((M ↾ (F : Set α)).characteristicPolynomial *
      (M ／ (F : Set α)).kazhdanLusztigPolynomial).coeff (M.eRank.toNat - 2) =
      (if F = ⊤ then ∑ G : M.Flat with (M.eRk (G : M.Flat)).toNat = 2,
        IncidenceAlgebra.mu ℤ ⊥ G else 0) -
      (if (M.eRk F).toNat = M.eRank.toNat - 1 then
        ((M ↾ (F : Set α)).doublyIndexedWhitneyNumber 0 1 : ℤ) else 0) +
      (if (M.eRk F).toNat = M.eRank.toNat - 2 then 1 else 0) +
      (if (M.eRk F).toNat = M.eRank.toNat - 3 then
        ((M ／ (F : Set α)).doublyIndexedWhitneyNumber 0 2 : ℤ) -
          (M ／ (F : Set α)).doublyIndexedWhitneyNumber 0 1 else 0) := by
  have hrk := toNat_eRank_contract_add_toNat_eRk (M := M) (F : Set α)
  by_cases hF : F = ⊤
  · subst hF
    have htop : (M.eRk ((⊤ : M.Flat) : Set α)).toNat = M.eRank.toNat := by simp
    rw [characteristicPolynomial_restrict_mul_contract_top,
      coeff_characteristicPolynomial_toNat_eRank_sub M (by omega), ite_eq_left rfl, htop,
      ite_eq_right (show M.eRank.toNat ≠ M.eRank.toNat - 1 by omega),
      ite_eq_right (show M.eRank.toNat ≠ M.eRank.toNat - 2 by omega),
      ite_eq_right (show M.eRank.toNat ≠ M.eRank.toNat - 3 by omega)]
    ring
  have hk := Nat.pos_of_ne_zero (mt (Flat.toNat_eRank_contract_eq_zero_iff F).1 hF)
  rw [ite_eq_right hF]
  obtain hk₁ | hk₂ | hk₃ | hk₄ := (show (M ／ (F : Set α)).eRank.toNat = 1 ∨
    (M ／ (F : Set α)).eRank.toNat = 2 ∨ (M ／ (F : Set α)).eRank.toNat = 3 ∨
    4 ≤ (M ／ (F : Set α)).eRank.toNat by omega)
  · rw [coeff_restrict_mul_contract_toNat_eRank_sub_two_of_eq_one (by omega) F hk₁,
      ite_eq_left (show (M.eRk F).toNat = M.eRank.toNat - 1 by omega),
      ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 2 by omega),
      ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 3 by omega)]
    ring
  · -- `F` has corank two: the term is `χ_{M ↾ F}`, monic of degree `r(M) - 2`.
    have hP := kazhdanLusztigPolynomial_contract_eq_one F hk₂.le
    rw [ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 1 by omega),
      ite_eq_left (show (M.eRk F).toNat = M.eRank.toNat - 2 by omega),
      ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 3 by omega),
      show M.eRank.toNat - 2 = (M.eRk F).toNat + 0 by omega,
      coeff_restrict_mul_contract_of_natDegree_le F (by simp [hP]), hP]
    simp
  · -- `F` has corank three: the term contributes the linear coefficient of `P_{M ／ F}`.
    have := F.isFlat.contract_loopless
    have hpos : 0 < (M ／ (F : Set α)).eRank := (M ／ (F : Set α)).toNat_eRank_pos_iff.1 (by omega)
    have hdeg := isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt
      (M := M ／ (F : Set α)) ‹_› hpos
    rw [ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 1 by omega),
      ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 2 by omega),
      ite_eq_left (show (M.eRk F).toNat = M.eRank.toNat - 3 by omega),
      show M.eRank.toNat - 2 = (M.eRk F).toNat + 1 by omega,
      coeff_restrict_mul_contract_of_natDegree_le F (by omega),
      coeff_one_kazhdanLusztigPolynomial hpos, hk₃]
    ring
  · rw [coeff_restrict_mul_contract_eq_zero F hk (by omega),
      ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 1 by omega),
      ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 2 by omega),
      ite_eq_right (show (M.eRk F).toNat ≠ M.eRank.toNat - 3 by omega)]
    ring

/-- **The quadratic coefficient of the Kazhdan–Lusztig polynomial** of a finite loopless matroid of
rank `d ≥ 3` is `w_{0,2} - W_{1,d-1} + W_{0,d-2} - W_{d-3,d-2} + W_{d-3,d-1}`, where
`w_{0,2} = ∑_{r(F) = 2} μ(∅, F)` is a Whitney number of the first kind and `W_{i,j}` counts the
pairs of flats `F ≤ G` with `r(F) = i` and `r(G) = j`. For `d ≤ 4` the coefficient is zero by the
degree bound, so then the right side vanishes. -/
theorem coeff_two_kazhdanLusztigPolynomial [M.Loopless] [Fintype M.Flat] [DecidableEq M.Flat]
    (h : 3 ≤ M.eRank) :
    M.kazhdanLusztigPolynomial.coeff 2 =
      ∑ F : M.Flat with (M.eRk (F : M.Flat)).toNat = 2, IncidenceAlgebra.mu ℤ ⊥ F -
        M.doublyIndexedWhitneyNumber 1 (M.eRank.toNat - 1) +
        M.doublyIndexedWhitneyNumber 0 (M.eRank.toNat - 2) -
        M.doublyIndexedWhitneyNumber (M.eRank.toNat - 3) (M.eRank.toNat - 2) +
        M.doublyIndexedWhitneyNumber (M.eRank.toNat - 3) (M.eRank.toNat - 1) := by
  have hd : 3 ≤ M.eRank.toNat := M.le_toNat_eRank_iff.2 h
  rw [coeff_kazhdanLusztigPolynomial_eq_sum (by omega),
    sum_congr rfl fun F _ ↦ coeff_restrict_mul_contract_toNat_eRank_sub_two hd F,
    sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _),
    sum_boole, ← doublyIndexedWhitneyNumber_zero_left_eq_card, ← sum_filter, ← sum_filter,
    doublyIndexedWhitneyNumber_eq_sum_restrict M 1 (M.eRank.toNat - 1),
    doublyIndexedWhitneyNumber_eq_sum_contract M (by omega : M.eRank.toNat - 3 ≤ _ - 2),
    doublyIndexedWhitneyNumber_eq_sum_contract M (by omega : M.eRank.toNat - 3 ≤ _ - 1),
    show M.eRank.toNat - 2 - (M.eRank.toNat - 3) = 1 by omega,
    show M.eRank.toNat - 1 - (M.eRank.toNat - 3) = 2 by omega, sum_sub_distrib]
  push_cast
  ring

/-- In rank `d = 3` or `d = 4` the quadratic coefficient of the Kazhdan–Lusztig polynomial vanishes
by the degree bound, so the flat counts of a finite loopless matroid satisfy
`w_{0,2} + W_{0,d-2} + W_{d-3,d-1} = W_{1,d-1} + W_{d-3,d-2}`. -/
theorem sum_mu_add_doublyIndexedWhitneyNumber_eq_of_eRank_le_four [M.Loopless] [Fintype M.Flat]
    [DecidableEq M.Flat] (h₃ : 3 ≤ M.eRank) (h₄ : M.eRank ≤ 4) :
    ∑ F : M.Flat with (M.eRk (F : M.Flat)).toNat = 2, IncidenceAlgebra.mu ℤ ⊥ F +
        M.doublyIndexedWhitneyNumber 0 (M.eRank.toNat - 2) +
        M.doublyIndexedWhitneyNumber (M.eRank.toNat - 3) (M.eRank.toNat - 1) =
      M.doublyIndexedWhitneyNumber 1 (M.eRank.toNat - 1) +
        M.doublyIndexedWhitneyNumber (M.eRank.toNat - 3) (M.eRank.toNat - 2) := by
  have hdeg := isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt (M := M) ‹_›
    (lt_of_lt_of_le (by norm_num) h₃)
  have hd : M.eRank.toNat ≤ 4 := ENat.toNat_le_of_le_natCast h₄
  have h₀ : M.kazhdanLusztigPolynomial.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_two_kazhdanLusztigPolynomial h₃] at h₀
  linarith

end Matroid
