/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Inverse.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.GeometricLattice
import TauCeti.Combinatorics.Matroid.Flat.Geometric
import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Inverse.Reciprocity

/-!
# The constant term of the inverse Kazhdan–Lusztig polynomial of a matroid

The constant term of the inverse Kazhdan–Lusztig polynomial `Q_M` of a finite matroid of rank `r` is
`(-1) ^ r μ(⊥, ⊤)`, where `μ` is the Möbius function of the lattice of flats. By Rota's sign theorem
for geometric lattices it is positive, so `Q_M ≠ 0`. Unlike the constant term of a Kazhdan–Lusztig
polynomial, it need not be `1`: in rank two it is one less than the number of flats of rank one, and
`Q_M` is this constant.

## Main results

* `Matroid.coeff_zero_inverseKazhdanLusztigIncidence`,
  `Matroid.coeff_zero_inverseKazhdanLusztigPolynomial`: the constant term is a signed Möbius value.
* `Matroid.coeff_zero_inverseKazhdanLusztigPolynomial_pos`: the constant term is positive.
* `Matroid.inverseKazhdanLusztigPolynomial_eq_C_of_eRank_le_two`: in rank at most two `Q_M` is
  constant; it is `1` in rank one
  (`Matroid.inverseKazhdanLusztigPolynomial_eq_one_of_eRank_eq_one`), and one less than the number
  of flats of rank one in rank two
  (`Matroid.inverseKazhdanLusztigPolynomial_eq_of_eRank_eq_two`).

## References

* A. L. L. Gao and M. H. Y. Xie, *The inverse Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:2007.15349.
-/

public section

open Finset Polynomial IncidenceAlgebra TauCeti

namespace Matroid

variable {α : Type*} {M : Matroid α} [M.Finite]

/-- The constant term of the entry of the inverse Kazhdan–Lusztig function at `F ≤ G` is
`(-1) ^ (r(G) - r(F)) μ(F, G)`, where `μ` is the Möbius function of the lattice of flats. -/
theorem coeff_zero_inverseKazhdanLusztigIncidence [DecidableEq M.Flat] {F G : M.Flat}
    (hFG : F ≤ G) :
    (M.inverseKazhdanLusztigIncidence F G).coeff 0 =
      (-1) ^ (grade ℕ G - grade ℕ F) * mu ℤ F G := by
  set n := grade ℕ G - grade ℕ F with hn
  -- The constant term is the coefficient of `t ^ n` in the reversal, given by reciprocity.
  have h := congrArg (fun g : IncidenceAlgebra ℤ[X] M.Flat ↦ (g F G).coeff n)
    (reflect_inverseKazhdanLusztigIncidence (M := M))
  simp only [reflect_apply, IncidenceAlgebra.mul_apply, finsetSum_coeff, ← hn, coeff_reflect,
    revAt_le le_rfl, Nat.sub_self] at h
  rw [h, sum_eq_single_of_mem F (left_mem_Icc.2 hFG)]
  · rw [inverseKazhdanLusztigIncidence_self, one_mul,
      incidenceSignTwist_apply_of_le _ _ (grade_mono hFG), reflect_apply, ← hn,
      ← C_1, ← C_neg, ← C_pow, coeff_C_mul, coeff_reflect, revAt_le le_rfl, Nat.sub_self,
      coeff_zero_characteristicIncidence]
  -- The terms above `F` have degree less than `n`, by the half-degree bound.
  · intro H hH hHF
    obtain ⟨hFH, hHG⟩ := mem_Icc.1 hH
    have h₁ := two_mul_natDegree_inverseKazhdanLusztigIncidence_lt (lt_of_le_of_ne hFH hHF.symm)
    have h₂ := grade_mono (𝕆 := ℕ) hHG
    have h₃ : (incidenceSignTwist (grade ℕ) (reflect (grade ℕ) M.characteristicIncidence)
        H G).natDegree ≤ grade ℕ G - grade ℕ H := by
      rw [← reflect_incidenceSignTwist, reflect_apply]
      refine natDegree_reflect_le.trans (max_le le_rfl ?_)
      rw [incidenceSignTwist_apply, ← C_1, ← C_neg, ← C_pow]
      exact (natDegree_C_mul_le _ _).trans (natDegree_characteristicIncidence_le hHG)
    refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    omega

/-- The constant term of the inverse Kazhdan–Lusztig polynomial of a matroid of rank `r` is
`(-1) ^ r μ(⊥, ⊤)`, where `μ` is the Möbius function of the lattice of flats. -/
theorem coeff_zero_inverseKazhdanLusztigPolynomial (M : Matroid α) [M.Finite]
    [DecidableEq M.Flat] :
    M.inverseKazhdanLusztigPolynomial.coeff 0 =
      (-1) ^ M.eRank.toNat * mu ℤ (⊥ : M.Flat) ⊤ := by
  rw [← inverseKazhdanLusztigIncidence_bot_top, coeff_zero_inverseKazhdanLusztigIncidence bot_le]
  simp

/-- The constant term of the inverse Kazhdan–Lusztig polynomial of a matroid is positive. -/
theorem coeff_zero_inverseKazhdanLusztigPolynomial_pos (M : Matroid α) [M.Finite] :
    0 < M.inverseKazhdanLusztigPolynomial.coeff 0 := by
  classical
  rw [← inverseKazhdanLusztigIncidence_bot_top, coeff_zero_inverseKazhdanLusztigIncidence bot_le]
  exact neg_one_pow_mul_mu_pos bot_le

/-- The inverse Kazhdan–Lusztig polynomial of a matroid is nonzero. -/
theorem inverseKazhdanLusztigPolynomial_ne_zero (M : Matroid α) [M.Finite] :
    M.inverseKazhdanLusztigPolynomial ≠ 0 := fun h ↦ by
  simpa [h] using M.coeff_zero_inverseKazhdanLusztigPolynomial_pos

/-- The inverse Kazhdan–Lusztig polynomial of a matroid of rank at most two is constant. -/
theorem inverseKazhdanLusztigPolynomial_eq_C_of_eRank_le_two [DecidableEq M.Flat]
    (hM : M.eRank ≤ 2) :
    M.inverseKazhdanLusztigPolynomial = C ((-1) ^ M.eRank.toNat * mu ℤ (⊥ : M.Flat) ⊤) := by
  rw [← coeff_zero_inverseKazhdanLusztigPolynomial]
  refine eq_C_of_natDegree_eq_zero ?_
  obtain h0 | h0 := eq_or_ne M.eRank 0
  · rw [inverseKazhdanLusztigPolynomial_eq_one_of_eRank_eq_zero h0, natDegree_one]
  · have h₁ := two_mul_natDegree_inverseKazhdanLusztigPolynomial_lt (pos_iff_ne_zero.2 h0)
    have h₂ := ENat.toNat_le_toNat hM (by simp)
    simp only [ENat.toNat_ofNat] at h₂
    omega

/-- The inverse Kazhdan–Lusztig polynomial of a matroid of rank one is one. -/
theorem inverseKazhdanLusztigPolynomial_eq_one_of_eRank_eq_one (hM : M.eRank = 1) :
    M.inverseKazhdanLusztigPolynomial = 1 := by
  classical
  have hatom : IsAtom (⊤ : M.Flat) := Flat.isAtom_iff_eRk_eq_one.2 (by simp [hM])
  rw [inverseKazhdanLusztigPolynomial_eq_C_of_eRank_le_two (by simp [hM]),
    mu_eq_neg_one_of_covBy ℤ (bot_covBy_iff.2 hatom), hM]
  simp

/-- The inverse Kazhdan–Lusztig polynomial of a matroid of rank two is the constant one less than
the number of flats of rank one. -/
theorem inverseKazhdanLusztigPolynomial_eq_of_eRank_eq_two (hM : M.eRank = 2) :
    M.inverseKazhdanLusztigPolynomial = C ({F : M.Flat | M.eRk F = 1}.ncard - 1 : ℤ) := by
  classical
  have hatom (F : M.Flat) : M.eRk F = 1 ↔ F ∈ Ioo ⊥ ⊤ := by
    refine ⟨fun hF ↦ mem_Ioo.2 ⟨bot_lt_iff_ne_bot.2 ?_, lt_top_iff_ne_top.2 ?_⟩, fun hF ↦ ?_⟩
    · rintro rfl
      simp at hF
    · rintro rfl
      simp [hM] at hF
    · have h₁ := grade_strictMono (𝕆 := ℕ) (mem_Ioo.1 hF).1
      have h₂ := grade_strictMono (𝕆 := ℕ) (mem_Ioo.1 hF).2
      simp only [Flat.grade_eq_toNat_eRk, Flat.coe_top, eRk_ground, hM, ENat.toNat_ofNat] at h₁ h₂
      exact (ENat.toNat_eq_iff one_ne_zero).1 (by omega)
  have hset : {F : M.Flat | M.eRk F = 1} = (Ioo (⊥ : M.Flat) ⊤ : Finset M.Flat) := by
    ext F
    rw [Set.mem_ofPred_eq, hatom, mem_coe]
  have hne : (⊥ : M.Flat) < ⊤ :=
    bot_le.lt_of_ne fun h ↦ by simp [Flat.bot_eq_top_iff.1 h] at hM
  have hsum : ∑ F ∈ Ioo (⊥ : M.Flat) ⊤, mu ℤ ⊥ F = ∑ F ∈ Ioo (⊥ : M.Flat) ⊤, -1 :=
    sum_congr rfl fun F hF ↦ mu_eq_neg_one_of_covBy ℤ <|
      bot_covBy_iff.2 (Flat.isAtom_iff_eRk_eq_one.2 ((hatom F).2 hF))
  rw [inverseKazhdanLusztigPolynomial_eq_C_of_eRank_le_two hM.le, hM, hset, Set.ncard_coe_finset,
    mu_eq_neg_sum_Ico_of_ne hne.ne, ← insert_left_Ioo hne, sum_insert left_notMem_Ioo, hsum,
    mu_self]
  simp
  ring

end Matroid
