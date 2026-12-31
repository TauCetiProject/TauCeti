/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Archimedean frame masses and successive hermitian mass ratios

The sphere factors build up the archimedean frame mass one rank at a time. In the product
of consecutive genus mass ratios, the archimedean multipliers cancel against these sphere
factors, leaving only the Euler factors.

The normalizations are those of `New.Data.unitSphereMass` and `New.Data.frameMass` in
`grh/src/New/Spanning/Unfolding/FrameMass.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Finset Real

namespace TauCeti

/-- The archimedean sphere factor at rank `j + 1`, with `a` the absolute value of the
chosen different generator at that place. -/
noncomputable def hermitianSphereMass (a : ℝ) (j : ℕ) : ℝ :=
  (2 * π) ^ (j + 1) / (a ^ ((j : ℝ) + 1 / 2) * j.factorial)

/-- Expand the normalized sphere factor at rank `j + 1`. -/
theorem hermitianSphereMass_def (a : ℝ) (j : ℕ) :
    hermitianSphereMass a j = (2 * π) ^ (j + 1) / (a ^ ((j : ℝ) + 1 / 2) * j.factorial) :=
  (rfl)

/-- The sphere factor is positive at a positive absolute value of the different generator. -/
theorem hermitianSphereMass_pos {a : ℝ} (ha : 0 < a) (j : ℕ) :
    0 < hermitianSphereMass a j := by
  rw [hermitianSphereMass_def]
  positivity

/-- The sphere factor vanishes at a nonpositive input, where the real half-integer power
`a ^ (j + 1 / 2)` is `0`. -/
theorem hermitianSphereMass_eq_zero_of_nonpos {a : ℝ} (ha : a ≤ 0) (j : ℕ) :
    hermitianSphereMass a j = 0 := by
  have hpow : a ^ ((j : ℝ) + 1 / 2) = 0 := by
    rcases ha.lt_or_eq with ha | rfl
    · rw [rpow_def_of_neg ha, add_mul, div_mul_eq_mul_div, one_mul, cos_add_pi_div_two,
        sin_nat_mul_pi, neg_zero, mul_zero]
    · exact zero_rpow (by positivity)
  rw [hermitianSphereMass_def, hpow, zero_mul, div_zero]

/-- The archimedean factor of a frame extending rank `k` to rank `r`. For level `N`, the
normalization `q` is `N ^ k`. -/
noncomputable def hermitianFrameMass (a q : ℝ) (k r : ℕ) : ℝ :=
  q * ∏ j ∈ Ico k r, hermitianSphereMass a j

/-- The frame factor in terms of the sphere factors for ranks `k + 1` through `r`. -/
theorem hermitianFrameMass_def (a q : ℝ) (k r : ℕ) :
    hermitianFrameMass a q k r = q * ∏ j ∈ Ico k r, hermitianSphereMass a j := (rfl)

/-- With no ranks to add, the frame factor is just the level normalization. -/
@[simp] theorem hermitianFrameMass_self (a q : ℝ) (k : ℕ) :
    hermitianFrameMass a q k k = q := by
  simp [hermitianFrameMass_def]

/-- Extending a frame by one rank adds the sphere factor at rank `r + 1`. -/
theorem hermitianFrameMass_succ (a q : ℝ) {k r : ℕ} (h : k ≤ r) :
    hermitianFrameMass a q k (r + 1) = hermitianFrameMass a q k r * hermitianSphereMass a r := by
  simp only [hermitianFrameMass_def, prod_Ico_succ_top h, mul_assoc]

/-- The frame factor is nonnegative when its level normalization is nonnegative. -/
theorem hermitianFrameMass_nonneg (a : ℝ) {q : ℝ} (hq : 0 ≤ q) (k r : ℕ) :
    0 ≤ hermitianFrameMass a q k r := by
  rw [hermitianFrameMass_def]
  refine mul_nonneg hq (prod_nonneg fun j _ ↦ ?_)
  rcases le_or_gt a 0 with ha | ha
  · exact (hermitianSphereMass_eq_zero_of_nonpos ha j).ge
  · exact (hermitianSphereMass_pos ha j).le

/-- When the placewise factors have geometric mean `D`, the product of the sphere masses
is the reciprocal of the archimedean multiplier in the consecutive genus mass formula. -/
theorem prod_hermitianSphereMass {ι : Type*} [Fintype ι] {a : ι → ℝ} {D : ℝ}
    (ha : ∀ v, 0 ≤ a v) (hD : 0 ≤ D) (hprod : (∏ v, a v) = D ^ Fintype.card ι) (j : ℕ) :
    (∏ v, hermitianSphereMass (a v) j) =
      ((2 * π) ^ (j + 1) / (D ^ ((j : ℝ) + 1 / 2) * j.factorial)) ^ Fintype.card ι := by
  simp only [hermitianSphereMass_def, prod_div_distrib, prod_mul_distrib, prod_const, card_univ]
  rw [finsetProd_rpow _ _ (fun v _ ↦ ha v), hprod,
    ← rpow_natCast_mul hD, mul_comm (Fintype.card ι : ℝ), rpow_mul_natCast hD, div_pow]
  simp only [mul_pow]

/-- When the placewise factors have geometric mean `D`, the product of the frame factors is the
power of the frame factor at `D`. -/
theorem prod_hermitianFrameMass_eq_pow {ι : Type*} [Fintype ι] {a : ι → ℝ} {D : ℝ}
    (ha : ∀ v, 0 ≤ a v) (hD : 0 ≤ D) (hprod : ∏ v, a v = D ^ Fintype.card ι) (q : ℝ)
    (k r : ℕ) :
    ∏ v, hermitianFrameMass (a v) q k r = hermitianFrameMass D q k r ^ Fintype.card ι := by
  simp only [hermitianFrameMass_def, prod_mul_distrib, prod_const, card_univ, mul_pow]
  rw [prod_comm, ← prod_pow]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  rw [prod_hermitianSphereMass ha hD hprod, hermitianSphereMass_def]

/-- Multiply the consecutive mass ratios from `k` to `r` and cancel the sphere factors.
The remaining product consists of the Euler factors `L j` at ranks `j + 1`. -/
theorem prod_hermitianFrameMass_mul_eq_of_mass_ratios {ι : Type*} [Fintype ι]
    {a : ι → ℝ} {D q : ℝ} {k r : ℕ} {mass L : ℕ → ℝ} (hkr : k ≤ r)
    (ha : ∀ v, 0 ≤ a v) (hD : 0 < D) (hprod : (∏ v, a v) = D ^ Fintype.card ι)
    (hratio : ∀ j ∈ Ico k r, mass (j + 1) = mass j *
      (D ^ ((j : ℝ) + 1 / 2) * j.factorial / (2 * π) ^ (j + 1)) ^ Fintype.card ι * L j) :
    (∏ v, hermitianFrameMass (a v) q k r) * mass r =
      q ^ Fintype.card ι * mass k * ∏ j ∈ Ico k r, L j := by
  have hcancel (j : ℕ) : (∏ v, hermitianSphereMass (a v) j) *
      (D ^ ((j : ℝ) + 1 / 2) * j.factorial / (2 * π) ^ (j + 1)) ^ Fintype.card ι = 1 := by
    have hπ : (2 * π) ^ (j + 1) ≠ 0 := by positivity
    have hd : D ^ ((j : ℝ) + 1 / 2) * j.factorial ≠ 0 := by positivity
    rw [prod_hermitianSphereMass ha hD.le hprod, ← mul_pow, div_mul_div_comm,
      mul_comm _ ((2 * π) ^ (j + 1)), div_self (mul_ne_zero hπ hd), one_pow]
  have htel (l : ℕ) (hkl : k ≤ l) (hl : l ≤ r) :
      (∏ j ∈ Ico k l, ∏ v, hermitianSphereMass (a v) j) * mass l =
        mass k * ∏ j ∈ Ico k l, L j := by
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ j hkj ih =>
      have hj : j ∈ Ico k r := mem_Ico.mpr ⟨hkj, by omega⟩
      rw [prod_Ico_succ_top hkj, prod_Ico_succ_top hkj, hratio j hj]
      calc
        _ = ((∏ i ∈ Ico k j, ∏ v, hermitianSphereMass (a v) i) * mass j) *
              ((∏ v, hermitianSphereMass (a v) j) *
                (D ^ ((j : ℝ) + 1 / 2) * j.factorial / (2 * π) ^ (j + 1)) ^ Fintype.card ι) * L j :=
          by ring
        _ = _ := by rw [hcancel, mul_one, ih (by omega), ← mul_assoc]
  simp only [hermitianFrameMass_def, prod_mul_distrib, prod_const, card_univ]
  rw [prod_comm, mul_assoc, htel r hkr le_rfl, ← mul_assoc]

end TauCeti
