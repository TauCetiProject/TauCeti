/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.Alternating
public import TauCeti.Algebra.MvPolynomial.Laurent.Denominator

import Mathlib.Tactic.FinCases

/-!
# Denominator vectors along the rank-two Laurent recurrence

Let `X : ℕ → LaurentRing D (Fin 2)` start at the two variables, `X 0 = x₀` and `X 1 = x₁`, and
satisfy the alternating exchange recurrence

`X m * X (m + 2) = u • X (m + 1) ^ (if Even m then b else c) + v`

with unit coefficients `u` and `v`. If `4 ≤ b * c`, every term `X (n + 2)` is nonzero, its
denominator vector is exactly `(rankTwoDenom b c 1 c n, rankTwoDenom b c 0 1 n)`, and its reduced
numerator has a unit constant term. Since the second denominator coordinate is strictly increasing
along the odd terms, the odd-indexed terms are pairwise distinct.

## Main results

* `TauCeti.LaurentRing.denominatorVector_and_isUnit_constantCoeff_of_rankTwoRecurrence`: exact
  denominator vectors and unit numerator constant terms for the recurrence with `4 ≤ b * c`.
* `TauCeti.LaurentRing.injective_odd_of_rankTwoRecurrence`: the odd-indexed terms are pairwise
  distinct.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §5.
-/

public section

noncomputable section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {D : Type*} [CommSemiring D] [NoZeroDivisors D] [Nontrivial D]

private def rankTwoVec (b c : ℕ) (n : ℕ) : Fin 2 →₀ ℤ :=
  Finsupp.single 0 (rankTwoDenom b c 1 c n) + Finsupp.single 1 (rankTwoDenom b c 0 1 n)

private def rankTwoNatVec (b c : ℕ) (n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (rankTwoDenom b c 1 c n).toNat +
    Finsupp.single 1 (rankTwoDenom b c 0 1 n).toNat

private theorem rankTwoVec_zero (b c : ℕ) : rankTwoVec b c 0 = Finsupp.single 0 1 := by
  ext i
  fin_cases i <;> simp [rankTwoVec]

private theorem rankTwoVec_one (b c : ℕ) :
    rankTwoVec b c 1 = (c : ℤ) • Finsupp.single 0 1 + Finsupp.single 1 1 := by
  ext i
  fin_cases i <;> simp [rankTwoVec]

private theorem rankTwoVec_add_two (b c n : ℕ) :
    rankTwoVec b c (n + 2) =
      ((if Even n then (b : ℤ) else (c : ℤ)) • rankTwoVec b c (n + 1)) - rankTwoVec b c n := by
  ext i
  fin_cases i <;> simp only [rankTwoVec, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.add_apply,
    smul_eq_mul, rankTwoDenom_add_two] <;> by_cases h : Even n <;> simp [h]

private theorem mapRange_rankTwoNatVec {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : 4 ≤ b * c)
    (n : ℕ) :
    (rankTwoNatVec b c n).mapRange Nat.cast Nat.cast_zero = rankTwoVec b c n := by
  have h1 := rankTwoDenom_first_pos (b := (b : ℤ)) (c := (c : ℤ)) (by omega)
    (by exact_mod_cast hbc) n
  have h2 := rankTwoDenom_second_nonneg (b := (b : ℤ)) (c := (c : ℤ)) (by omega)
    (by exact_mod_cast hbc) n
  ext i
  fin_cases i <;> simp [rankTwoNatVec, rankTwoVec] <;> omega

private theorem rankTwoNatVec_ne_zero {b c : ℕ} (hc : 1 ≤ c) (hbc : 4 ≤ b * c)
    (n : ℕ) : rankTwoNatVec b c n ≠ 0 := by
  have h1 := rankTwoDenom_first_pos (b := (b : ℤ)) (c := (c : ℤ)) (by omega)
    (by exact_mod_cast hbc) n
  intro h
  have h0 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) h
  simp only [rankTwoNatVec, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, Finsupp.zero_apply] at h0
  omega

omit [NoZeroDivisors D] in
private theorem rankTwo_base_zero {b c : ℕ} (hb : 1 ≤ b) {X : ℕ → LaurentRing D (Fin 2)}
    (hX0 : X 0 = LaurentRing.X 0) (hX1 : X 1 = LaurentRing.X 1)
    (hrec0 : ∃ u v : Dˣ, X 0 * X 2 = (u : D) • X 1 ^ b + (v : D) • 1) :
    X 2 ≠ 0 ∧ LaurentRing.denominatorVector (X 2) = rankTwoVec b c 0 ∧
      IsUnit (MvPolynomial.constantCoeff (LaurentRing.reducedNumerator (X 2))) := by
  obtain ⟨u, v, huv⟩ := hrec0
  let N : MvPolynomial (Fin 2) D := (u : D) • (MvPolynomial.X 1) ^ b + (v : D) • 1
  have hcc : MvPolynomial.constantCoeff N = (v : D) := by
    simp [N, MvPolynomial.constantCoeff_X, Nat.ne_of_gt hb]
  have hucc : IsUnit (MvPolynomial.constantCoeff N) := hcc ▸ v.isUnit
  have hN0 : N ≠ 0 := fun h ↦ hucc.ne_zero (by rw [h, map_zero])
  have hNX : ∀ i, ¬ MvPolynomial.X i ∣ N :=
    MvPolynomial.not_X_dvd_of_constantCoeff_ne_zero hucc.ne_zero
  have hX2 : X 2 = MvPolynomial.toLaurent N * single (-rankTwoVec b c 0) (1 : D) := by
    have hmul := congrArg (· * single (-Finsupp.single (0 : Fin 2) 1) (1 : D)) huv
    rw [mul_right_comm, hX0, LaurentRing.X_def, single_mul_single, add_neg_cancel, mul_one,
      ← one_def, one_mul, hX1, ← MvPolynomial.toLaurent_X, ← map_pow,
      ← map_one MvPolynomial.toLaurent, ← map_smul, ← map_smul, ← map_add] at hmul
    simpa only [rankTwoVec_zero] using hmul
  obtain ⟨hd, hN⟩ :=
    LaurentRing.eq_denominatorVector_and_reducedNumerator_of_eq_toLaurent_mul_single hN0 hNX hX2
  refine ⟨?_, hd.symm, hN ▸ hucc⟩
  intro h0
  rw [h0] at hX2
  have hmul := congrArg (· * single (rankTwoVec b c 0) (1 : D)) hX2
  simp only [zero_mul, mul_assoc, single_mul_single, neg_add_cancel, mul_one, ← one_def] at hmul
  exact hN0 (MvPolynomial.toLaurent_eq_zero.mp hmul.symm)

omit [NoZeroDivisors D] in
private theorem rankTwo_base_one {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : 4 ≤ b * c)
    {X : ℕ → LaurentRing D (Fin 2)} (hX1 : X 1 = LaurentRing.X 1)
    (hrec1 : ∃ u v : Dˣ, X 1 * X 3 = (u : D) • X 2 ^ c + (v : D) • 1)
    (h2 : X 2 ≠ 0 ∧ LaurentRing.denominatorVector (X 2) = rankTwoVec b c 0 ∧
      IsUnit (MvPolynomial.constantCoeff (LaurentRing.reducedNumerator (X 2)))) :
    X 3 ≠ 0 ∧ LaurentRing.denominatorVector (X 3) = rankTwoVec b c 1 ∧
      IsUnit (MvPolynomial.constantCoeff (LaurentRing.reducedNumerator (X 3))) := by
  obtain ⟨u, v, huv⟩ := hrec1
  let N₂ := LaurentRing.reducedNumerator (X 2)
  have hX2_fac : X 2 = MvPolynomial.toLaurent N₂ * single (-rankTwoVec b c 0) (1 : D) := by
    simpa only [N₂, h2.2.1] using (LaurentRing.eq_toLaurent_reducedNumerator_mul_single (X 2))
  let e : Fin 2 →₀ ℕ := c • rankTwoNatVec b c 0
  have he_ne : e ≠ 0 := by
    intro h0
    exact rankTwoNatVec_ne_zero hc hbc 0 ((smul_eq_zero.mp h0).resolve_left (by omega))
  have he_cast : e.mapRange Nat.cast Nat.cast_zero = (c : ℤ) • rankTwoVec b c 0 := by
    rw [← mapRange_rankTwoNatVec hb hc hbc 0]
    ext i
    simp [e]
  let N₃ : MvPolynomial (Fin 2) D := (u : D) • N₂ ^ c + (v : D) • MvPolynomial.monomial e 1
  have hcc : MvPolynomial.constantCoeff N₃ = (u : D) * (MvPolynomial.constantCoeff N₂) ^ c := by
    simp [N₃, MvPolynomial.constantCoeff_monomial, he_ne]
  have hucc : IsUnit (MvPolynomial.constantCoeff N₃) := hcc ▸ u.isUnit.mul (h2.2.2.pow c)
  have hN0 : N₃ ≠ 0 := fun h ↦ hucc.ne_zero (by rw [h, map_zero])
  have hNX : ∀ i, ¬ MvPolynomial.X i ∣ N₃ :=
    MvPolynomial.not_X_dvd_of_constantCoeff_ne_zero hucc.ne_zero
  have hX3 : X 3 = MvPolynomial.toLaurent N₃ * single (-rankTwoVec b c 1) (1 : D) := by
    have hmul := congrArg (· * single ((c : ℤ) • rankTwoVec b c 0) (1 : D)) huv
    have hlhs : X 1 * X 3 * single ((c : ℤ) • rankTwoVec b c 0) 1 =
        X 3 * single (rankTwoVec b c 1) 1 := by
      rw [hX1, LaurentRing.X_def, mul_right_comm, single_mul_single, one_mul, mul_comm _ (X 3),
        rankTwoVec_one, rankTwoVec_zero, add_comm]
    rw [hlhs, add_mul, smul_mul_assoc, LaurentRing.pow_mul_single_eq_toLaurent_pow hX2_fac,
      smul_mul_assoc, one_mul,
      ← he_cast, ← MvPolynomial.toLaurent_monomial, ← map_smul, ← map_smul, ← map_add]
      at hmul
    have hmul' := congrArg (· * single (-rankTwoVec b c 1) (1 : D)) hmul
    simpa only [mul_assoc, single_mul_single, add_neg_cancel, mul_one, ← one_def] using hmul'
  obtain ⟨hd, hN⟩ :=
    LaurentRing.eq_denominatorVector_and_reducedNumerator_of_eq_toLaurent_mul_single hN0 hNX hX3
  refine ⟨?_, hd.symm, hN ▸ hucc⟩
  intro h0
  rw [h0] at hX3
  have hmul := congrArg (· * single (rankTwoVec b c 1) (1 : D)) hX3
  simp only [zero_mul, mul_assoc, single_mul_single, neg_add_cancel, mul_one, ← one_def] at hmul
  exact hN0 (MvPolynomial.toLaurent_eq_zero.mp hmul.symm)

omit [NoZeroDivisors D] in
private theorem rankTwo_step_rhs {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : 4 ≤ b * c) (n : ℕ)
    {X : ℕ → LaurentRing D (Fin 2)} {u v : Dˣ}
    (huv : X (n + 2) * X (n + 4) = (u : D) • X (n + 3) ^ (if Even n then b else c) + (v : D) • 1)
    (hn : LaurentRing.denominatorVector (X (n + 2)) = rankTwoVec b c n)
    (hn1 : LaurentRing.denominatorVector (X (n + 3)) = rankTwoVec b c (n + 1) ∧
      IsUnit (MvPolynomial.constantCoeff (LaurentRing.reducedNumerator (X (n + 3))))) :
    ∃ R : MvPolynomial (Fin 2) D, IsUnit (MvPolynomial.constantCoeff R) ∧ R ≠ 0 ∧
      MvPolynomial.toLaurent (LaurentRing.reducedNumerator (X (n + 2))) *
        (X (n + 4) * single (rankTwoVec b c (n + 2)) 1) = MvPolynomial.toLaurent R := by
  let m : ℕ := if Even n then b else c
  let N₀ := LaurentRing.reducedNumerator (X (n + 2))
  let N₁ := LaurentRing.reducedNumerator (X (n + 3))
  have hfac0 : X (n + 2) = MvPolynomial.toLaurent N₀ * single (-rankTwoVec b c n) (1 : D) := by
    simpa only [N₀, hn] using (LaurentRing.eq_toLaurent_reducedNumerator_mul_single (X (n + 2)))
  have hfac1 :
      X (n + 3) = MvPolynomial.toLaurent N₁ * single (-rankTwoVec b c (n + 1)) (1 : D) := by
    simpa only [N₁, hn1.1] using (LaurentRing.eq_toLaurent_reducedNumerator_mul_single (X (n + 3)))
  let e : Fin 2 →₀ ℕ := m • rankTwoNatVec b c (n + 1)
  have he_ne : e ≠ 0 := by
    have hm_pos : 1 ≤ m := by by_cases h : Even n <;> simp [m, h, hb, hc]
    exact fun h0 ↦
      rankTwoNatVec_ne_zero hc hbc (n + 1) ((smul_eq_zero.mp h0).resolve_left (by omega))
  have he_cast : e.mapRange Nat.cast Nat.cast_zero = (m : ℤ) • rankTwoVec b c (n + 1) := by
    rw [← mapRange_rankTwoNatVec hb hc hbc (n + 1)]
    ext i; simp [e]
  let R : MvPolynomial (Fin 2) D := (u : D) • N₁ ^ m + (v : D) • MvPolynomial.monomial e 1
  have huccR : IsUnit (MvPolynomial.constantCoeff R) := by
    have hccR : MvPolynomial.constantCoeff R = (u : D) * (MvPolynomial.constantCoeff N₁) ^ m := by
      simp [R, MvPolynomial.constantCoeff_monomial, he_ne]
    exact hccR ▸ u.isUnit.mul (hn1.2.pow m)
  refine ⟨R, huccR, fun h ↦ huccR.ne_zero (by rw [h, map_zero]), ?_⟩
  have hmul := congrArg (· * single ((m : ℤ) • rankTwoVec b c (n + 1)) (1 : D)) huv
  have hdsum : -rankTwoVec b c n + (m : ℤ) • rankTwoVec b c (n + 1) = rankTwoVec b c (n + 2) := by
    rw [rankTwoVec_add_two]
    have hm_eq : (m : ℤ) = if Even n then (b : ℤ) else (c : ℤ) := by
      by_cases h : Even n <;> simp [m, h]
    rw [← hm_eq]; abel
  have hlhs : X (n + 2) * X (n + 4) * single ((m : ℤ) • rankTwoVec b c (n + 1)) 1 =
      MvPolynomial.toLaurent N₀ * (X (n + 4) * single (rankTwoVec b c (n + 2)) 1) := by
    rw [hfac0, mul_assoc (MvPolynomial.toLaurent N₀),
      mul_comm (single (-rankTwoVec b c n) (1 : D)) (X (n + 4)),
      mul_assoc (MvPolynomial.toLaurent N₀), mul_assoc (X (n + 4)),
      single_mul_single, mul_one, hdsum]
  rw [hlhs, add_mul, smul_mul_assoc, LaurentRing.pow_mul_single_eq_toLaurent_pow hfac1,
    smul_mul_assoc, one_mul,
    ← he_cast, ← MvPolynomial.toLaurent_monomial, ← map_smul, ← map_smul, ← map_add]
    at hmul
  exact hmul

private theorem rankTwo_step {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : 4 ≤ b * c) (n : ℕ)
    {X : ℕ → LaurentRing D (Fin 2)}
    (hrec : ∃ u v : Dˣ, X (n + 2) * X (n + 4) =
      (u : D) • X (n + 3) ^ (if Even n then b else c) + (v : D) • 1)
    (hn : X (n + 2) ≠ 0 ∧ LaurentRing.denominatorVector (X (n + 2)) = rankTwoVec b c n ∧
      IsUnit (MvPolynomial.constantCoeff (LaurentRing.reducedNumerator (X (n + 2)))))
    (hn1 : X (n + 3) ≠ 0 ∧ LaurentRing.denominatorVector (X (n + 3)) = rankTwoVec b c (n + 1) ∧
      IsUnit (MvPolynomial.constantCoeff (LaurentRing.reducedNumerator (X (n + 3))))) :
    X (n + 4) ≠ 0 ∧ LaurentRing.denominatorVector (X (n + 4)) = rankTwoVec b c (n + 2) ∧
      IsUnit (MvPolynomial.constantCoeff (LaurentRing.reducedNumerator (X (n + 4)))) := by
  obtain ⟨u, v, huv⟩ := hrec
  let N₀ := LaurentRing.reducedNumerator (X (n + 2))
  let q : LaurentRing D (Fin 2) := X (n + 4) * single (rankTwoVec b c (n + 2)) (1 : D)
  obtain ⟨R, huccR, hR0, hqeq⟩ := rankTwo_step_rhs hb hc hbc n huv hn.2.1 hn1.2
  have hN₀0 : MvPolynomial.toLaurent N₀ ≠ 0 :=
    MvPolynomial.toLaurent_ne_zero.mpr (LaurentRing.reducedNumerator_ne_zero_iff.mpr hn.1)
  have hq0 : q ≠ 0 := fun hq ↦ by
    dsimp only [q] at hq
    rw [hq, mul_zero] at hqeq
    exact MvPolynomial.toLaurent_ne_zero.mpr hR0 hqeq.symm
  have hdv_q : LaurentRing.denominatorVector q ≤ 0 := by
    have hdv := congrArg LaurentRing.denominatorVector hqeq
    have hN₀X : ∀ i, ¬ MvPolynomial.X i ∣ N₀ := LaurentRing.not_X_dvd_reducedNumerator hn.1
    rw [LaurentRing.denominatorVector_mul hN₀0 hq0,
      (LaurentRing.denominatorVector_toLaurent_eq_zero_iff
        (LaurentRing.reducedNumerator_ne_zero_iff.mpr hn.1)).mpr hN₀X, zero_add] at hdv
    rw [hdv]
    exact LaurentRing.mem_range_toLaurent_iff_denominatorVector_nonpos.mp
      (AlgHom.mem_range_self _ _)
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).mp
    (LaurentRing.mem_range_toLaurent_iff_denominatorVector_nonpos.mpr hdv_q)
  have hmulQ : N₀ * Q = R := MvPolynomial.toLaurent_injective (by rw [map_mul, hQ, hqeq])
  have huccQ : IsUnit (MvPolynomial.constantCoeff Q) := by
    have hcc := congrArg MvPolynomial.constantCoeff hmulQ
    rw [map_mul] at hcc
    exact isUnit_of_mul_isUnit_right (hcc ▸ huccR)
  have hQ0 : Q ≠ 0 := fun h ↦ huccQ.ne_zero (by rw [h, map_zero])
  have hX4 : X (n + 4) = MvPolynomial.toLaurent Q * single (-rankTwoVec b c (n + 2)) (1 : D) := by
    have hmul := congrArg (· * single (-rankTwoVec b c (n + 2)) (1 : D)) hQ.symm
    simpa only [q, mul_assoc, single_mul_single, add_neg_cancel, mul_one, ← one_def] using hmul
  obtain ⟨hd, hN⟩ :=
    LaurentRing.eq_denominatorVector_and_reducedNumerator_of_eq_toLaurent_mul_single
      hQ0 (MvPolynomial.not_X_dvd_of_constantCoeff_ne_zero huccQ.ne_zero) hX4
  refine ⟨?_, hd.symm, hN ▸ huccQ⟩
  intro h0
  dsimp only [q] at hq0
  rw [h0] at hq0
  exact hq0 (zero_mul _)

/-- For a two-variable Laurent sequence starting at `(X 0, X 1)` and satisfying the alternating
exchange recurrence with `4 ≤ b * c`, every term `X (n + 2)` is nonzero with exact denominator
vector `(rankTwoDenom b c 1 c n, rankTwoDenom b c 0 1 n)` and a unit constant term in its reduced
polynomial numerator. -/
theorem denominatorVector_and_isUnit_constantCoeff_of_rankTwoRecurrence {b c : ℕ}
    (hbc : 4 ≤ b * c) {X : ℕ → LaurentRing D (Fin 2)}
    (hX0 : X 0 = LaurentRing.X 0) (hX1 : X 1 = LaurentRing.X 1)
    (hrec : ∀ m, ∃ u v : Dˣ,
      X m * X (m + 2) = (u : D) • X (m + 1) ^ (if Even m then b else c) + (v : D) • 1) :
    ∀ n : ℕ, X (n + 2) ≠ 0 ∧
      LaurentRing.denominatorVector (X (n + 2)) =
        Finsupp.single 0 (rankTwoDenom b c 1 c n) + Finsupp.single 1 (rankTwoDenom b c 0 1 n) ∧
      IsUnit (MvPolynomial.constantCoeff (LaurentRing.reducedNumerator (X (n + 2))))
  | 0 =>
    have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hbc
    rankTwo_base_zero hb hX0 hX1 (hrec 0)
  | 1 =>
    have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hbc
    have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hbc
    rankTwo_base_one hb hc hbc hX1 (hrec 1) (rankTwo_base_zero hb hX0 hX1 (hrec 0))
  | n + 2 => by
    have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hbc
    have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hbc
    have hn := denominatorVector_and_isUnit_constantCoeff_of_rankTwoRecurrence
      hbc hX0 hX1 hrec n
    have hn1 := denominatorVector_and_isUnit_constantCoeff_of_rankTwoRecurrence
      hbc hX0 hX1 hrec (n + 1)
    have he : Even (n + 2) ↔ Even n := by simp [Nat.even_add]
    exact rankTwo_step hb hc hbc n (by simpa only [he] using hrec (n + 2)) hn hn1

/-- The odd-indexed terms `X (2 * m + 3)` of the alternating rank-two recurrence are pairwise
distinct when `4 ≤ b * c`. -/
theorem injective_odd_of_rankTwoRecurrence {b c : ℕ} (hbc : 4 ≤ b * c)
    {X : ℕ → LaurentRing D (Fin 2)} (hX0 : X 0 = LaurentRing.X 0) (hX1 : X 1 = LaurentRing.X 1)
    (hrec : ∀ m, ∃ u v : Dˣ,
      X m * X (m + 2) = (u : D) • X (m + 1) ^ (if Even m then b else c) + (v : D) • 1) :
    Function.Injective fun m ↦ X (2 * m + 3) := by
  intro m₁ m₂ hm
  have hdv := congrArg (fun p ↦ LaurentRing.denominatorVector p 1) hm
  have h1 := (denominatorVector_and_isUnit_constantCoeff_of_rankTwoRecurrence
    hbc hX0 hX1 hrec (2 * m₁ + 1)).2.1
  have h2 := (denominatorVector_and_isUnit_constantCoeff_of_rankTwoRecurrence
    hbc hX0 hX1 hrec (2 * m₂ + 1)).2.1
  rw [h1, h2] at hdv
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at hdv
  exact (strictMono_rankTwoDenom_second_odd (b := (b : ℤ)) (c := (c : ℤ))
    (by exact_mod_cast hbc)).injective hdv


end TauCeti.LaurentRing
