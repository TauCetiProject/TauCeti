/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Basic
public import TauCeti.Algebra.Cluster.Seed.Denominator
public import TauCeti.Algebra.Cluster.Seed.Normalized

import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Cluster.ExchangeMatrix.RankTwo.Basic

/-!
# Finite-type cluster seeds have 2-finite exchange matrices

For a degree-one cluster seed over a commutative ring in a field, if some reachable exchange
matrix has an off-diagonal entry product `|b_{ij} b_{ji}| ≥ 4`, alternating mutations in the
directions `i` and `j` produce an infinite sequence of cluster variables with strictly increasing
denominator vectors and unit constant terms in the reduced numerators. Consequently, every
admissible degree-one seed with finitely many cluster variables — in particular every binary seed
over `ℤ` and every normalized binomial seed over `ℤ[P]` — has a 2-finite exchange matrix across
its entire mutation class.

## Main results

* `TauCeti.Seed.rankTwoDenom`: the alternating rank-two denominator recurrence.
* `TauCeti.Seed.denominatorVector_and_isUnit_constantCoeff_of_rankTwoRecurrence`: exact
  denominator vectors and unit numerator constant terms for two-variable Laurent recurrences with
  `4 ≤ b * c`.
* `TauCeti.Seed.infinite_clusterVariables_of_four_le_abs_mul`: an entry product of absolute value
  at least four forces infinitely many cluster variables.
* `TauCeti.Seed.forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables` and
  `TauCeti.Seed.isTwoFinite_diagram_of_finite_clusterVariables`: finite-type seeds are 2-finite.
* `TauCeti.Seed.forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables_of_isBinary`
  and `TauCeti.Seed.isTwoFinite_diagram_of_finite_clusterVariables_of_isBinary`: binary seeds over
  `ℤ` with finitely many cluster variables are 2-finite.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), Theorem 1.4, Theorem 1.8, and §5.
-/

public section

noncomputable section

open AddMonoidAlgebra

namespace TauCeti.Seed

/-! ### Alternating rank-two denominator recurrence -/

section RankTwoRecurrence

/-- The integer recurrence `d_{n+2} = (if Even n then b else c) * d_{n+1} - d_n` governing the
denominator vectors along alternating mutations in two directions. -/
def rankTwoDenom (b c x₀ x₁ : ℤ) : ℕ → ℤ
  | 0 => x₀
  | 1 => x₁
  | n + 2 =>
    (if Even n then b else c) * rankTwoDenom b c x₀ x₁ (n + 1) - rankTwoDenom b c x₀ x₁ n

@[simp]
theorem rankTwoDenom_zero (b c x₀ x₁ : ℤ) : rankTwoDenom b c x₀ x₁ 0 = x₀ :=
  (rfl)

@[simp]
theorem rankTwoDenom_one (b c x₀ x₁ : ℤ) : rankTwoDenom b c x₀ x₁ 1 = x₁ :=
  (rfl)

@[simp]
theorem rankTwoDenom_add_two (b c x₀ x₁ : ℤ) (n : ℕ) :
    rankTwoDenom b c x₀ x₁ (n + 2) =
      (if Even n then b else c) * rankTwoDenom b c x₀ x₁ (n + 1) - rankTwoDenom b c x₀ x₁ n :=
  (rfl)

/-- Stepping by four turns the alternating recurrence into a constant-coefficient linear
recurrence with multiplier `b * c - 2`. -/
theorem rankTwoDenom_add_four (b c x₀ x₁ : ℤ) (n : ℕ) :
    rankTwoDenom b c x₀ x₁ (n + 4) =
      (b * c - 2) * rankTwoDenom b c x₀ x₁ (n + 2) - rankTwoDenom b c x₀ x₁ n := by
  by_cases h : Even n <;> simp [rankTwoDenom_add_two, Nat.even_add_one, h] <;> ring

private theorem rankTwoDenom_even_step (b c x₀ x₁ : ℤ) (m : ℕ) :
    rankTwoDenom b c x₀ x₁ (2 * (m + 2)) =
      (b * c - 2) * rankTwoDenom b c x₀ x₁ (2 * (m + 1)) - rankTwoDenom b c x₀ x₁ (2 * m) :=
  rankTwoDenom_add_four b c x₀ x₁ (2 * m)

private theorem rankTwoDenom_odd_step (b c x₀ x₁ : ℤ) (m : ℕ) :
    rankTwoDenom b c x₀ x₁ (2 * (m + 2) + 1) =
      (b * c - 2) * rankTwoDenom b c x₀ x₁ (2 * (m + 1) + 1) -
        rankTwoDenom b c x₀ x₁ (2 * m + 1) :=
  rankTwoDenom_add_four b c x₀ x₁ (2 * m + 1)

private theorem nonneg_mono_of_sub_recurrence {f : ℕ → ℤ} {k : ℤ} (hk : 2 ≤ k)
    (h0 : 0 ≤ f 0) (h01 : f 0 ≤ f 1) (hrec : ∀ m, f (m + 2) = k * f (m + 1) - f m) :
    ∀ m, 0 ≤ f m ∧ f m ≤ f (m + 1)
  | 0 => ⟨h0, h01⟩
  | m + 1 => by
    obtain ⟨hm, hm1⟩ := nonneg_mono_of_sub_recurrence hk h0 h01 hrec m
    have hm1_nn : 0 ≤ f (m + 1) := hm.trans hm1
    have hstep : f (m + 2) - f (m + 1) = (k - 2) * f (m + 1) + (f (m + 1) - f m) := by
      rw [hrec m]
      ring
    have hdiff : 0 ≤ f (m + 2) - f (m + 1) := by
      rw [hstep]
      exact add_nonneg (mul_nonneg (by omega) hm1_nn) (sub_nonneg.mpr hm1)
    exact ⟨hm1_nn, sub_nonneg.mp hdiff⟩

private theorem strictMono_nonneg_of_sub_recurrence {f : ℕ → ℤ} {k : ℤ} (hk : 2 ≤ k)
    (h0 : 0 ≤ f 0) (h01 : f 0 < f 1) (hrec : ∀ m, f (m + 2) = k * f (m + 1) - f m) :
    ∀ m, 0 ≤ f m ∧ f m < f (m + 1)
  | 0 => ⟨h0, h01⟩
  | m + 1 => by
    obtain ⟨hm, hm1⟩ := strictMono_nonneg_of_sub_recurrence hk h0 h01 hrec m
    have hm1_nn : 0 ≤ f (m + 1) := hm.trans hm1.le
    have hstep : f (m + 2) - f (m + 1) = (k - 2) * f (m + 1) + (f (m + 1) - f m) := by
      rw [hrec m]
      ring
    have hdiff : 0 < f (m + 2) - f (m + 1) := by
      rw [hstep]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) hm1_nn) (sub_pos.mpr hm1)
    exact ⟨hm1_nn, sub_pos.mp hdiff⟩

/-- When `1 ≤ c` and `4 ≤ b * c`, the first coordinate of the rank-two denominator
recurrence stays strictly positive. -/
theorem rankTwoDenom_first_pos {b c : ℤ} (hc : 1 ≤ c) (hbc : 4 ≤ b * c) (n : ℕ) :
    0 < rankTwoDenom b c 1 c n := by
  have _hb : 1 ≤ b := by nlinarith
  have h2 : rankTwoDenom b c 1 c 2 = b * c - 1 := by
    simp [rankTwoDenom]
  have h3 : rankTwoDenom b c 1 c 3 = c * (b * c - 1) - c := by
    simp [rankTwoDenom, Nat.not_even_one]
  have heven : ∀ m, 0 ≤ rankTwoDenom b c 1 c (2 * m) ∧
      rankTwoDenom b c 1 c (2 * m) ≤ rankTwoDenom b c 1 c (2 * (m + 1)) :=
    nonneg_mono_of_sub_recurrence (by omega) zero_le_one
      (by simp only [mul_zero, mul_one, rankTwoDenom_zero, h2]; nlinarith)
      (rankTwoDenom_even_step b c 1 c)
  have hodd : ∀ m, 0 ≤ rankTwoDenom b c 1 c (2 * m + 1) ∧
      rankTwoDenom b c 1 c (2 * m + 1) ≤ rankTwoDenom b c 1 c (2 * (m + 1) + 1) :=
    nonneg_mono_of_sub_recurrence (by omega) (by simp; omega)
      (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; nlinarith)
      (rankTwoDenom_odd_step b c 1 c)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · induction m with
    | zero => simp
    | succ m ih => exact ih.trans_le (heven m).2
  · induction m with
    | zero => simp; omega
    | succ m ih => exact ih.trans_le (hodd m).2

/-- When `1 ≤ b` and `4 ≤ b * c`, the second coordinate of the rank-two denominator
recurrence stays nonnegative. -/
theorem rankTwoDenom_second_nonneg {b c : ℤ} (hb : 1 ≤ b) (hbc : 4 ≤ b * c)
    (n : ℕ) : 0 ≤ rankTwoDenom b c 0 1 n := by
  have h2 : rankTwoDenom b c 0 1 2 = b := by
    simp [rankTwoDenom]
  have h3 : rankTwoDenom b c 0 1 3 = c * b - 1 := by
    simp [rankTwoDenom, Nat.not_even_one]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact (nonneg_mono_of_sub_recurrence (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m))
      (k := b * c - 2) (by omega) (by simp)
      (by simp only [mul_zero, mul_one, rankTwoDenom_zero, h2]; omega)
      (rankTwoDenom_even_step b c 0 1) m).1
  · exact (strictMono_nonneg_of_sub_recurrence (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1))
      (k := b * c - 2) (by omega) (by simp)
      (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; linarith)
      (rankTwoDenom_odd_step b c 0 1) m).1

/-- When `4 ≤ b * c`, the odd subsequence of the second denominator coordinate is strictly
increasing. -/
theorem strictMono_rankTwoDenom_second_odd {b c : ℤ} (hbc : 4 ≤ b * c) :
    StrictMono fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1) := by
  have h3 : rankTwoDenom b c 0 1 3 = c * b - 1 := by
    simp [rankTwoDenom, Nat.not_even_one]
  have hstep := strictMono_nonneg_of_sub_recurrence
    (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1))
    (k := b * c - 2) (by omega) (by simp)
    (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; linarith)
    (rankTwoDenom_odd_step b c 0 1)
  exact strictMono_nat_of_lt_succ fun m ↦ (hstep m).2

end RankTwoRecurrence

/-! ### Two-variable Laurent recurrence -/

section LaurentRecurrence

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

private theorem rankTwoNatVec_ne_zero {b c : ℕ} (_hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : 4 ≤ b * c)
    (n : ℕ) : rankTwoNatVec b c n ≠ 0 := by
  have h1 := rankTwoDenom_first_pos (b := (b : ℤ)) (c := (c : ℤ)) (by omega)
    (by exact_mod_cast hbc) n
  intro h
  have h0 := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) h
  simp only [rankTwoNatVec, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, Finsupp.zero_apply] at h0
  omega

omit [NoZeroDivisors D] [Nontrivial D] in
private theorem toLaurent_smul_eq (u : D) (p : MvPolynomial (Fin 2) D) :
    u • MvPolynomial.toLaurent p = MvPolynomial.toLaurent (u • p) :=
  (map_smul MvPolynomial.toLaurent u p).symm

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
      ← map_one MvPolynomial.toLaurent, toLaurent_smul_eq, toLaurent_smul_eq, ← map_add] at hmul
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
    exact rankTwoNatVec_ne_zero hb hc hbc 0 ((smul_eq_zero.mp h0).resolve_left (by omega))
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
    have hp : (single (-rankTwoVec b c 0) (1 : D)) ^ c * single ((c : ℤ) • rankTwoVec b c 0) 1 =
        1 := by
      rw [single_pow, one_pow, single_mul_single, mul_one, smul_neg, ← natCast_zsmul,
        neg_add_cancel, one_def]
    have hpow2 :
        X 2 ^ c * single ((c : ℤ) • rankTwoVec b c 0) 1 = MvPolynomial.toLaurent (N₂ ^ c) := by
      rw [hX2_fac, mul_pow, mul_assoc, hp, mul_one, map_pow]
    have hlhs : X 1 * X 3 * single ((c : ℤ) • rankTwoVec b c 0) 1 =
        X 3 * single (rankTwoVec b c 1) 1 := by
      rw [hX1, LaurentRing.X_def, mul_right_comm, single_mul_single, one_mul, mul_comm _ (X 3),
        rankTwoVec_one, rankTwoVec_zero, add_comm]
    rw [hlhs, add_mul, smul_mul_assoc, hpow2, smul_mul_assoc, one_mul,
      ← he_cast, ← MvPolynomial.toLaurent_monomial, toLaurent_smul_eq, toLaurent_smul_eq, ← map_add]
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
      rankTwoNatVec_ne_zero hb hc hbc (n + 1) ((smul_eq_zero.mp h0).resolve_left (by omega))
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
  have hp : (single (-rankTwoVec b c (n + 1)) (1 : D)) ^ m *
      single ((m : ℤ) • rankTwoVec b c (n + 1)) 1 = 1 := by
    rw [single_pow, one_pow, single_mul_single, mul_one, smul_neg, ← natCast_zsmul,
      neg_add_cancel, one_def]
  have hpow1 : X (n + 3) ^ m * single ((m : ℤ) • rankTwoVec b c (n + 1)) 1 =
      MvPolynomial.toLaurent (N₁ ^ m) := by
    rw [hfac1, mul_pow, mul_assoc, hp, mul_one, map_pow]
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
  rw [hlhs, add_mul, smul_mul_assoc, hpow1, smul_mul_assoc, one_mul,
    ← he_cast, ← MvPolynomial.toLaurent_monomial, toLaurent_smul_eq, toLaurent_smul_eq, ← map_add]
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

end LaurentRecurrence

/-! ### Infinite cluster variables from non-2-finite entry products -/

section InfiniteClusterVariables

variable {𝕂 R I K F : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I] [DecidableEq I]
  [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Field F] [Algebra R F]

private def altDir (i j : K) (m : ℕ) : K := if Even m then i else j

omit [DecidableEq K] in
private theorem altDir_succ_ne (i j : K) (hij : i ≠ j) (m : ℕ) :
    altDir i j (m + 1) ≠ altDir i j m := by
  by_cases hm : Even m <;> simp [altDir, Nat.even_add, hm, hij, hij.symm]

omit [DecidableEq K] in
private theorem altDir_add_two (i j : K) (m : ℕ) : altDir i j (m + 2) = altDir i j m := by
  simp [altDir, Nat.even_add]

private def altWord (i j : K) : ℕ → List K
  | 0 => []
  | m + 1 => altWord i j m ++ [altDir i j m]

omit [DecidableEq K] in
private theorem mem_altWord {i j k : K} {m : ℕ} (hk : k ∈ altWord i j m) : k = i ∨ k = j := by
  induction m with
  | zero => simp [altWord] at hk
  | succ m ih =>
    rw [altWord, List.mem_append, List.mem_singleton] at hk
    rcases hk with h | rfl
    · exact ih h
    · by_cases hm : Even m <;> simp [altDir, hm]

private structure AltSeedData {𝕂 R I K F : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
    [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Field F]
    [Algebra R F] (t : Seed c row 1 F) (i j : K) (b cVal : ℕ) (m : ℕ) where
  seed : Seed c row 1 F
  isWord : t.IsMutationWord (altWord i j m) seed
  matrix_ij : seed.state.exchange.matrix (row i) j =
    if Even m then (cVal : ℤ) else -(cVal : ℤ)
  matrix_ji : seed.state.exchange.matrix (row j) i =
    if Even m then -(b : ℤ) else (b : ℤ)
  deg_i : (seed.state.polynomial i).degree = 1
  deg_j : (seed.state.polynomial j).degree = 1

private theorem altSeedStep_exchange_ne_zero (t : Seed c row 1 F) {i j : K}
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal) (m : ℕ) (d : AltSeedData t i j b cVal m) :
    d.seed.exchangeElement (altDir i j m) ≠ 0 := by
  have hnt : Nontrivial R := (algebraMap R F).domain_nontrivial
  by_cases hm : Even m
  · refine d.seed.exchangeElement_ne_zero_of_matrix_ne_zero (i := row j) ?_
    have hdir : altDir i j m = i := by simp [altDir, hm]
    rw [hdir, d.matrix_ji]
    simp only [hm, ↓reduceIte, ne_eq, neg_eq_zero, Nat.cast_eq_zero]
    omega
  · refine d.seed.exchangeElement_ne_zero_of_matrix_ne_zero (i := row i) ?_
    have hdir : altDir i j m = j := by simp [altDir, hm]
    rw [hdir, d.matrix_ij]
    simp only [hm, ↓reduceIte, ne_eq, neg_eq_zero, Nat.cast_eq_zero]
    omega

private def altSeedStep (t : Seed c row 1 F)
    {i j : K} {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal) (m : ℕ)
    (d : AltSeedData t i j b cVal m) : AltSeedData t i j b cVal (m + 1) :=
  let hu : IsUnit (d.seed.exchangeElement (altDir i j m)) :=
    isUnit_iff_ne_zero.mpr (altSeedStep_exchange_ne_zero t hb hc m d)
  let hmut : d.seed.IsMutation (altDir i j m) (d.seed.mutation (altDir i j m) hu) :=
    d.seed.isMutation_mutation (altDir i j m) hu
  { seed := d.seed.mutation (altDir i j m) hu
    isWord := d.isWord.append (isMutationWord_singleton_iff.mpr hmut)
    matrix_ij := by
      have heven : Even (m + 1) ↔ ¬ Even m := by simp [Nat.even_add]
      rw [hmut.state_eq, ExchangeData.mutation_exchange, ExchangeMatrix.mutation_matrix]
      by_cases hm : Even m
      · have hdir : altDir i j m = i := by simp [altDir, hm]
        rw [hdir, matrixMutation_apply_row, d.matrix_ij]
        simp [hm, heven]
      · have hdir : altDir i j m = j := by simp [altDir, hm]
        rw [hdir, matrixMutation_apply_col, d.matrix_ij]
        simp [hm, heven]
    matrix_ji := by
      have heven : Even (m + 1) ↔ ¬ Even m := by simp [Nat.even_add]
      rw [hmut.state_eq, ExchangeData.mutation_exchange, ExchangeMatrix.mutation_matrix]
      by_cases hm : Even m
      · have hdir : altDir i j m = i := by simp [altDir, hm]
        rw [hdir, matrixMutation_apply_col, d.matrix_ji]
        simp [hm, heven]
      · have hdir : altDir i j m = j := by simp [altDir, hm]
        rw [hdir, matrixMutation_apply_row, d.matrix_ji]
        simp [hm, heven]
    deg_i := by
      rw [hmut.state_eq, ExchangeData.mutation_polynomial,
        ExchangeData.degree_mutatedPolynomial]
      exact d.deg_i
    deg_j := by
      rw [hmut.state_eq, ExchangeData.mutation_polynomial,
        ExchangeData.degree_mutatedPolynomial]
      exact d.deg_j }

private def altSeedSeq (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) :
    (m : ℕ) → AltSeedData t i j b cVal m
  | 0 => ⟨t, .nil t, by simpa using hpos, by simpa using hneg, hdi, hdj⟩
  | m + 1 => altSeedStep t hb hc m (altSeedSeq t hij hdi hdj hb hc hpos hneg m)

private theorem altSeedSeq_isMutation (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    (altSeedSeq t hij hdi hdj hb hc hpos hneg m).seed.IsMutation (altDir i j m)
      (altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).seed :=
  (altSeedSeq t hij hdi hdj hb hc hpos hneg m).seed.isMutation_mutation _ _

private def altCoord (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) : ℕ → F
  | 0 => (t.chart.monomial (Finsupp.single (row i) 1) : F)
  | 1 => (t.chart.monomial (Finsupp.single (row j) 1) : F)
  | m + 2 =>
    ((altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).seed.chart.monomial
      (Finsupp.single (row (altDir i j m)) 1) : F)

private theorem altCoord_mem_clusterVariables (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    altCoord t hij hdi hdj hb hc hpos hneg m ∈ t.clusterVariables := by
  rcases m with _ | _ | m
  · exact t.coordinate_mem_clusterVariables i
  · exact t.coordinate_mem_clusterVariables j
  · exact mutable_coordinate_mem_clusterVariables
      (altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).isWord.reachable (altDir i j m)

private theorem altCoord_eq_curr (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    ((altSeedSeq t hij hdi hdj hb hc hpos hneg m).seed.chart.monomial
        (Finsupp.single (row (altDir i j m)) 1) : F) =
      altCoord t hij hdi hdj hb hc hpos hneg m := by
  rcases m with _ | _ | m
  · simp [altSeedSeq, altCoord, altDir]
  · have hmut := altSeedSeq_isMutation t hij hdi hdj hb hc hpos hneg 0
    have hne : row (altDir i j 1) ≠ row (altDir i j 0) :=
      row.injective.ne (altDir_succ_ne i j hij 0)
    exact congrArg Units.val (hmut.coordinate_eq_of_ne _ hne)
  · have hmut := altSeedSeq_isMutation t hij hdi hdj hb hc hpos hneg (m + 1)
    have hne : row (altDir i j (m + 2)) ≠ row (altDir i j (m + 1)) :=
      row.injective.ne (altDir_succ_ne i j hij (m + 1))
    rw [congrArg Units.val (hmut.coordinate_eq_of_ne _ hne), altDir_add_two]
    rfl

private theorem altCoord_eq_next (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    ((altSeedSeq t hij hdi hdj hb hc hpos hneg m).seed.chart.monomial
        (Finsupp.single (row (altDir i j (m + 1))) 1) : F) =
      altCoord t hij hdi hdj hb hc hpos hneg (m + 1) := by
  rcases m with _ | m
  · simp [altSeedSeq, altCoord, altDir]
  · rw [altDir_add_two]
    rfl

private theorem altCoord_exponents_vanish (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    let d := altSeedSeq t hij hdi hdj hb hc hpos hneg m
    let k := altDir i j m
    let k' := altDir i j (m + 1)
    let aM : ℕ := if Even m then b else cVal
    let a₀ : I →₀ ℤ := d.seed.state.exchangeExponent k 0 + Finsupp.single (row k) 1
    let a₁ : I →₀ ℤ := d.seed.state.exchangeExponent k 1 + Finsupp.single (row k) 1
    let e₀ : I →₀ ℤ := a₀ - Finsupp.single (row k') (aM : ℤ)
    (e₀ (row i) = 0 ∧ e₀ (row j) = 0) ∧ (a₁ (row i) = 0 ∧ a₁ (row j) = 0) := by
  intro d k k' aM a₀ a₁ e₀
  have hk_deg : (d.seed.state.polynomial k).degree = 1 := by
    by_cases hm : Even m <;> simp [k, altDir, hm, d.deg_i, d.deg_j]
  have hdiv_kk' : d.seed.state.dividedColumn k (row k') = -(aM : ℤ) := by
    rw [ExchangeData.dividedColumn_def, hk_deg, Nat.cast_one, Int.ediv_one]
    by_cases hm : Even m <;> simp [k, k', aM, altDir, Nat.even_add, hm, d.matrix_ji, d.matrix_ij]
  have hk'ne : row k' ≠ row k := row.injective.ne (altDir_succ_ne i j hij m)
  have ha0_k' : a₀ (row k') = (aM : ℤ) := by
    simp [a₀, ExchangeData.exchangeExponent_apply_of_ne _ k 0 hk'ne, hk_deg,
      Finsupp.single_eq_of_ne hk'ne, hdiv_kk']
  have ha1_k' : a₁ (row k') = 0 := by
    simp [a₁, ExchangeData.exchangeExponent_apply_of_ne _ k 1 hk'ne, hk_deg,
      Finsupp.single_eq_of_ne hk'ne, hdiv_kk']
  have ha0_k : a₀ (row k) = 0 := by simp [a₀]
  have ha1_k : a₁ (row k) = 0 := by simp [a₁]
  by_cases hm : Even m
  · have hki : k = i := by simp [k, altDir, hm]
    have hk'j : k' = j := by simp [k', altDir, Nat.even_add, hm]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [e₀, hki ▸ ha0_k, hk'j, Finsupp.single_eq_of_ne (row.injective.ne hij)]
    · simp [e₀, hk'j, hk'j ▸ ha0_k']
    · simp [hki ▸ ha1_k]
    · simp [hk'j ▸ ha1_k']
  · have hkj : k = j := by simp [k, altDir, hm]
    have hk'i : k' = i := by simp [k', altDir, Nat.even_add, hm]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [e₀, hk'i, hk'i ▸ ha0_k']
    · simp [e₀, hkj ▸ ha0_k, hk'i, Finsupp.single_eq_of_ne (row.injective.ne hij.symm)]
    · simp [hk'i ▸ ha1_k']
    · simp [hkj ▸ ha1_k]

omit [DecidableEq K] in
private theorem val_monomial_pow_eq_smul (s : Seed c row 1 F) (a : I →₀ ℤ) (r : ℕ) :
    (s.chart.monomial a : F) ^ r = (s.chart.monomial ((r : ℤ) • a) : F) := by
  induction r with
  | zero => simp [BasedChart.monomial_zero]
  | succ r ih =>
    rw [pow_succ, ih, s.chart.val_monomial_mul, one_zpow, Units.val_one, one_smul,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]

private theorem altCoord_exchange_eq (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) (m : ℕ) :
    ∃ (e₀ e₁ : I →₀ ℤ) (h₀ h₁ : Rˣ),
      e₀ (row i) = 0 ∧ e₀ (row j) = 0 ∧ e₁ (row i) = 0 ∧ e₁ (row j) = 0 ∧
      altCoord t hij hdi hdj hb hc hpos hneg m *
          altCoord t hij hdi hdj hb hc hpos hneg (m + 2) =
        t.laurentChart (single e₀ (h₀ : R)) *
            altCoord t hij hdi hdj hb hc hpos hneg (m + 1) ^ (if Even m then b else cVal) +
          t.laurentChart (single e₁ (h₁ : R)) := by
  let d := altSeedSeq t hij hdi hdj hb hc hpos hneg m
  let k := altDir i j m
  let k' := altDir i j (m + 1)
  let aM : ℕ := if Even m then b else cVal
  have hk_deg : (d.seed.state.polynomial k).degree = 1 := by
    by_cases hm : Even m <;> simp [k, altDir, hm, d.deg_i, d.deg_j]
  let u₀ : Rˣ := ((d.seed.state.polynomial k).isUnit_coeff_zero.map c.toScalar).unit
  let hu₁ : IsUnit (c.toScalar ((d.seed.state.polynomial k).coeff 1)) := by
    rw [← hk_deg]
    exact (d.seed.state.polynomial k).isUnit_coeff_degree.map c.toScalar
  let u₁ : Rˣ := hu₁.unit
  let a₀ : I →₀ ℤ := d.seed.state.exchangeExponent k 0 + Finsupp.single (row k) 1
  let a₁ : I →₀ ℤ := d.seed.state.exchangeExponent k 1 + Finsupp.single (row k) 1
  let e₀ : I →₀ ℤ := a₀ - Finsupp.single (row k') (aM : ℤ)
  obtain ⟨he0_ij, ha1_ij⟩ := altCoord_exponents_vanish t hij hdi hdj hb hc hpos hneg m
  have hmon (v : I →₀ ℤ) (hvi : v (row i) = 0) (hvj : v (row j) = 0) :
      (d.seed.chart.monomial v : F) = (t.chart.monomial v : F) := by
    refine congrArg Units.val (d.isWord.monomial_eq_of_apply_eq_zero fun x hx ↦ ?_)
    rcases mem_altWord hx with rfl | rfl <;> assumption
  have hx2 : altCoord t hij hdi hdj hb hc hpos hneg (m + 2) = d.seed.exchangeElement k := by
    simpa [altCoord] using (altSeedSeq_isMutation t hij hdi hdj hb hc hpos hneg m).coordinate_eq
  have hu₀_eq : (u₀ : R) = c.toScalar ((d.seed.state.polynomial k).coeff 0) := rfl
  have hu₁_eq : (u₁ : R) = c.toScalar ((d.seed.state.polynomial k).coeff 1) := rfl
  have ha0_split : a₀ = e₀ + (aM : ℤ) • Finsupp.single (row k') 1 := by ext l; simp [e₀]
  refine ⟨e₀, a₁, u₀, u₁, he0_ij.1, he0_ij.2, ha1_ij.1, ha1_ij.2, ?_⟩
  rw [← altCoord_eq_curr t hij hdi hdj hb hc hpos hneg m,
    ← altCoord_eq_next t hij hdi hdj hb hc hpos hneg m, hx2,
    d.seed.exchangeElement_def k, hk_deg, Finset.sum_range_succ, Finset.sum_range_one, mul_add,
    mul_smul_comm, mul_smul_comm, d.seed.chart.val_monomial_mul, d.seed.chart.val_monomial_mul]
  simp only [one_zpow, Units.val_one, one_smul]
  have ha0_eq : Finsupp.single (row k) 1 + d.seed.state.exchangeExponent k 0 = a₀ := add_comm _ _
  have ha1_eq : Finsupp.single (row k) 1 + d.seed.state.exchangeExponent k 1 = a₁ := add_comm _ _
  rw [ha0_eq, ha1_eq, ← hu₀_eq, ← hu₁_eq]
  have hmon_a0 : (d.seed.chart.monomial a₀ : F) = (d.seed.chart.monomial e₀ : F) *
      (d.seed.chart.monomial (Finsupp.single (row k') 1) : F) ^ aM := by
    have hmul := d.seed.chart.val_monomial_mul e₀ ((aM : ℤ) • Finsupp.single (row k') 1)
    simp only [one_zpow, Units.val_one, one_smul] at hmul
    rw [ha0_split, ← hmul, val_monomial_pow_eq_smul]
  rw [hmon_a0, hmon e₀ he0_ij.1 he0_ij.2, hmon a₁ ha1_ij.1 ha1_ij.2, ← smul_mul_assoc,
    ← Seed.laurentChart_single, ← Seed.laurentChart_single]

private def twoComplementEquiv {I : Type*} [DecidableEq I] {a b : I} (hab : a ≠ b) :
    I ≃ Fin 2 ⊕ {l : I // l ≠ a ∧ l ≠ b} where
  toFun l := if h1 : l = a then Sum.inl 0 else if h2 : l = b then Sum.inl 1 else Sum.inr ⟨l, h1, h2⟩
  invFun := Sum.elim (fun k ↦ if k = 0 then a else b) Subtype.val
  left_inv l := by
    by_cases h1 : l = a
    · simp [h1]
    · by_cases h2 : l = b <;> simp [h1, h2, hab.symm]
  right_inv x := by
    rcases x with k | ⟨l, h1, h2⟩
    · fin_cases k <;> simp [hab.symm]
    · simp [h1, h2]

private theorem twoComplementEquiv_apply_left {I : Type*} [DecidableEq I] {a b : I}
    (hab : a ≠ b) : twoComplementEquiv hab a = Sum.inl 0 := by
  simp [twoComplementEquiv]

private theorem twoComplementEquiv_apply_right {I : Type*} [DecidableEq I] {a b : I}
    (hab : a ≠ b) : twoComplementEquiv hab b = Sum.inl 1 := by
  simp [twoComplementEquiv, hab.symm]

private theorem rename_sumAlgEquiv_single_zero {R I : Type*} [CommRing R] [Nontrivial R]
    [DecidableEq I] {a b : I} (hab : a ≠ b) (v : I →₀ ℤ) (r : Rˣ)
    (ha : v a = 0) (hb : v b = 0) :
    ∃ u : (LaurentRing R {l : I // l ≠ a ∧ l ≠ b})ˣ,
      ((LaurentRing.renameEquiv R (twoComplementEquiv hab)).trans
          (LaurentRing.sumAlgEquiv R (Fin 2) {l : I // l ≠ a ∧ l ≠ b}))
        (single v (r : R)) =
      (u : LaurentRing R {l : I // l ≠ a ∧ l ≠ b}) • 1 := by
  classical
  let e := twoComplementEquiv hab
  let J' := {l : I // l ≠ a ∧ l ≠ b}
  let p := Finsupp.sumFinsuppAddEquivProdFinsupp (v.mapDomain e)
  have hp1 : p.1 = 0 := by
    ext k
    rw [Finsupp.fst_sumFinsuppAddEquivProdFinsupp, Finsupp.zero_apply]
    fin_cases k
    · dsimp only [Fin.zero_eta, Fin.isValue]
      rw [← twoComplementEquiv_apply_left hab,
        Finsupp.mapDomain_apply_of_injective e.injective, ha]
    · dsimp only [Fin.mk_one, Fin.isValue]
      rw [← twoComplementEquiv_apply_right hab,
        Finsupp.mapDomain_apply_of_injective e.injective, hb]
  have hu : IsUnit (single p.2 (r : R) : LaurentRing R J') :=
    (AddMonoidAlgebra.isUnit_single_iff p.2 (r : R)).mpr
      ⟨⟨⟨p.2, -p.2, add_neg_cancel _, neg_add_cancel _⟩, rfl⟩, r.isUnit⟩
  refine ⟨hu.unit, ?_⟩
  simp only [AlgEquiv.trans_apply, LaurentRing.renameEquiv_apply, LaurentRing.rename_single,
    LaurentRing.sumAlgEquiv_single, IsUnit.unit_spec]
  have hfst : (Finsupp.sumFinsuppAddEquivProdFinsupp (v.mapDomain e)).1 = 0 := hp1
  have h1 : (1 : LaurentRing (LaurentRing R J') (Fin 2)) = single 0 1 := one_def
  rw [hfst, h1, smul_single, smul_eq_mul, mul_one]

private theorem rankTwo_laurent_rec (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b)
    (X : ℕ → LaurentRing (LaurentRing R {l : I // l ≠ row i ∧ l ≠ row j}) (Fin 2))
    (hXt : ∀ m, t.laurentChart
      (((LaurentRing.renameEquiv R (twoComplementEquiv (row.injective.ne hij))).trans
        (LaurentRing.sumAlgEquiv R (Fin 2) {l : I // l ≠ row i ∧ l ≠ row j})).symm (X m)) =
      altCoord t hij hdi hdj hb hc hpos hneg m) (m : ℕ) :
    ∃ u v : (LaurentRing R {l : I // l ≠ row i ∧ l ≠ row j})ˣ,
      X m * X (m + 2) = (u : LaurentRing R {l : I // l ≠ row i ∧ l ≠ row j}) •
        X (m + 1) ^ (if Even m then b else cVal) +
        (v : LaurentRing R {l : I // l ≠ row i ∧ l ≠ row j}) • 1 := by
  have hnt : Nontrivial R := (algebraMap R F).domain_nontrivial
  let φ := (LaurentRing.renameEquiv R (twoComplementEquiv (row.injective.ne hij))).trans
    (LaurentRing.sumAlgEquiv R (Fin 2) {l : I // l ≠ row i ∧ l ≠ row j})
  obtain ⟨e₀, e₁, h₀, h₁, he0i, he0j, he1i, he1j, hm⟩ :=
    altCoord_exchange_eq t hij hdi hdj hb hc hpos hneg m
  obtain ⟨u, hu⟩ := rename_sumAlgEquiv_single_zero (row.injective.ne hij) e₀ h₀ he0i he0j
  obtain ⟨v, hv⟩ := rename_sumAlgEquiv_single_zero (row.injective.ne hij) e₁ h₁ he1i he1j
  refine ⟨u, v, ?_⟩
  have hpull : φ.symm (X m) * φ.symm (X (m + 2)) =
      single e₀ (h₀ : R) * φ.symm (X (m + 1)) ^ (if Even m then b else cVal) +
        single e₁ (h₁ : R) := by
    apply t.laurentChart_injective
    rw [map_add, map_mul, map_mul, map_pow]
    dsimp only [φ]
    rw [hXt, hXt, hXt]
    exact hm
  have hpush := congrArg φ hpull
  simp only [map_add, map_mul, map_pow, AlgEquiv.apply_symm_apply] at hpush
  dsimp only [φ] at hpush
  rw [hu, hv, smul_mul_assoc, one_mul] at hpush
  exact hpush

private theorem infinite_clusterVariables_of_pos_neg (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    {b cVal : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cVal) (hbc : 4 ≤ b * cVal)
    (hpos : t.state.exchange.matrix (row i) j = cVal)
    (hneg : t.state.exchange.matrix (row j) i = -b) :
    t.clusterVariables.Infinite := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R F) t.chart.algebraMap_injective
  let e := twoComplementEquiv (row.injective.ne hij)
  let J' := {l : I // l ≠ row i ∧ l ≠ row j}
  let φ : LaurentRing R I ≃ₐ[R] LaurentRing (LaurentRing R J') (Fin 2) :=
    (LaurentRing.renameEquiv R e).trans (LaurentRing.sumAlgEquiv R (Fin 2) J')
  let xSeq := altCoord t hij hdi hdj hb hc hpos hneg
  have hx_reach (m : ℕ) : ∃ s' : Seed c row 1 F, t.Reachable s' ∧
      ∃ k' : K, xSeq m = (s'.chart.monomial (Finsupp.single (row k') 1) : F) := by
    rcases m with _ | _ | m
    · exact ⟨t, .refl t, i, rfl⟩
    · exact ⟨t, .refl t, j, rfl⟩
    · exact ⟨(altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).seed,
        (altSeedSeq t hij hdi hdj hb hc hpos hneg (m + 1)).isWord.reachable, altDir i j m, rfl⟩
  let X : ℕ → LaurentRing (LaurentRing R J') (Fin 2) := fun m ↦
    φ (t.classicalLaurentExpansion (hx_reach m).choose_spec.1
      (row (hx_reach m).choose_spec.2.choose))
  have hXt (m : ℕ) : t.laurentChart (φ.symm (X m)) = xSeq m := by
    rw [AlgEquiv.symm_apply_apply, t.laurentChart_classicalLaurentExpansion]
    exact (hx_reach m).choose_spec.2.choose_spec.symm
  have hX0 : X 0 = LaurentRing.X 0 := by
    have hinj : φ.symm (X 0) = LaurentRing.X (row i) :=
      t.laurentChart_injective (by rw [hXt 0, Seed.laurentChart_X]; rfl)
    have heq := congrArg φ hinj
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.trans_apply, LaurentRing.renameEquiv_apply,
      LaurentRing.rename_X, twoComplementEquiv_apply_left, LaurentRing.sumAlgEquiv_X_inl] at heq
    exact heq
  have hX1 : X 1 = LaurentRing.X 1 := by
    have hinj : φ.symm (X 1) = LaurentRing.X (row j) :=
      t.laurentChart_injective (by rw [hXt 1, Seed.laurentChart_X]; rfl)
    have heq := congrArg φ hinj
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.trans_apply, LaurentRing.renameEquiv_apply,
      LaurentRing.rename_X, twoComplementEquiv_apply_right, LaurentRing.sumAlgEquiv_X_inl] at heq
    exact heq
  have hrec := rankTwo_laurent_rec t hij hdi hdj hb hc hpos hneg X hXt
  have hinj_x : Function.Injective fun m ↦ xSeq (2 * m + 3) := by
    intro m₁ m₂ hm
    dsimp only at hm
    apply injective_odd_of_rankTwoRecurrence hbc hX0 hX1 hrec
    apply φ.symm.injective
    apply t.laurentChart_injective
    rw [hXt, hXt, hm]
  exact Set.infinite_of_injective_forall_mem hinj_x fun m ↦
    altCoord_mem_clusterVariables t hij hdi hdj hb hc hpos hneg (2 * m + 3)

/-- If a degree-one seed over a commutative ring in a field has two distinct mutable directions
whose entry product has absolute value at least four, then it has infinitely many cluster
variables. -/
theorem infinite_clusterVariables_of_four_le_abs_mul (t : Seed c row 1 F) {i j : K} (hij : i ≠ j)
    (hdi : (t.state.polynomial i).degree = 1) (hdj : (t.state.polynomial j).degree = 1)
    (h4 : 4 ≤ |t.state.exchange.matrix (row i) j * t.state.exchange.matrix (row j) i|) :
    t.clusterVariables.Infinite := by
  have hbij0 : t.state.exchange.matrix (row i) j ≠ 0 := fun hz ↦ by simp [hz] at h4
  rcases lt_or_gt_of_ne hbij0 with hneg | hpos
  · have hpos' : 0 < t.state.exchange.matrix (row j) i :=
      (t.state.exchange.isSkewSymmetrizer.apply_pos_iff (i := j) (j := i)).mpr hneg
    let b := (-t.state.exchange.matrix (row i) j).toNat
    let cVal := (t.state.exchange.matrix (row j) i).toNat
    have hb : 1 ≤ b := by omega
    have hc : 1 ≤ cVal := by omega
    have hb_eq : t.state.exchange.matrix (row i) j = -(b : ℤ) := by omega
    have hc_eq : t.state.exchange.matrix (row j) i = (cVal : ℤ) := by omega
    have hbc : 4 ≤ b * cVal := by
      have hcast : ((b * cVal : ℕ) : ℤ) = |(-(b : ℤ)) * (cVal : ℤ)| := by
        rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
        norm_cast
      rw [← hb_eq, ← hc_eq] at hcast
      omega
    exact infinite_clusterVariables_of_pos_neg t hij.symm hdj hdi hb hc hbc hc_eq hb_eq
  · have hneg' : t.state.exchange.matrix (row j) i < 0 :=
      (t.state.exchange.isSkewSymmetrizer.apply_pos_iff (i := i) (j := j)).mp hpos
    let b := (-t.state.exchange.matrix (row j) i).toNat
    let cVal := (t.state.exchange.matrix (row i) j).toNat
    have hb : 1 ≤ b := by omega
    have hc : 1 ≤ cVal := by omega
    have hb_eq : t.state.exchange.matrix (row j) i = -(b : ℤ) := by omega
    have hc_eq : t.state.exchange.matrix (row i) j = (cVal : ℤ) := by omega
    have hbc : 4 ≤ b * cVal := by
      have hcast : ((cVal * b : ℕ) : ℤ) = |(cVal : ℤ) * (-(b : ℤ))| := by
        rw [mul_neg, abs_neg, abs_of_nonneg (by positivity)]
        norm_cast
      rw [← hc_eq, ← hb_eq] at hcast
      rw [mul_comm]
      omega
    exact infinite_clusterVariables_of_pos_neg t hij hdi hdj hb hc hbc hc_eq hb_eq

end InfiniteClusterVariables

/-! ### Finite-type seeds are 2-finite -/

section MainTheorems

variable {𝕂 R I K F : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I] [DecidableEq I]
  [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Field F] [Algebra R F]

/-- Every admissible degree-one seed over a commutative ring in a field with finitely many
cluster variables has a 2-finite principal exchange matrix. -/
theorem forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables
    (s : Seed c row 1 F) (hs : s.Admissible)
    (hdeg : ∀ k, (s.state.polynomial k).degree = 1)
    (hfin : s.clusterVariables.Finite)
    (w : List K) (i j : K) (hij : i ≠ j) :
    |matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w i j *
      matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w j i| ≤
      3 := by
  let S : Set (Seed c row 1 F) := {t | t.Admissible}
  have htot : IsTotal S := isTotal_admissible
  let t := (htot.mutationWord ⟨s, hs⟩ w).val
  have ht : s.Reachable t := (htot.isMutationWord_mutationWord ⟨s, hs⟩ w).reachable
  have ht_state : t.state = s.state.mutationWord c w := htot.mutationWord_state ⟨s, hs⟩ w
  have ht_deg : ∀ k, (t.state.polynomial k).degree = 1 := fun k ↦ by
    rw [ht_state, ExchangeData.degree_mutationWord]
    exact hdeg k
  have ht_mat : t.state.exchange.principal.matrix =
      matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w := by
    rw [ht_state, ExchangeData.mutationWord_exchange, ExchangeMatrix.principal_mutationWord,
      ExchangeMatrix.mutationWord_matrix]
  have ht_fin : t.clusterVariables.Finite := by rwa [ht.clusterVariables_eq]
  by_contra! hgt
  have h4 :
      4 ≤ |t.state.exchange.matrix (row i) j * t.state.exchange.matrix (row j) i| := by
    have hp := congrArg (fun M : Matrix K K ℤ ↦ |M i j * M j i|) ht_mat
    have hij_eq : t.state.exchange.principal.matrix i j = t.state.exchange.matrix (row i) j := by
      simp [ExchangeMatrix.principal_matrix]
    have hji_eq : t.state.exchange.principal.matrix j i = t.state.exchange.matrix (row j) i := by
      simp [ExchangeMatrix.principal_matrix]
    rw [hij_eq, hji_eq] at hp
    omega
  exact (t.infinite_clusterVariables_of_four_le_abs_mul hij (ht_deg i) (ht_deg j) h4) ht_fin

/-- Diagram form: every admissible degree-one seed over a commutative ring in a field with
finitely many cluster variables has a 2-finite exchange diagram. -/
theorem isTwoFinite_diagram_of_finite_clusterVariables
    (s : Seed c row 1 F) (hs : s.Admissible)
    (hdeg : ∀ k, (s.state.polynomial k).degree = 1)
    (hfin : s.clusterVariables.Finite) :
    s.state.exchange.isSkewSymmetrizer.diagram.IsTwoFinite :=
  (s.state.exchange.isSkewSymmetrizer.isTwoFinite_diagram_iff).mpr fun w i j hij ↦ by
    simpa [ExchangeMatrix.principal_matrix] using
      s.forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables hs hdeg hfin w i j hij

omit [DecidableEq K] in
/-- Every binary seed over `ℤ` in a field is automatically admissible. -/
theorem admissible_of_isBinary_int {D : Type*} [DivisionRing D] {u : ℤˣ}
    (s : Seed (CoefficientSystem.trivial ℤ) row u D) (hs : s.state.IsBinary) :
    s.Admissible := by
  refine s.admissible_of_isBinary hs (isUnit_iff_ne_zero.mpr ?_)
  intro h2
  have hinj : Function.Injective (algebraMap ℤ D) := s.chart.algebraMap_injective
  have h0 : (2 : ℤ) = 0 := hinj (by simpa using h2)
  omega

/-- Every binary seed over `ℤ` in a field with finitely many cluster variables has a 2-finite
principal exchange matrix. -/
theorem forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables_of_isBinary
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    (hfin : s.clusterVariables.Finite) (w : List K) (i j : K) (hij : i ≠ j) :
    |matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w i j *
      matrixMutationWord (Function.Embedding.refl K) s.state.exchange.principal.matrix w j i| ≤
      3 :=
  s.forall_abs_matrixMutationWord_mul_le_three_of_finite_clusterVariables
    (s.admissible_of_isBinary_int hs) (fun k ↦ by rw [hs.apply k, ExchangePolynomial.degree_binary])
    hfin w i j hij

/-- Every binary seed over `ℤ` in a field with finitely many cluster variables has a 2-finite
exchange diagram. -/
theorem isTwoFinite_diagram_of_finite_clusterVariables_of_isBinary
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    (hfin : s.clusterVariables.Finite) :
    s.state.exchange.isSkewSymmetrizer.diagram.IsTwoFinite :=
  s.isTwoFinite_diagram_of_finite_clusterVariables
    (s.admissible_of_isBinary_int hs) (fun k ↦ by rw [hs.apply k, ExchangePolynomial.degree_binary])
    hfin

omit [DecidableEq K] in
/-- Every normalized binomial seed over `ℤ[P]` in a field (with the canonical group-ring unit
map `(MonoidAlgebra.of ℤ P).toHomUnits`) is admissible. -/
theorem admissible_of_state_eq_ofNormalizedBinomials_intMonoidAlgebra {P D : Type*}
    [CoefficientSemifield P] [DivisionRing D] [Algebra (MonoidAlgebra ℤ P) D]
    {u : (MonoidAlgebra ℤ P)ˣ} {B : ExchangeMatrix row} {y : K → P}
    (s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) row u D)
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y) :
    s.Admissible := by
  classical
  refine (s.admissible_iff_isUnit_algebraMap_add_one_of_state_eq_ofNormalizedBinomials hs).mpr
    fun k _ ↦ isUnit_iff_ne_zero.mpr fun hz ↦ ?_
  have hinj : Function.Injective (algebraMap (MonoidAlgebra ℤ P) D) := s.chart.algebraMap_injective
  have hsum : ((MonoidAlgebra.of ℤ P (y k) : MonoidAlgebra ℤ P) + 1) = 0 :=
    hinj (by simpa using hz)
  have hc1 := congrArg (fun p : MonoidAlgebra ℤ P ↦ p.coeff (1 : P)) hsum
  by_cases hy : y k = 1
  · simp [MonoidAlgebra.of_apply, hy] at hc1
  · simp [MonoidAlgebra.of_apply, hy] at hc1

/-- Every normalized binomial seed over `ℤ[P]` in a field with finitely many cluster variables has
a 2-finite exchange diagram. -/
theorem isTwoFinite_diagram_of_finite_clusterVariables_of_state_eq_ofNormalizedBinomials
    {P : Type*} [CoefficientSemifield P] [Algebra (MonoidAlgebra ℤ P) F]
    {B : ExchangeMatrix row} {y : K → P}
    (s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F)
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    (hfin : s.clusterVariables.Finite) :
    s.state.exchange.isSkewSymmetrizer.diagram.IsTwoFinite :=
  s.isTwoFinite_diagram_of_finite_clusterVariables
    (s.admissible_of_state_eq_ofNormalizedBinomials_intMonoidAlgebra hs)
    (fun k ↦ by simp [hs]) hfin

end MainTheorems

/-! ### Checks -/

section Checks

/-- The skew-symmetrizable matrix `((0, 2), (-2, 0))` has a finite mutation class `{B, -B}`
while every binary seed realizing it in a field has infinitely many cluster variables. -/
example {I F : Type*} [Fintype I] [DecidableEq I] {row : Fin 2 ↪ I} [Field F]
    (s : Seed (CoefficientSystem.trivial ℤ) row 1 F) (hs : s.state.IsBinary)
    (hB : s.state.exchange.principal.matrix = !![0, 2; -2, 0]) :
    s.clusterVariables.Infinite ∧
      ∀ w : List (Fin 2),
        matrixMutationWord (Function.Embedding.refl (Fin 2)) s.state.exchange.principal.matrix w =
            !![0, 2; -2, 0] ∨
          matrixMutationWord (Function.Embedding.refl (Fin 2)) s.state.exchange.principal.matrix w =
            -!![0, 2; -2, 0] := by
  refine ⟨s.infinite_clusterVariables_of_four_le_abs_mul (i := 0) (j := 1) (by decide)
    (by rw [hs.apply 0, ExchangePolynomial.degree_binary])
    (by rw [hs.apply 1, ExchangePolynomial.degree_binary]) ?_, fun w ↦ ?_⟩
  · have h01 : s.state.exchange.matrix (row 0) 1 = 2 := by
      simpa [ExchangeMatrix.principal_matrix] using congrFun (congrFun hB 0) 1
    have h10 : s.state.exchange.matrix (row 1) 0 = -2 := by
      simpa [ExchangeMatrix.principal_matrix] using congrFun (congrFun hB 1) 0
    rw [h01, h10]
    norm_num
  · rw [← hB]
    exact
      s.state.exchange.principal.isSkewSymmetrizer.matrixMutationWord_eq_or_eq_neg_of_card_le_two
        (by simp) w

end Checks

end TauCeti.Seed
