/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Coeff.Basic
import TauCeti.Algebra.Polynomial.Coeff.SignVariations
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# Normal polynomials over ordered rings

A polynomial over an ordered semiring is *normal* (`Polynomial.IsNormal`, Basu–Pollack–Roy, p. 47)
if its leading coefficient is positive, its coefficients `aᵢ` are nonnegative and log-concave,
`aₖ aₖ₊₂ ≤ aₖ₊₁²`, and no zero coefficient lies between two nonzero ones. Over a linearly ordered
commutative semiring this is equivalent (`Polynomial.isNormal_iff_mul_le`) to the conditions that
`p ≠ 0`, the coefficients are nonnegative and `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for all `i ≤ j`.

Products of normal polynomials are normal (`Polynomial.IsNormal.mul`, Lemma 2.43).
The linear and quadratic factors `X - r` for `r ≤ 0` and `X² - 2s X + (s² + t²)` for
`s ≤ 0`, `t² ≤ 3 s²` are normal (`Polynomial.isNormal_X_sub_C` and
`Polynomial.isNormal_X_sq_sub_C_mul_X_add_C`, Lemmas 2.41 and 2.42). For normal `A` and `x > 0`,
`(X - x) A` has exactly one sign variation (`Polynomial.IsNormal.signVariations_X_sub_C_mul`,
Proposition 2.44). These facts support sign-variation criteria obtained by factoring polynomials
over real closed fields.

The file is adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/RealRoots/Normal.lean`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Lemmas 2.41–2.43 and Proposition 2.44, pp. 47–49.
-/

public section

namespace Polynomial

section Coeff

variable {R : Type*} [Semiring R]

/-- The coefficients of `p` extended by zero to negative indices. -/
private noncomputable def cz (p : R[X]) (n : ℤ) : R := if 0 ≤ n then p.coeff n.toNat else 0

private theorem cz_of_neg (p : R[X]) {n : ℤ} (hn : n < 0) : cz p n = 0 := by
  simp [cz, not_le.2 hn]

private theorem cz_natCast (p : R[X]) (n : ℕ) : cz p n = p.coeff n := by
  simp [cz]

private theorem cz_natCast_add_one (p : R[X]) (k : ℕ) :
    cz p ((k : ℤ) + 1) = p.coeff (k + 1) := by
  exact_mod_cast cz_natCast p (k + 1)

/-- The coefficients of a product as a convolution over the integers: for any finite set `S`
containing `[t, k + t]`, `(p q)ₖ = ∑_{u ∈ S} p_{k+t-u} q_{u-t}`. -/
private theorem cz_mul (p q : R[X]) (k t : ℤ) {S : Finset ℤ} (hS : Finset.Icc t (k + t) ⊆ S) :
    ∑ u ∈ S, cz p (k + t - u) * cz q (u - t) = cz (p * q) k := by
  rw [← Finset.sum_subset hS fun u _ hu => by
    rcases lt_or_ge u t with h | h
    · rw [cz_of_neg q (by omega), mul_zero]
    · rw [cz_of_neg p (by simp only [Finset.mem_Icc] at hu; omega), zero_mul]]
  rcases lt_or_ge k 0 with hk | hk
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, cz_of_neg _ hk]
  lift k to ℕ using hk
  rw [cz_natCast, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_nbij' (fun u => (k + t - u).toNat) (fun i => (k : ℤ) + t - i) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    have h1 : k + t - u = ((k + t - u).toNat : ℤ) := by omega
    have h2 : u - t = ((k - (k + t - u).toNat : ℕ) : ℤ) := by omega
    rw [h1, h2, cz_natCast, cz_natCast]
    simp only [Int.toNat_natCast]

private theorem coeff_X_sub_C_mul_eq_cz {R : Type*} [Ring R] (y : R) (A : R[X]) (k : ℕ) :
    ((X - C y) * A).coeff k = cz A ((k : ℤ) - 1) - y * A.coeff k := by
  rw [sub_mul, coeff_sub, coeff_C_mul]
  rcases k with _ | k
  · rw [coeff_X_mul_zero, cz_of_neg A (by norm_num)]
  · rw [coeff_X_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, cz_natCast]

end Coeff

section PartialOrder

variable {R : Type*} [Semiring R] [PartialOrder R]

/-- A *normal* polynomial (Basu–Pollack–Roy, p. 47): positive leading coefficient, nonnegative
coefficients `aᵢ` with `aₖ aₖ₊₂ ≤ aₖ₊₁²`, and no zero coefficient between two nonzero ones. -/
def IsNormal (p : R[X]) : Prop :=
  0 < p.leadingCoeff ∧ (∀ i, 0 ≤ p.coeff i) ∧
    (∀ k, p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2) ∧
    ∀ i j h, i < j → j < h → p.coeff i ≠ 0 → p.coeff h ≠ 0 → p.coeff j ≠ 0

/-- The defining property of a normal polynomial. -/
theorem isNormal_def {p : R[X]} : IsNormal p ↔
    0 < p.leadingCoeff ∧ (∀ i, 0 ≤ p.coeff i) ∧
      (∀ k, p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2) ∧
      ∀ i j h, i < j → j < h → p.coeff i ≠ 0 → p.coeff h ≠ 0 → p.coeff j ≠ 0 :=
  Iff.rfl

/-- A normal polynomial has positive leading coefficient. -/
theorem IsNormal.leadingCoeff_pos {p : R[X]} (hp : IsNormal p) : 0 < p.leadingCoeff := hp.1

/-- A normal polynomial has nonnegative coefficients. -/
theorem IsNormal.coeff_nonneg {p : R[X]} (hp : IsNormal p) (i : ℕ) : 0 ≤ p.coeff i := hp.2.1 i

/-- The coefficients of a normal polynomial are log-concave. -/
theorem IsNormal.coeff_mul_coeff_add_two_le {p : R[X]} (hp : IsNormal p) (k : ℕ) :
    p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2 := hp.2.2.1 k

/-- A coefficient between two nonzero coefficients of a normal polynomial is nonzero. -/
theorem IsNormal.coeff_ne_zero_of_lt_of_lt {p : R[X]} (hp : IsNormal p) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hi : p.coeff i ≠ 0) (hk : p.coeff k ≠ 0) :
    p.coeff j ≠ 0 := hp.2.2.2 i j k hij hjk hi hk

/-- A normal polynomial is nonzero. -/
theorem IsNormal.ne_zero {p : R[X]} (hp : IsNormal p) : p ≠ 0 := by
  rintro rfl
  exact hp.1.ne' leadingCoeff_zero

/-- `1` is normal. -/
theorem isNormal_one [ZeroLEOneClass R] [Nontrivial R] : IsNormal (1 : R[X]) := by
  refine ⟨by simp, fun i ↦ ?_, fun k ↦ ?_, fun i j h hij hjh _ hh ↦ ?_⟩
  · rw [coeff_one]
    split_ifs <;> simp
  · simp [coeff_one]
  · have hh0 : h ≠ 0 := by omega
    simp [coeff_one, hh0] at hh

/-- Nonnegative coefficients with `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for `i ≤ j`: normality without the
condition `p ≠ 0`. -/
private def MulLe (p : R[X]) : Prop :=
  (∀ i, 0 ≤ p.coeff i) ∧ ∀ i j, i ≤ j → p.coeff i * p.coeff (j + 1) ≤ p.coeff (i + 1) * p.coeff j

private theorem cz_nonneg {p : R[X]} (hp : MulLe p) (n : ℤ) : 0 ≤ cz p n := by
  unfold cz
  split
  · exact hp.1 _
  · exact le_rfl

/-- The defining inequality of `MulLe`, for integer indices. -/
private theorem MulLe.cz_step [IsOrderedRing R] {p : R[X]} (hp : MulLe p) {i j : ℤ}
    (hij : i ≤ j) :
    cz p i * cz p (j + 1) ≤ cz p (i + 1) * cz p j := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [cz_of_neg p hi, zero_mul]
    exact mul_nonneg (cz_nonneg hp _) (cz_nonneg hp _)
  · lift i to ℕ using hi
    lift j to ℕ using (Int.natCast_nonneg i).trans hij
    simp only [cz_natCast_add_one, cz_natCast]
    exact hp.2 i j (by exact_mod_cast hij)

end PartialOrder

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Under `MulLe`, `a_α a_δ ≤ a_β a_γ` whenever `α ≤ β, γ` and `α + δ = β + γ`. -/
private theorem MulLe.cz_le [PartialOrder R] [IsOrderedRing R] {p : R[X]} (hp : MulLe p) :
    ∀ (n : ℕ) {α β γ δ : ℤ}, β - α = n → α ≤ γ → α + δ = β + γ →
      cz p α * cz p δ ≤ cz p β * cz p γ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α β γ δ hn hαγ hsum
  rcases eq_or_lt_of_le (Int.natCast_nonneg n) with h0 | hpos
  · have hβ : β = α := by omega
    subst hβ
    have hδ : δ = γ := by omega
    rw [hδ]
  rcases le_or_gt β γ with hβγ | hγβ
  · have h1 := hp.cz_step (i := α) (j := δ - 1) (by omega)
    have h2 := ih (n - 1) (by omega) (α := α + 1) (β := β) (γ := γ) (δ := δ - 1) (by omega)
      (by omega) (by omega)
    rw [sub_add_cancel] at h1
    exact h1.trans h2
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, γ - α = m := ⟨(γ - α).toNat, by omega⟩
    have := ih m (by omega) (α := α) (β := γ) (γ := β) (δ := δ) hm (by omega) (by omega)
    rwa [mul_comm (cz p γ)] at this

/-- **Normality by the inequalities `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ`**: `p` is normal exactly when `p ≠ 0`, its
coefficients are nonnegative, and `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for all `i ≤ j`. -/
theorem isNormal_iff_mul_le [LinearOrder R] [IsStrictOrderedRing R] {p : R[X]} :
    IsNormal p ↔ p ≠ 0 ∧ (∀ i, 0 ≤ p.coeff i) ∧
      ∀ i j, i ≤ j → p.coeff i * p.coeff (j + 1) ≤ p.coeff (i + 1) * p.coeff j := by
  constructor
  · rintro ⟨hlc, h0, hlog, hint⟩
    refine ⟨fun hp => by simp [hp] at hlc, h0, fun i j hij => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction n with
    | zero => rw [add_zero, mul_comm]
    | succ n ih =>
      by_cases hi : p.coeff i = 0
      · rw [hi, zero_mul]; exact mul_nonneg (h0 _) (h0 _)
      by_cases hj : p.coeff (i + (n + 1) + 1) = 0
      · rw [hj, mul_zero]; exact mul_nonneg (h0 _) (h0 _)
      have hm : 0 < p.coeff (i + n + 1) :=
        (h0 _).lt_of_ne (hint i _ _ (by omega) (by omega) hi hj).symm
      have hn : 0 < p.coeff (i + n) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact (h0 _).lt_of_ne (Ne.symm (by simpa using hi))
        · exact (h0 _).lt_of_ne (hint i _ _ (by omega) (by omega) hi hj).symm
      -- `ih` and log-concavity at `i + n` use the indices `i + n + 1` and `i + n + 2`; restate
      -- them with the goal's indices `i + (n + 1)` and `i + (n + 1) + 1`.
      have h1 : p.coeff i * p.coeff (i + (n + 1)) ≤ p.coeff (i + 1) * p.coeff (i + n) := by
        simpa only [add_assoc] using ih (by omega)
      have h2 : p.coeff (i + n) * p.coeff (i + (n + 1) + 1) ≤ p.coeff (i + (n + 1)) ^ 2 := by
        simpa only [add_assoc] using hlog (i + n)
      refine le_of_mul_le_mul_left ?_ hn
      calc _ = p.coeff i * (p.coeff (i + n) * p.coeff (i + (n + 1) + 1)) := by ring
        _ ≤ p.coeff i * p.coeff (i + (n + 1)) ^ 2 := mul_le_mul_of_nonneg_left h2 (h0 i)
        _ = p.coeff i * p.coeff (i + (n + 1)) * p.coeff (i + (n + 1)) := by ring
        _ ≤ p.coeff (i + 1) * p.coeff (i + n) * p.coeff (i + (n + 1)) :=
          mul_le_mul_of_nonneg_right h1 (h0 _)
        _ = _ := by ring
  · rintro ⟨hp, h0, hle⟩
    refine ⟨(coeff_natDegree (p := p) ▸ h0 p.natDegree).lt_of_ne (leadingCoeff_ne_zero.2 hp).symm,
      h0,
      fun k => by simpa [sq] using hle k (k + 1) (by omega), fun i j h hij hjh hi hh => ?_⟩
    -- `0 < aᵢ a_h ≤ aᵢ₊₁ a_{h-1}` gives `aᵢ₊₁ ≠ 0`; step from `i` towards `j`.
    have step (i : ℕ) (hih : i + 1 < h) (hi : p.coeff i ≠ 0) : p.coeff (i + 1) ≠ 0 := by
      intro h1
      have := hle i (h - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), h1, zero_mul] at this
      exact this.not_gt (mul_pos ((h0 i).lt_of_ne (Ne.symm hi)) ((h0 h).lt_of_ne (Ne.symm hh)))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing i with
    | zero => simpa using step i (by omega) hi
    | succ d ih =>
      -- `ih` at `i + 1` concerns the index `i + 1 + d + 1`; reassociate it to `i + (d + 1) + 1`.
      have := ih (i + 1) (step i (by omega) hi) (by omega) (by omega)
      rwa [add_right_comm i 1 d] at this

private theorem isNormal_iff_ne_zero_and_mulLe [LinearOrder R] [IsStrictOrderedRing R] {p : R[X]} :
    IsNormal p ↔ p ≠ 0 ∧ MulLe p := by
  unfold MulLe
  exact isNormal_iff_mul_le

/-- The coefficients of a normal polynomial satisfy `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for `i ≤ j`. -/
theorem IsNormal.coeff_mul_coeff_succ_le [LinearOrder R] [IsStrictOrderedRing R] {p : R[X]}
    (hp : IsNormal p) {i j : ℕ} (hij : i ≤ j) :
    p.coeff i * p.coeff (j + 1) ≤ p.coeff (i + 1) * p.coeff j :=
  (isNormal_iff_mul_le.1 hp).2.2 i j hij

end CommSemiring

section Factors

variable {R : Type*} [Ring R] [Nontrivial R]

/-- `X - r` is normal for `r ≤ 0` (Basu–Pollack–Roy, Lemma 2.41, p. 48). -/
theorem isNormal_X_sub_C [PartialOrder R] [IsOrderedRing R] {r : R} (hr : r ≤ 0) :
    IsNormal (X - C r) := by
  have hc (i : ℕ) (hi : 2 ≤ i) : (X - C r : R[X]).coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_sub_C]; omega)
  have h1 : (X - C r : R[X]).coeff 1 = 1 := by simp [coeff_X]
  refine ⟨by simp, fun i ↦ ?_, fun k ↦ ?_, fun i j h hij hjh _ hh ↦ absurd (hc h (by omega)) hh⟩
  · match i with
    | 0 => simpa using hr
    | 1 => rw [h1]; exact zero_le_one
    | i + 2 => rw [hc _ (by omega)]
  · rw [hc (k + 2) (by omega), mul_zero]
    match k with
    | 0 => rw [zero_add, h1, one_pow]; exact zero_le_one
    | k + 1 => rw [hc _ (by omega), zero_pow two_ne_zero]

/-- A quadratic `X² - 2s X + (s² + t²)` with `s ≤ 0` and `t² ≤ 3 s²`, that is, with roots
`s ± t i` in the sector `B`, is normal (Basu–Pollack–Roy, Lemma 2.42, p. 48). -/
theorem isNormal_X_sq_sub_C_mul_X_add_C [LinearOrder R] [IsOrderedRing R] {s t : R} (hs : s ≤ 0)
    (ht : t ^ 2 ≤ 3 * s ^ 2) :
    IsNormal (X ^ 2 - C (2 * s) * X + C (s ^ 2 + t ^ 2) : R[X]) := by
  have hc := coeff_X_sq_sub_C_mul_X_add_C s (s ^ 2 + t ^ 2)
  have hm : (X ^ 2 - C (2 * s) * X + C (s ^ 2 + t ^ 2) : R[X]).Monic := by monicity!
  have h2s : 0 ≤ -(2 * s) := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos zero_le_two hs)
  refine ⟨by rw [hm.leadingCoeff]; exact zero_lt_one, fun i ↦ ?_, fun k ↦ ?_,
    fun i j h hij hjh hi hh ↦ ?_⟩
  · rw [hc]
    split_ifs
    exacts [add_nonneg (sq_nonneg s) (sq_nonneg t), h2s, zero_le_one, le_rfl]
  · rcases k with _ | k
    · -- `s² + t² ≤ s² + 3 s² = (-(2 s))²`
      have h4 : (-(2 * s)) ^ 2 = s ^ 2 + 3 * s ^ 2 := by noncomm_ring
      rw [hc, hc, hc]
      simpa [h4] using ht
    · rw [hc (k + 1 + 2)]
      simpa using sq_nonneg _
  · rw [hc] at hi hh ⊢
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ h = 2 := by
      split_ifs at hh <;> first | omega | exact absurd rfl hh
    -- If `2 s = 0`, then `s = 0`, so `t² = 0` and the constant coefficient vanishes.
    intro h1
    have h2 : s + s = 0 := by
      rw [← two_mul]
      exact neg_eq_zero.1 (by simpa only [one_ne_zero, ite_false, ite_true] using h1)
    have hs0 : s = 0 :=
      le_antisymm hs (eq_neg_of_add_eq_zero_left h2 ▸ neg_nonneg.2 hs)
    subst hs0
    have ht0 : t ^ 2 = 0 := le_antisymm (by simpa using ht) (sq_nonneg t)
    simp [ht0] at hi

end Factors

section CommRing

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- The product of two polynomials with `MulLe` has `MulLe` (Basu–Pollack–Roy, Lemma 2.43). -/
private theorem MulLe.mul {p q : R[X]} (hp : MulLe p) (hq : MulLe q) :
    MulLe (p * q) := by
  refine ⟨coeff_mul_nonneg hp.1 hq.1, fun i j hij => ?_⟩
  set S := Finset.Icc (0 : ℤ) (j + 1)
  have c1 := cz_mul p q ((i : ℤ) + 1) 0 (S := S) (by intro u; simp only [S, Finset.mem_Icc]; omega)
  have c2 := cz_mul p q (j : ℤ) 1 (S := S) (by intro u; simp only [S, Finset.mem_Icc]; omega)
  have c3 := cz_mul p q (i : ℤ) 1 (S := S) (by intro u; simp only [S, Finset.mem_Icc]; omega)
  have c4 := cz_mul p q ((j : ℤ) + 1) 0 (S := S) (by intro u; simp only [S, Finset.mem_Icc]; omega)
  rw [cz_natCast_add_one] at c1 c4
  rw [cz_natCast] at c2 c3
  have key := Finset.sum_mul_sum_sub_sum_mul_sum_nonneg S (fun u => cz p ((i : ℤ) + 1 - u))
    (fun w => cz p ((j : ℤ) + 1 - w)) (fun u => cz q u) (fun u => cz q (u - 1))
    (fun u _ w _ huw => sub_nonneg.2 (hp.cz_le ((w - u).toNat) (α := i + 1 - w) (β := i + 1 - u)
      (γ := j + 1 - w) (δ := j + 1 - u) (by omega) (by omega) (by ring)))
    (fun u _ w _ huw => sub_nonneg.2 (by
      rw [mul_comm (cz q w)]
      exact hq.cz_le 1 (α := u - 1) (β := u) (γ := w - 1) (δ := w) (by omega) (by omega)
        (by ring)))
  simp only [add_zero, sub_zero] at c1 c4
  simp only [c1, c2, c3, c4] at key
  exact sub_nonneg.1 key

end CommRing

section LinearOrder

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- If `A` has `MulLe`, then `(X - y) A` has at most one sign variation. -/
private theorem MulLe.signVariations_X_sub_C_mul_le_one [IsStrictOrderedRing R] {A : R[X]}
    (hA : MulLe A) (y : R) : ((X - C y) * A).signVariations ≤ 1 := by
  refine signVariations_le_one_of_coeff_pos_imp_nonneg fun k m hkm hk => ?_
  rw [coeff_X_sub_C_mul_eq_cz] at hk ⊢
  rw [← cz_natCast] at hk ⊢
  have h1 := hA.cz_le 1 (α := (k : ℤ) - 1) (β := k) (γ := (m : ℤ) - 1) (δ := m) (by ring)
    (by omega) (by ring)
  have h2 := cz_nonneg hA (k : ℤ)
  have h3 := cz_nonneg hA ((m : ℤ) - 1)
  rcases le_or_gt y 0 with hy | hy
  · exact sub_nonneg.2 ((mul_nonpos_of_nonpos_of_nonneg hy (cz_nonneg hA _)).trans h3)
  have h5 : 0 < cz A ((k : ℤ) - 1) := by nlinarith
  nlinarith [cz_nonneg hA (m : ℤ)]

/-- **The product of normal polynomials is normal** (Basu–Pollack–Roy, Lemma 2.43, p. 48). -/
theorem IsNormal.mul [IsStrictOrderedRing R] {p q : R[X]} (hp : IsNormal p) (hq : IsNormal q) :
    IsNormal (p * q) := by
  obtain ⟨hp0, hp'⟩ := isNormal_iff_ne_zero_and_mulLe.1 hp
  obtain ⟨hq0, hq'⟩ := isNormal_iff_ne_zero_and_mulLe.1 hq
  exact isNormal_iff_ne_zero_and_mulLe.2 ⟨mul_ne_zero hp0 hq0, MulLe.mul hp' hq'⟩

/-- A normal polynomial has no sign variation. -/
theorem IsNormal.signVariations_eq_zero {R : Type*} [Semiring R] [LinearOrder R] {p : R[X]}
    (hp : IsNormal p) :
    p.signVariations = 0 :=
  signVariations_eq_zero_of_forall_coeff_nonneg hp.coeff_nonneg

/-- **One sign variation.** If `A` is normal and `x > 0`, then `(X - x) A` has exactly one sign
variation (Basu–Pollack–Roy, Proposition 2.44, p. 49). -/
theorem IsNormal.signVariations_X_sub_C_mul [IsStrictOrderedRing R] {A : R[X]} (hA : IsNormal A)
    {x : R} (hx : 0 < x) : ((X - C x) * A).signVariations = 1 := by
  have hne : (X - C x) * A ≠ 0 := mul_ne_zero (X_sub_C_ne_zero x) hA.ne_zero
  have hge : 0 < ((X - C x) * A).signVariations :=
    lt_of_lt_of_le (Multiset.countP_pos.2 ⟨x, (mem_roots hne).2 (by simp), hx⟩)
      (roots_countP_pos_le_signVariations _)
  have hle := MulLe.signVariations_X_sub_C_mul_le_one (isNormal_iff_ne_zero_and_mulLe.1 hA).2 x
  omega

end LinearOrder

end Polynomial
