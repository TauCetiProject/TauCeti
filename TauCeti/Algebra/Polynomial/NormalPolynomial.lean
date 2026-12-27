/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Polynomial.Coeff.Basic
import TauCeti.Algebra.Polynomial.Coeff.SignVariations
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# Normal polynomials over ordered rings

A polynomial over an ordered semiring is *normal* (`Polynomial.IsNormal`, Basu–Pollack–Roy, p. 47)
if its leading coefficient is positive, its coefficients `aᵢ` are nonnegative and log-concave,
`aₖ aₖ₊₂ ≤ aₖ₊₁²`, and no zero coefficient lies between two nonzero ones. Over a linearly ordered
commutative semiring this is equivalent (`Polynomial.isNormal_iff_mul_le`) to the conditions that
`p ≠ 0`, the coefficients are nonnegative and `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for all `i ≤ j`. The nonzero
coefficients of a normal polynomial are exactly those between its trailing degree and its degree
(`Polynomial.IsNormal.coeff_pos_iff`).

Products of normal polynomials are normal (`Polynomial.IsNormal.mul`, Lemma 2.43).
The linear and quadratic factors `X - r` for `r ≤ 0` and `X² - 2s X + (s² + t²)` for
`s ≤ 0`, `t² ≤ 3 s²` are normal (`Polynomial.isNormal_X_sub_C` and
`Polynomial.isNormal_X_sq_sub_C_mul_X_add_C`, Lemmas 2.41 and 2.42). More precisely, `X + c` is
normal exactly when `c ≥ 0`, and the monic quadratic `X² + bX + c` exactly when `b ≥ 0` and
`0 ≤ c ≤ b²` (`Polynomial.isNormal_X_add_C_iff`, `Polynomial.isNormal_X_sq_add_C_mul_X_add_C_iff`);
powers and finite products of normal polynomials are normal (`Polynomial.IsNormal.pow`,
`Polynomial.IsNormal.multiset_prod`, `Polynomial.IsNormal.prod`). For normal `A` and `x > 0`,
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

/-- The positive coefficients of a normal polynomial are exactly those between its trailing
degree and its degree. -/
theorem IsNormal.coeff_pos_iff {p : R[X]} (hp : IsNormal p) {n : ℕ} :
    0 < p.coeff n ↔ p.natTrailingDegree ≤ n ∧ n ≤ p.natDegree := by
  refine ⟨fun h ↦ ⟨natTrailingDegree_le_of_ne_zero h.ne', le_natDegree_of_ne_zero h.ne'⟩,
    fun ⟨h₁, h₂⟩ ↦ (hp.coeff_nonneg n).lt_of_ne' ?_⟩
  have ht : p.coeff p.natTrailingDegree ≠ 0 := trailingCoeff_eq_zero.not.2 hp.ne_zero
  have hd : p.coeff p.natDegree ≠ 0 := hp.leadingCoeff_pos.ne'
  rcases h₁.eq_or_lt with rfl | h₁
  · exact ht
  rcases h₂.eq_or_lt with rfl | h₂
  · exact hd
  exact hp.coeff_ne_zero_of_lt_of_lt h₁ h₂ ht hd

/-- The zero polynomial is not normal. -/
@[simp]
theorem not_isNormal_zero : ¬ IsNormal (0 : R[X]) := fun h => h.ne_zero rfl

/-- `1` is normal. -/
@[simp]
theorem isNormal_one [ZeroLEOneClass R] [Nontrivial R] : IsNormal (1 : R[X]) := by
  refine ⟨by simp, fun i ↦ ?_, fun k ↦ ?_, fun i j h hij hjh _ hh ↦ ?_⟩
  · rw [coeff_one]
    split_ifs <;> simp
  · simp [coeff_one]
  · have hh0 : h ≠ 0 := by omega
    simp [coeff_one, hh0] at hh

/-- The coefficients of a normal polynomial, extended by zero to negative exponents, are
nonnegative. -/
private theorem IsNormal.coeff_toLaurent_nonneg {p : R[X]} (hp : IsNormal p) (n : ℤ) :
    0 ≤ p.toLaurent.coeff n := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg p hn]
  · lift n to ℕ using hn
    rw [LaurentPolynomial.coeff_toLaurent_natCast]
    exact hp.coeff_nonneg n

end PartialOrder

section CommSemiring

variable {R : Type*} [CommSemiring R]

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

/-- The coefficients of a normal polynomial satisfy `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for `i ≤ j`. -/
theorem IsNormal.coeff_mul_coeff_succ_le [LinearOrder R] [IsStrictOrderedRing R] {p : R[X]}
    (hp : IsNormal p) {i j : ℕ} (hij : i ≤ j) :
    p.coeff i * p.coeff (j + 1) ≤ p.coeff (i + 1) * p.coeff j :=
  (isNormal_iff_mul_le.1 hp).2.2 i j hij

/-- The inequality `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for `i ≤ j`, for the coefficients of a normal polynomial
extended by zero to negative exponents. -/
private theorem IsNormal.coeff_toLaurent_mul_succ_le [LinearOrder R] [IsStrictOrderedRing R]
    {p : R[X]} (hp : IsNormal p) {i j : ℤ} (hij : i ≤ j) :
    p.toLaurent.coeff i * p.toLaurent.coeff (j + 1) ≤
      p.toLaurent.coeff (i + 1) * p.toLaurent.coeff j := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg p hi, zero_mul]
    exact mul_nonneg (hp.coeff_toLaurent_nonneg _) (hp.coeff_toLaurent_nonneg _)
  · lift i to ℕ using hi
    lift j to ℕ using (Int.natCast_nonneg i).trans hij
    simp only [← Nat.cast_succ, LaurentPolynomial.coeff_toLaurent_natCast]
    exact hp.coeff_mul_coeff_succ_le (by exact_mod_cast hij)

/-- For the coefficients `aₙ` of a normal polynomial, extended by zero to negative exponents,
`a_α a_δ ≤ a_β a_γ` whenever `α ≤ β, γ` and `α + δ = β + γ`. -/
private theorem IsNormal.coeff_toLaurent_mul_le [LinearOrder R] [IsStrictOrderedRing R]
    {p : R[X]} (hp : IsNormal p) :
    ∀ (n : ℕ) {α β γ δ : ℤ}, β - α = n → α ≤ γ → α + δ = β + γ →
      p.toLaurent.coeff α * p.toLaurent.coeff δ ≤ p.toLaurent.coeff β * p.toLaurent.coeff γ := by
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
  · have h1 := hp.coeff_toLaurent_mul_succ_le (i := α) (j := δ - 1) (by omega)
    have h2 := ih (n - 1) (by omega) (α := α + 1) (β := β) (γ := γ) (δ := δ - 1) (by omega)
      (by omega) (by omega)
    rw [sub_add_cancel] at h1
    exact h1.trans h2
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, γ - α = m := ⟨(γ - α).toNat, by omega⟩
    have := ih m (by omega) (α := α) (β := γ) (γ := β) (δ := δ) hm (by omega) (by omega)
    rwa [mul_comm (p.toLaurent.coeff γ)] at this

end CommSemiring

section Witnesses

variable {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The linear polynomial `X + c` is normal exactly when `c ≥ 0`. -/
@[simp]
theorem isNormal_X_add_C_iff {c : R} : IsNormal (X + C c) ↔ 0 ≤ c := by
  refine ⟨fun h ↦ by simpa using h.coeff_nonneg 0, fun hc ↦ ⟨by simp, fun k ↦ ?_, fun k ↦ ?_,
    fun i j k hij hjk _ hk ↦ ?_⟩⟩
  · rcases k with _ | _ | k <;> simp [coeff_X, coeff_C, hc]
  · rcases k with _ | k <;> simp [coeff_X, coeff_C]
  · have : k ≤ 1 := by
      by_contra h
      exact hk (by simp [coeff_X, coeff_C, show k ≠ 1 by omega, show k ≠ 0 by omega])
    omega

variable (R) in
/-- The polynomial `X` is normal. -/
@[simp]
theorem isNormal_X : IsNormal (X : R[X]) := by
  simpa using (isNormal_X_add_C_iff (c := (0 : R))).2 le_rfl

/-- The monic quadratic polynomial `X² + bX + c` is normal exactly when `b ≥ 0` and
`0 ≤ c ≤ b²`. -/
@[simp]
theorem isNormal_X_sq_add_C_mul_X_add_C_iff {b c : R} :
    IsNormal (X ^ 2 + C b * X + C c) ↔ 0 ≤ b ∧ 0 ≤ c ∧ c ≤ b ^ 2 := by
  set f : R[X] := X ^ 2 + C b * X + C c
  have h0 : f.coeff 0 = c := by simp [f]
  have h1 : f.coeff 1 = b := by simp [f]
  have h2 : f.coeff 2 = 1 := by simp [f]
  have h3 (k : ℕ) : f.coeff (k + 3) = 0 := by simp [f, coeff_X_pow]
  refine ⟨fun h ↦ ⟨h1 ▸ h.coeff_nonneg 1, h0 ▸ h.coeff_nonneg 0, ?_⟩, fun ⟨hb, hc, hcb⟩ ↦
    ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun i j k hij hjk hi hk ↦ ?_⟩⟩
  · simpa [h0, h1, h2] using h.coeff_mul_coeff_add_two_le 0
  · have hf : f = C 1 * X ^ 2 + C b * X + C c := by simp [f]
    rw [hf, leadingCoeff_quadratic one_ne_zero]
    exact one_pos
  · rcases k with _ | _ | _ | k
    exacts [h0 ▸ hc, h1 ▸ hb, h2 ▸ zero_le_one, (h3 k).ge]
  · rcases k with _ | _ | k
    · simpa [h0, h1, h2] using hcb
    · simp [h1, h2, h3 0]
    · simp [h3]
  · -- the only possible internal zero is the coefficient `b`, and `0 < c ≤ b²` excludes it
    have hk2 : k ≤ 2 := by
      by_contra h
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      exact hk (h3 k)
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by omega
    rw [h1]
    rintro rfl
    rw [h0] at hi
    exact hi (le_antisymm (by simpa using hcb) hc)

end Witnesses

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
  have hc := coeff_X_sq_sub_C_mul_X_add_C (2 * s) (s ^ 2 + t ^ 2)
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

section LinearOrder

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- The inequality `cᵢ cⱼ₊₁ ≤ cᵢ₊₁ cⱼ` for `i ≤ j`, for the coefficients of a product of normal
polynomials. It is a `2 × 2` minor of the product of the matrices `p_{r-u}` and `q_{u-t}`, whose
minors on increasing pairs `u < w` are nonnegative. -/
private theorem IsNormal.coeff_mul_mul_coeff_succ_le [IsStrictOrderedRing R] {p q : R[X]}
    (hp : IsNormal p) (hq : IsNormal q) {i j : ℕ} (hij : i ≤ j) :
    (p * q).coeff i * (p * q).coeff (j + 1) ≤ (p * q).coeff (i + 1) * (p * q).coeff j := by
  set S := Finset.Icc (0 : ℤ) (j + 1) with hS
  let P : Matrix ℤ S R := .of fun r u => p.toLaurent.coeff (r - u)
  let Q : Matrix S ℤ R := .of fun u t => q.toLaurent.coeff (u - t)
  have hPQ (r t : ℤ) (hr : r ≤ j + 1) (ht : 0 ≤ t) :
      (P * Q) r t = (p * q).toLaurent.coeff (r - t) := by
    rw [Matrix.mul_apply, map_mul, ← LaurentPolynomial.sum_coeff_sub_mul_coeff_sub (S := S)]
    · exact Finset.sum_coe_sort S fun u => p.toLaurent.coeff (r - u) * q.toLaurent.coeff (u - t)
    · intro u hu
      rcases lt_or_ge u 0 with h | h
      · rw [LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg q (by omega), mul_zero]
      · rw [LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg p (by
          simp only [hS, Finset.mem_Icc] at hu; omega), zero_mul]
  have key := Matrix.pairMinor_mul_nonneg (g := P) (h := Q) (p := ((i : ℤ) + 1, (j : ℤ) + 1))
    (q := (0, 1))
    (fun u w huw => by
      have huw : (u : ℤ) < w := huw
      simp only [Matrix.pairMinor_eq, P, Matrix.of_apply, sub_nonneg]
      exact hp.coeff_toLaurent_mul_le (w - u : ℤ).toNat (by omega) (by omega) (by ring))
    (fun u w huw => by
      have huw : (u : ℤ) < w := huw
      simp only [Matrix.pairMinor_eq, Q, Matrix.of_apply, sub_nonneg, sub_zero]
      exact hq.coeff_toLaurent_mul_le 1 (by ring) (by omega) (by ring))
  simp only [Matrix.pairMinor_eq] at key
  rw [hPQ _ _ (by omega) le_rfl, hPQ _ _ le_rfl zero_le_one, hPQ _ _ (by omega) zero_le_one,
    hPQ _ _ le_rfl le_rfl, sub_nonneg] at key
  simpa only [← LaurentPolynomial.coeff_toLaurent_natCast, Nat.cast_succ, sub_zero,
    add_sub_cancel_right] using key

/-- If `A` is normal, then `(X - y) A` has at most one sign variation. -/
private theorem IsNormal.signVariations_X_sub_C_mul_le_one [IsStrictOrderedRing R] {A : R[X]}
    (hA : IsNormal A) (y : R) : ((X - C y) * A).signVariations ≤ 1 := by
  refine signVariations_le_one_of_coeff_pos_imp_nonneg fun k m hkm hk => ?_
  rw [← LaurentPolynomial.coeff_toLaurent_natCast,
    LaurentPolynomial.coeff_toLaurent_X_sub_C_mul] at hk ⊢
  have h1 := hA.coeff_toLaurent_mul_le 1 (α := (k : ℤ) - 1) (β := k) (γ := (m : ℤ) - 1) (δ := m)
    (by ring) (by omega) (by ring)
  have h2 := hA.coeff_toLaurent_nonneg (k : ℤ)
  have h3 := hA.coeff_toLaurent_nonneg ((m : ℤ) - 1)
  have h4 := hA.coeff_toLaurent_nonneg (m : ℤ)
  rcases le_or_gt y 0 with hy | hy
  · exact sub_nonneg.2 ((mul_nonpos_of_nonpos_of_nonneg hy h4).trans h3)
  have h5 : 0 < A.toLaurent.coeff ((k : ℤ) - 1) := by nlinarith
  nlinarith

/-- **The product of normal polynomials is normal** (Basu–Pollack–Roy, Lemma 2.43, p. 48). -/
theorem IsNormal.mul [IsStrictOrderedRing R] {p q : R[X]} (hp : IsNormal p) (hq : IsNormal q) :
    IsNormal (p * q) :=
  isNormal_iff_mul_le.2 ⟨mul_ne_zero hp.ne_zero hq.ne_zero,
    coeff_mul_nonneg hp.coeff_nonneg hq.coeff_nonneg,
    fun _ _ hij => hp.coeff_mul_mul_coeff_succ_le hq hij⟩

/-- Powers of normal polynomials are normal. -/
theorem IsNormal.pow [IsStrictOrderedRing R] {p : R[X]} (hp : IsNormal p) (n : ℕ) :
    IsNormal (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- The product of a multiset of normal polynomials is normal. -/
theorem IsNormal.multiset_prod [IsStrictOrderedRing R] {s : Multiset R[X]}
    (hs : ∀ p ∈ s, IsNormal p) : IsNormal s.prod :=
  Multiset.prod_induction _ _ (fun _ _ ↦ IsNormal.mul) isNormal_one hs

/-- A finite product of normal polynomials is normal. -/
theorem IsNormal.prod [IsStrictOrderedRing R] {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hs : ∀ i ∈ s, IsNormal (f i)) : IsNormal (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ ↦ IsNormal.mul) isNormal_one hs

/-- A normal polynomial has no sign variation. -/
theorem IsNormal.signVariations_eq_zero {R : Type*} [Semiring R] [LinearOrder R] {p : R[X]}
    (hp : IsNormal p) :
    p.signVariations = 0 :=
  signVariations_eq_zero_of_forall_coeff_nonneg hp.coeff_nonneg

/-- **One sign variation.** If `A` is normal and `x > 0`, then `(X - x) A` has exactly one sign
variation (Basu–Pollack–Roy, Proposition 2.44, p. 49). -/
theorem IsNormal.signVariations_X_sub_C_mul [IsStrictOrderedRing R] {A : R[X]} (hA : IsNormal A)
    {x : R} (hx : 0 < x) : ((X - C x) * A).signVariations = 1 := by
  have hge := succ_signVariations_le_X_sub_C_mul hx hA.ne_zero
  have hle := hA.signVariations_X_sub_C_mul_le_one x
  omega

end LinearOrder

end Polynomial
