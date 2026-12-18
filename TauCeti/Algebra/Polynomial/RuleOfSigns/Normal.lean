/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Polynomial.Coeff.SignVariations

/-!
# Normal polynomials

A polynomial `A = ∑ aₖ Xᵏ` over an ordered ring is *normal* (`Polynomial.IsNormal`) if its
leading coefficient is positive, all its coefficients are nonnegative, the coefficients are
log-concave, `aₖ aₖ₊₂ ≤ aₖ₊₁²`, and no zero coefficient lies between two nonzero ones. So the
nonzero coefficients of a normal polynomial are exactly those between its trailing degree and its
degree (`Polynomial.IsNormal.coeff_pos_iff`), and they satisfy the log-concavity inequalities
`aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for all `i ≤ j` (`Polynomial.IsNormal.coeff_mul_coeff_succ_le`).

Normal polynomials are closed under products (`Polynomial.IsNormal.mul`), and multiplying a normal
polynomial by `X - x` with `x > 0` produces exactly one sign variation
(`Polynomial.IsNormal.signVariations_X_sub_C_mul`). The linear polynomial `X + c` is normal
exactly when `c ≥ 0`, and the monic quadratic `X² + bX + c` exactly when `b ≥ 0` and
`0 ≤ c ≤ b²` (`Polynomial.isNormal_X_add_C_iff`,
`Polynomial.isNormal_X_sq_add_C_mul_X_add_C_iff`). Over a real closed field these are the monic
real factors of degree at most `2` whose complex roots lie in the closed sector `Re z ≤ 0`,
`(Im z)² ≤ 3 (Re z)²`: the roots `s ± t i` of `X² - 2sX + s² + t²` lie there exactly when
`b = -2s ≥ 0` and `c = s² + t² ≤ 4s² = b²`. This is how normal polynomials relate the location of
the complex roots of a polynomial to its sign variations in the theorem of three circles.

The product is handled through `2 × 2` minors: the coefficients of `p * q` are the entries of a
product of Toeplitz matrices of coefficients, so the minor `c_{k+1}² - c_k c_{k+2}` is a sum of
products of minors of the two factors by the Cauchy–Binet formula
(`Finset.sum_mul_sum_le_sum_mul_sum_of_nonneg_minors`), and these are nonnegative by the
log-concavity of the factors.

## Main declarations

* `Polynomial.IsNormal`: the normal polynomials.
* `Polynomial.IsNormal.mul`: the product of two normal polynomials is normal.
* `Polynomial.IsNormal.signVariations_X_sub_C_mul`: `(X - x) A` has exactly one sign variation
  for normal `A` and `x > 0`.

## References

* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006: the definition of normal polynomials (p. 47), Lemma 2.43 (p. 48) and
  Proposition 2.44 (p. 49).
-/

public section

open Finset

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- A polynomial over an ordered semiring is *normal* if its leading coefficient is positive, its
coefficients `aₖ` are nonnegative and log-concave, `aₖ aₖ₊₂ ≤ aₖ₊₁²`, and no zero coefficient
lies between two nonzero ones (Basu–Pollack–Roy, p. 47). -/
structure IsNormal (p : R[X]) : Prop where
  /-- The leading coefficient is positive. -/
  leadingCoeff_pos : 0 < p.leadingCoeff
  /-- All coefficients are nonnegative. -/
  coeff_nonneg (k : ℕ) : 0 ≤ p.coeff k
  /-- The coefficients are log-concave. -/
  coeff_mul_coeff_add_two_le_sq (k : ℕ) : p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2
  /-- No zero coefficient lies between two nonzero ones. -/
  coeff_ne_zero_of_lt_of_lt {i j k : ℕ} (hij : i < j) (hjk : j < k) (hi : p.coeff i ≠ 0)
    (hk : p.coeff k ≠ 0) : p.coeff j ≠ 0

namespace IsNormal

variable {p : R[X]}

/-- A normal polynomial is nonzero. -/
theorem ne_zero (hp : IsNormal p) : p ≠ 0 := by
  rintro rfl
  simpa using hp.leadingCoeff_pos

/-- The positive coefficients of a normal polynomial are exactly those between its trailing
degree and its degree. -/
theorem coeff_pos_iff (hp : IsNormal p) {n : ℕ} :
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

end IsNormal

variable [IsStrictOrderedRing R]

variable (R) in
/-- The constant polynomial `1` is normal. -/
@[simp]
theorem isNormal_one : IsNormal (1 : R[X]) where
  leadingCoeff_pos := by simp
  coeff_nonneg k := by rw [coeff_one]; split_ifs <;> simp
  coeff_mul_coeff_add_two_le_sq k := by simp [coeff_one]
  coeff_ne_zero_of_lt_of_lt {i j k} hij hjk hi hk := by
    rw [coeff_one] at hi hk
    split_ifs at hi hk <;> first | exact absurd rfl hi | exact absurd rfl hk | omega

/-- The linear polynomial `X + c` is normal exactly when `c ≥ 0`. -/
@[simp]
theorem isNormal_X_add_C_iff {c : R} : IsNormal (X + C c) ↔ 0 ≤ c := by
  refine ⟨fun h ↦ by simpa using h.coeff_nonneg 0, fun hc ↦ ⟨by simp, fun k ↦ ?_, fun k ↦ ?_,
    fun {i j k} hij hjk _ hk ↦ ?_⟩⟩
  · rcases k with _ | _ | k <;> simp [coeff_X, coeff_C, hc]
  · rcases k with _ | k <;> simp [coeff_X, coeff_C]
  · have : k ≤ 1 := by
      by_contra h
      exact hk (by simp [coeff_X, coeff_C, show 1 ≠ k by omega, show k ≠ 0 by omega])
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
    ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun {i j k} hij hjk hi hk ↦ ?_⟩⟩
  · simpa [h0, h1, h2] using h.coeff_mul_coeff_add_two_le_sq 0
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

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {p : R[X]}

/-- The coefficients `aₖ` of a normal polynomial satisfy `aᵢ aⱼ₊₁ ≤ aᵢ₊₁ aⱼ` for all `i ≤ j`: the
quotients `aₖ / aₖ₊₁` increase along the nonzero coefficients. -/
theorem IsNormal.coeff_mul_coeff_succ_le (hp : IsNormal p) {i j : ℕ} (hij : i ≤ j) :
    p.coeff i * p.coeff (j + 1) ≤ p.coeff (i + 1) * p.coeff j := by
  induction j, hij using Nat.le_induction with
  | base => rw [mul_comm]
  | succ j hij ih =>
    rcases (hp.coeff_nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
      exact mul_nonneg (hp.coeff_nonneg _) (hp.coeff_nonneg _)
    rcases (hp.coeff_nonneg (j + 2)).eq_or_lt with hj | hj
    · rw [← hj, mul_zero]
      exact mul_nonneg (hp.coeff_nonneg _) (hp.coeff_nonneg _)
    have hpos : 0 < p.coeff (j + 1) := (hp.coeff_nonneg _).lt_of_ne'
      (hp.coeff_ne_zero_of_lt_of_lt (by omega) (by omega) hi.ne' hj.ne')
    -- multiply the inequality for `j` by `a_{j+2}` and use log-concavity at `j`
    refine le_of_mul_le_mul_right ?_ hpos
    have h₁ := mul_le_mul_of_nonneg_right ih (hp.coeff_nonneg (j + 2))
    have h₂ := mul_le_mul_of_nonneg_left (hp.coeff_mul_coeff_add_two_le_sq j)
      (hp.coeff_nonneg (i + 1))
    calc p.coeff i * p.coeff (j + 1 + 1) * p.coeff (j + 1)
        = p.coeff i * p.coeff (j + 1) * p.coeff (j + 2) := by ring
      _ ≤ p.coeff (i + 1) * (p.coeff j * p.coeff (j + 2)) := h₁.trans_eq (by ring)
      _ ≤ p.coeff (i + 1) * p.coeff (j + 1) ^ 2 := h₂
      _ = p.coeff (i + 1) * p.coeff (j + 1) * p.coeff (j + 1) := by ring

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {p q : R[X]}

/-- The minors `aᵢ aⱼ₋₁ - aⱼ aᵢ₋₁`, `i ≤ j`, of the coefficients of a normal polynomial and of
its shift `X * p` are nonnegative. -/
private theorem IsNormal.coeff_mul_coeff_X_mul_sub_nonneg (hp : IsNormal p) {i j : ℕ}
    (hij : i ≤ j) : 0 ≤ p.coeff i * (X * p).coeff j - p.coeff j * (X * p).coeff i := by
  rcases j with _ | j
  · obtain rfl : i = 0 := by omega
    rw [sub_self]
  rcases i with _ | i
  · rw [coeff_X_mul_zero, mul_zero, sub_zero, coeff_X_mul]
    exact mul_nonneg (hp.coeff_nonneg _) (hp.coeff_nonneg _)
  rw [coeff_X_mul, coeff_X_mul, sub_nonneg]
  exact (hp.coeff_mul_coeff_succ_le (by omega : i ≤ j)).trans_eq' (mul_comm _ _)

/-- The coefficients of the product of two normal polynomials are log-concave. -/
private theorem IsNormal.coeff_mul_coeff_add_two_le_sq_mul (hp : IsNormal p) (hq : IsNormal q)
    (k : ℕ) : (p * q).coeff k * (p * q).coeff (k + 2) ≤ (p * q).coeff (k + 1) ^ 2 := by
  -- `w n i` is the coefficient of `q` of degree `n - i`, and `0` for `i > n`
  set w : ℕ → ℕ → R := fun n i ↦ if i ≤ n then q.coeff (n - i) else 0 with hw
  have hw0 (n i : ℕ) : 0 ≤ w n i := by
    simp only [hw]
    split_ifs
    exacts [hq.coeff_nonneg _, le_rfl]
  have key (r : R[X]) {n : ℕ} (hn : n < k + 3) :
      (r * q).coeff n = ∑ i ∈ range (k + 3), r.coeff i * w n i := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ r.coeff i * q.coeff j),
      ← sum_range_add_sum_Ico _ (show n + 1 ≤ k + 3 by omega),
      sum_eq_zero (s := Ico (n + 1) (k + 3)) fun i hi ↦ by
        rw [mem_Ico] at hi; simp only [hw, ite_eq_right (by omega : ¬i ≤ n), mul_zero], add_zero]
    exact sum_congr rfl fun i hi ↦ by
      rw [mem_range] at hi; simp only [hw, ite_eq_left (by omega : i ≤ n)]
  have hX (n : ℕ) : (X * p * q).coeff (n + 1) = (p * q).coeff n := by
    rw [mul_assoc, coeff_X_mul]
  -- the minors `w (k + 1) i * w (k + 2) j - w (k + 1) j * w (k + 2) i`, `i ≤ j`, are nonnegative
  have hW (i j : ℕ) (hij : i ≤ j) : 0 ≤ w (k + 1) i * w (k + 2) j - w (k + 1) j * w (k + 2) i := by
    by_cases hj : j ≤ k + 1
    · simp only [hw, ite_eq_left hj, ite_eq_left (hij.trans hj),
        ite_eq_left (show j ≤ k + 2 by omega), ite_eq_left (show i ≤ k + 2 by omega)]
      rw [show k + 2 - j = k + 1 - j + 1 by omega, show k + 2 - i = k + 1 - i + 1 by omega,
        sub_nonneg]
      exact (hq.coeff_mul_coeff_succ_le (show k + 1 - j ≤ k + 1 - i by omega)).trans_eq
        (mul_comm _ _)
    · rw [show w (k + 1) j = 0 from ite_eq_right hj, zero_mul, sub_zero]
      exact mul_nonneg (hw0 _ _) (hw0 _ _)
  have h := sum_mul_sum_le_sum_mul_sum_of_nonneg_minors (range (k + 3)) p.coeff (X * p).coeff
    (w (k + 1)) (w (k + 2)) fun i _ j _ ↦ by
      rcases le_total i j with hij | hij
      · exact mul_nonneg (hp.coeff_mul_coeff_X_mul_sub_nonneg hij) (hW i j hij)
      · exact (mul_nonneg (hp.coeff_mul_coeff_X_mul_sub_nonneg hij) (hW j i hij)).trans_eq
          (by ring)
  rw [← key p (by omega), ← key (X * p) (by omega), ← key p (by omega), ← key (X * p) (by omega),
    hX, hX] at h
  rw [sq, mul_comm]
  exact h

/-- **The product of normal polynomials is normal** (Basu–Pollack–Roy, Lemma 2.43). -/
theorem IsNormal.mul (hp : IsNormal p) (hq : IsNormal q) : IsNormal (p * q) where
  leadingCoeff_pos := by
    rw [leadingCoeff_mul]
    exact mul_pos hp.leadingCoeff_pos hq.leadingCoeff_pos
  coeff_nonneg k := by
    rw [coeff_mul]
    exact sum_nonneg fun ij _ ↦ mul_nonneg (hp.coeff_nonneg _) (hq.coeff_nonneg _)
  coeff_mul_coeff_add_two_le_sq := hp.coeff_mul_coeff_add_two_le_sq_mul hq
  coeff_ne_zero_of_lt_of_lt {i j k} hij hjk hi hk := by
    have ht := natTrailingDegree_le_of_ne_zero hi
    have hd := le_natDegree_of_ne_zero hk
    rw [natTrailingDegree_mul hp.ne_zero hq.ne_zero] at ht
    rw [natDegree_mul hp.ne_zero hq.ne_zero] at hd
    have htp := p.natTrailingDegree_le_natDegree
    have htq := q.natTrailingDegree_le_natDegree
    -- split `j` as `j₁ + (j - j₁)` with both coefficients positive
    set j₁ := max p.natTrailingDegree (j - q.natDegree)
    have h₁ : 0 < p.coeff j₁ := hp.coeff_pos_iff.2 ⟨le_max_left _ _, by omega⟩
    have h₂ : 0 < q.coeff (j - j₁) := hq.coeff_pos_iff.2 ⟨by omega, by omega⟩
    refine (lt_of_lt_of_le (mul_pos h₁ h₂) ?_).ne'
    rw [coeff_mul]
    exact single_le_sum (f := fun ij : ℕ × ℕ ↦ p.coeff ij.1 * q.coeff ij.2)
      (fun ij _ ↦ mul_nonneg (hp.coeff_nonneg _) (hq.coeff_nonneg _))
      (by rw [mem_antidiagonal]; omega : (j₁, j - j₁) ∈ antidiagonal j)

/-- Powers of normal polynomials are normal. -/
theorem IsNormal.pow (hp : IsNormal p) (n : ℕ) : IsNormal (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- The product of a multiset of normal polynomials is normal. -/
theorem IsNormal.multiset_prod {s : Multiset R[X]} (hs : ∀ p ∈ s, IsNormal p) :
    IsNormal s.prod :=
  Multiset.prod_induction _ _ (fun _ _ ↦ IsNormal.mul) (isNormal_one R) hs

/-- A finite product of normal polynomials is normal. -/
theorem IsNormal.prod {ι : Type*} {s : Finset ι} {f : ι → R[X]} (hs : ∀ i ∈ s, IsNormal (f i)) :
    IsNormal (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ ↦ IsNormal.mul) (isNormal_one R) hs

/-- Along the positive coefficients of a normal polynomial, `aᵢ ≥ x aᵢ₊₁` propagates upwards. -/
private theorem IsNormal.mul_coeff_add_two_le (hq : IsNormal q) {x : R} {i : ℕ}
    (hi : x * q.coeff (i + 1) ≤ q.coeff i) (hpos : 0 < q.coeff (i + 1)) :
    x * q.coeff (i + 2) ≤ q.coeff (i + 1) := by
  refine le_of_mul_le_mul_right ?_ hpos
  have h₁ := mul_le_mul_of_nonneg_right hi (hq.coeff_nonneg (i + 2))
  have h₂ := hq.coeff_mul_coeff_add_two_le_sq i
  nlinarith

/-- **One sign variation** (Basu–Pollack–Roy, Proposition 2.44). If `q` is normal and `x > 0`,
then `(X - x) q` has exactly one sign variation. -/
theorem IsNormal.signVariations_X_sub_C_mul (hq : IsNormal q) {x : R} (hx : 0 < x) :
    ((X - C x) * q).signVariations = 1 := by
  refine le_antisymm ?_ (le_of_add_le_right (succ_signVariations_le_X_sub_C_mul hx hq.ne_zero))
  set c := (X - C x) * q with hc
  set d := q.natDegree
  have hsucc (i : ℕ) : c.coeff (i + 1) = q.coeff i - x * q.coeff (i + 1) := coeff_X_sub_C_mul
  have htop : 0 < c.coeff (d + 1) := by
    rw [hsucc, coeff_eq_zero_of_natDegree_lt (by omega : d < d + 1), mul_zero, sub_zero]
    exact hq.leadingCoeff_pos
  have hex : ∃ i, 0 < c.coeff i := ⟨d + 1, htop⟩
  classical
  -- the coefficients of `c` are nonpositive below the first positive one, at `m = m' + 1`
  set m := Nat.find hex
  have hm : 0 < c.coeff m := Nat.find_spec hex
  have hmd : m ≤ d + 1 := Nat.find_min' hex htop
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h ↦ ?_
    rw [h, show c.coeff 0 = -(x * q.coeff 0) by simp [hc]] at hm
    have := mul_nonneg hx.le (hq.coeff_nonneg 0)
    linarith
  have htm : q.natTrailingDegree ≤ m' := by
    refine natTrailingDegree_le_of_ne_zero fun h ↦ ?_
    rw [hm', hsucc, h, zero_sub] at hm
    have := mul_nonneg hx.le (hq.coeff_nonneg (m' + 1))
    linarith
  -- and nonnegative from `m` on
  have hge (i : ℕ) (hi : m ≤ i) : 0 ≤ c.coeff i := by
    rcases lt_or_ge (d + 1) i with hi' | hi'
    · rw [coeff_eq_zero_of_natDegree_lt (by
        rw [hc, natDegree_mul (X_sub_C_ne_zero x) hq.ne_zero, natDegree_X_sub_C]; omega)]
    induction i, hi using Nat.le_induction with
    | base => exact hm.le
    | succ i hmi ih =>
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h := ih (by omega)
      rw [hsucc, sub_nonneg] at h ⊢
      exact hq.mul_coeff_add_two_le h (hq.coeff_pos_iff.2 ⟨by omega, by omega⟩)
  exact signVariations_le_one_of_coeff_nonpos_of_coeff_nonneg
    (fun i hi ↦ not_lt.1 (Nat.find_min hex hi)) hge

end CommRing

end Polynomial
