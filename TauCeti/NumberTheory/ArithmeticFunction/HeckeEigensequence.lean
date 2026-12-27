/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import TauCeti.NumberTheory.LucasSequence.Basic
import TauCeti.NumberTheory.ArithmeticFunction.PrimeRecurrence

/-!
# Normalized Hecke eigensequences with coefficients in a ring

Let `R` be a ring and `e, a : ℕ → R` two sequences. The pair `(e, a)` is a *normalized Hecke
eigensequence* when `a 1 = 1` and, for every prime `ℓ` and every `n`,

`a (ℓ n) + e ℓ · (a (n / ℓ) if ℓ ∣ n, else 0) = a ℓ · a n`.

For the `q`-expansion `a` of a normalized cusp form of weight `k` and nebentypus `χ`, with
`e ℓ = χ ℓ · ℓ ^ (k - 1)` and `χ` extended by zero to the primes dividing the level, this is the
statement that `a` is the eigensystem of the full Hecke algebra, `T_ℓ` and `U_ℓ` alike:
`e ℓ` is the second Euler coefficient, and at a prime `ℓ` with `e ℓ = 0` the recurrence is the
bad-prime equation `a (ℓ n) = a ℓ · a n`. Written with addition, the predicate needs no
subtraction, so it makes sense over every semiring and is preserved by every ring homomorphism,
in particular by reduction to a residue ring, possibly with nilpotents or of characteristic two.

## Main definitions

* `TauCeti.IsHeckeEigensequence e a`: `(e, a)` is a normalized Hecke eigensequence.

## Main results

* `TauCeti.IsHeckeEigensequence.map`: a ring homomorphism, applied to both sequences, preserves
  the predicate; `TauCeti.isHeckeEigensequence_map_iff` gives the converse along an injective
  one.
* `TauCeti.isHeckeEigensequence_congr_left`: only the values of `e` at the primes matter.
* `TauCeti.IsHeckeEigensequence.theta`: multiplying the `n`-th term by `n`, as `q d/dq` does on
  `q`-expansions, gives a normalized Hecke eigensequence for `ℓ ↦ ℓ ^ 2 · e ℓ`;
  `TauCeti.IsHeckeEigensequence.theta_of_expChar` reads this as a weight shift by `p + 1` in
  characteristic `p`.
* `TauCeti.IsHeckeEigensequence.apply_mul_of_coprime`: `a` is multiplicative at coprime indices.
* `TauCeti.IsHeckeEigensequence.apply_prime_pow_add_two`: the recurrence
  `a (ℓ ^ (r + 2)) = a ℓ · a (ℓ ^ (r + 1)) - e ℓ · a (ℓ ^ r)` along the powers of a prime.
* `TauCeti.IsHeckeEigensequence.apply_prime_pow`: over a commutative ring, the closed form
  `a (ℓ ^ n) = lucasU (a ℓ) (e ℓ) (n + 1)` as a shifted Lucas sequence.
* `TauCeti.IsHeckeEigensequence.apply_eq_of_forall_prime_le`: two normalized Hecke
  eigensequences for the same `e` agreeing at the primes `p ≤ B` agree at every `1 ≤ n ≤ B`.
* `TauCeti.isHeckeEigensequence_iff_mul_of_coprime_and_prime_pow`: conversely, `a 1 = 1`,
  multiplicativity at coprime indices, the prime-power recurrences and the equations at the
  index `0` characterize a normalized Hecke eigensequence. This is the ring-valued form of
  Diamond–Shurman's Proposition 5.8.5.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.8,
  Proposition 5.8.5.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ÉNS (4) 7 (1974), §1.6,
  for Hecke eigenvalues with coefficients in a ring.
-/

public section

namespace TauCeti

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The pair `(e, a)` of sequences in `R` is a **normalized Hecke eigensequence**: `a 1 = 1`, and
at every prime `ℓ` and every index `n`,
`a (ℓ n) + e ℓ · (a (n / ℓ) if ℓ ∣ n, else 0) = a ℓ · a n`.
Here `e ℓ` plays the role of the second Euler coefficient `χ ℓ · ℓ ^ (k - 1)`. -/
structure IsHeckeEigensequence (e a : ℕ → R) : Prop where
  /-- The sequence is normalized. -/
  apply_one : a 1 = 1
  /-- The Hecke recurrence at the prime `ℓ`. -/
  apply_prime_mul_add : ∀ ℓ : ℕ, ℓ.Prime → ∀ n : ℕ,
    a (ℓ * n) + e ℓ * (if ℓ ∣ n then a (n / ℓ) else 0) = a ℓ * a n

namespace IsHeckeEigensequence

variable {e a : ℕ → R}

/-- Away from the multiples of `ℓ`, the Hecke recurrence is multiplicativity:
`a (ℓ n) = a ℓ · a n` when `ℓ ∤ n`. -/
theorem apply_prime_mul_of_not_dvd (h : IsHeckeEigensequence e a) {ℓ : ℕ} (hℓ : ℓ.Prime)
    {n : ℕ} (hn : ¬ ℓ ∣ n) : a (ℓ * n) = a ℓ * a n := by
  simpa [hn] using h.apply_prime_mul_add ℓ hℓ n

/-- **The bad-prime equation.** At a prime `ℓ` with vanishing second Euler coefficient, such as a
prime dividing the level when the nebentypus is extended by zero, the Hecke recurrence reads
`a (ℓ n) = a ℓ · a n` at every index `n`. -/
theorem apply_prime_mul_of_eq_zero (h : IsHeckeEigensequence e a) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (he : e ℓ = 0) (n : ℕ) : a (ℓ * n) = a ℓ * a n := by
  simpa [he] using h.apply_prime_mul_add ℓ hℓ n

/-- **Reduction of a Hecke eigensequence.** Applying a ring homomorphism to both sequences
preserves the predicate. -/
theorem map (h : IsHeckeEigensequence e a) (φ : R →+* S) :
    IsHeckeEigensequence (φ ∘ e) (φ ∘ a) where
  apply_one := by simp [h.apply_one]
  apply_prime_mul_add ℓ hℓ n := by
    simpa [apply_ite φ] using congrArg φ (h.apply_prime_mul_add ℓ hℓ n)

/-- **Theta on Hecke eigensequences.** Multiplying the `n`-th term by `n`, the effect of the
operator `q d/dq` on a `q`-expansion, turns a normalized Hecke eigensequence for `e` into one for
`ℓ ↦ ℓ ^ 2 · e ℓ`, with eigenvalue `ℓ · a ℓ` at the prime `ℓ`. For `e ℓ = χ ℓ · ℓ ^ (k - 1)` this
raises the weight `k` by two. -/
theorem theta (h : IsHeckeEigensequence e a) :
    IsHeckeEigensequence (fun ℓ ↦ (ℓ : R) ^ 2 * e ℓ) (fun n ↦ (n : R) * a n) where
  apply_one := by simp [h.apply_one]
  apply_prime_mul_add ℓ hℓ n := by
    have hrec := h.apply_prime_mul_add ℓ hℓ n
    split_ifs at hrec ⊢ with hn
    · obtain ⟨m, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left m hℓ.pos] at hrec ⊢
      -- Multiply the recurrence at `ℓ m` by `ℓ ^ 2 m`; the casts commute with every term.
      have key := congrArg (((ℓ * (ℓ * m) : ℕ) : R) * ·) hrec
      simp only [mul_add] at key
      convert key using 1
      · push_cast
        simp only [sq, mul_assoc, (Nat.cast_commute m (e ℓ)).left_comm]
      · push_cast
        simp only [mul_assoc, (Nat.cast_commute _ (a ℓ)).left_comm]
    · rw [mul_zero, add_zero] at hrec ⊢
      rw [hrec]
      push_cast
      simp only [mul_assoc, (Nat.cast_commute _ (a ℓ)).left_comm]

end IsHeckeEigensequence

/-- Over a nontrivial semiring the zero sequence is not normalized, so it is no Hecke
eigensequence. -/
theorem not_isHeckeEigensequence_zero [Nontrivial R] (e : ℕ → R) :
    ¬ IsHeckeEigensequence e 0 :=
  fun h ↦ zero_ne_one h.apply_one

/-- Along an injective ring homomorphism, a pair of sequences is a normalized Hecke eigensequence
exactly when its image is. -/
theorem isHeckeEigensequence_map_iff {e a : ℕ → R} {φ : R →+* S} (hφ : Function.Injective φ) :
    IsHeckeEigensequence (φ ∘ e) (φ ∘ a) ↔ IsHeckeEigensequence e a := by
  refine ⟨fun h ↦ ⟨hφ ?_, fun ℓ hℓ n ↦ hφ ?_⟩, fun h ↦ h.map φ⟩
  · simpa using h.apply_one
  · simpa [apply_ite φ] using h.apply_prime_mul_add ℓ hℓ n

/-- Only the values of `e` at the primes enter the predicate. -/
theorem isHeckeEigensequence_congr_left {e e' a : ℕ → R} (he : ∀ ℓ : ℕ, ℓ.Prime → e ℓ = e' ℓ) :
    IsHeckeEigensequence e a ↔ IsHeckeEigensequence e' a := by
  refine ⟨fun h ↦ ⟨h.apply_one, fun ℓ hℓ n ↦ ?_⟩, fun h ↦ ⟨h.apply_one, fun ℓ hℓ n ↦ ?_⟩⟩
  · rw [← he ℓ hℓ]
    exact h.apply_prime_mul_add ℓ hℓ n
  · rw [he ℓ hℓ]
    exact h.apply_prime_mul_add ℓ hℓ n

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] {a : ℕ → R}

/-- **Theta raises the weight by `p + 1` in characteristic `p`.** If `a` is a normalized Hecke
eigensequence for `e ℓ = χ ℓ · ℓ ^ k`, the second Euler coefficient of weight `k + 1` and
nebentypus `χ`, then `n ↦ n · a n` is one for the second Euler coefficient of weight `k + p + 2`.
This is the shift of `IsHeckeEigensequence.theta`, since `ℓ ^ p = ℓ` in characteristic `p`. -/
theorem IsHeckeEigensequence.theta_of_expChar (p : ℕ) [ExpChar R p] {χ : ℕ → R} {k : ℕ}
    (h : IsHeckeEigensequence (fun ℓ ↦ χ ℓ * (ℓ : R) ^ k) a) :
    IsHeckeEigensequence (fun ℓ ↦ χ ℓ * (ℓ : R) ^ (k + p + 1)) (fun n ↦ (n : R) * a n) := by
  refine (isHeckeEigensequence_congr_left fun ℓ _ ↦ ?_).1 h.theta
  have hℓp : (ℓ : R) ^ p = ℓ := by rw [← frobenius_def p, map_natCast]
  rw [pow_add, pow_add, hℓp]
  ring

end CommSemiring

section Ring

variable {R : Type*} [Ring R] {e a : ℕ → R}

namespace IsHeckeEigensequence

/-- The Hecke recurrence solved for `a (ℓ n)`:
`a (ℓ n) = a ℓ · a n - (e ℓ · a (n / ℓ) if ℓ ∣ n, else 0)`. -/
theorem apply_prime_mul (h : IsHeckeEigensequence e a) {ℓ : ℕ} (hℓ : ℓ.Prime) (n : ℕ) :
    a (ℓ * n) = a ℓ * a n - if ℓ ∣ n then e ℓ * a (n / ℓ) else 0 := by
  rw [eq_sub_iff_add_eq, ← h.apply_prime_mul_add ℓ hℓ n, mul_ite, mul_zero]

/-- **The recurrence along the powers of a prime**:
`a (ℓ ^ (r + 2)) = a ℓ · a (ℓ ^ (r + 1)) - e ℓ · a (ℓ ^ r)`. -/
theorem apply_prime_pow_add_two (h : IsHeckeEigensequence e a) {ℓ : ℕ} (hℓ : ℓ.Prime) (r : ℕ) :
    a (ℓ ^ (r + 2)) = a ℓ * a (ℓ ^ (r + 1)) - e ℓ * a (ℓ ^ r) := by
  have hdiv : ℓ ^ (r + 1) / ℓ = ℓ ^ r := by
    rw [pow_succ, Nat.mul_div_cancel _ hℓ.pos]
  rw [pow_succ' ℓ (r + 1), h.apply_prime_mul hℓ, ite_eq_left (dvd_pow_self ℓ r.succ_ne_zero),
    hdiv]

/-- **A normalized Hecke eigensequence is multiplicative**: `a (u v) = a u · a v` whenever `u` and
`v` are coprime. -/
theorem apply_mul_of_coprime (h : IsHeckeEigensequence e a) {u v : ℕ} (huv : u.Coprime v) :
    a (u * v) = a u * a v := by
  -- Strong induction on `u`: peel off its least prime factor `ℓ`, which does not divide `v`, and
  -- compare the Hecke recurrences at `ℓ` for `u / ℓ` and for `(u / ℓ) v`.
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [(Nat.coprime_zero_left v).mp huv, mul_one, h.apply_one, mul_one]
  rcases eq_or_ne u 1 with rfl | hu1
  · rw [one_mul, h.apply_one, one_mul]
  obtain ⟨m, hm⟩ := Nat.minFac_dvd u
  have hℓ := Nat.minFac_prime hu1
  generalize u.minFac = ℓ at hm hℓ
  subst hm
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hu0
  have hmu : m < ℓ * m := by
    simpa using Nat.mul_lt_mul_of_pos_right hℓ.one_lt (Nat.pos_of_ne_zero hm0)
  have hmv : m.Coprime v := Nat.Coprime.coprime_dvd_left (dvd_mul_left m ℓ) huv
  have hℓv : ¬ ℓ ∣ v :=
    (Nat.Prime.coprime_iff_not_dvd hℓ).1 (Nat.Coprime.coprime_dvd_left (dvd_mul_right ℓ m) huv)
  rw [mul_assoc, h.apply_prime_mul hℓ, h.apply_prime_mul hℓ m, ih m hmu hmv]
  by_cases hℓm : ℓ ∣ m
  · have hdvd : ℓ ∣ m * v := dvd_mul_of_dvd_left hℓm v
    have hdiv : m * v / ℓ = m / ℓ * v := (Nat.div_mul_right_comm hℓm v).symm
    have hlt : m / ℓ < ℓ * m := (Nat.div_le_self m ℓ).trans_lt hmu
    rw [ite_eq_left hdvd, ite_eq_left hℓm, hdiv,
      ih (m / ℓ) hlt (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hℓm) hmv), sub_mul,
      mul_assoc, mul_assoc]
  · have hndvd : ¬ ℓ ∣ m * v := fun hd ↦ (hℓ.dvd_mul.mp hd).elim hℓm hℓv
    rw [ite_eq_right hndvd, ite_eq_right hℓm, sub_zero, sub_zero, mul_assoc]

/-- **A normalized Hecke eigensequence is determined by its values at the primes.** Two normalized
Hecke eigensequences for the same `e` that agree at every prime `p ≤ B` agree at every index
`1 ≤ n ≤ B`. -/
theorem apply_eq_of_forall_prime_le {b : ℕ → R} (ha : IsHeckeEigensequence e a)
    (hb : IsHeckeEigensequence e b) {B : ℕ} (h : ∀ p : ℕ, p.Prime → p ≤ B → a p = b p) {n : ℕ}
    (hn : n ≠ 0) (hnB : n ≤ B) : a n = b n := by
  -- Strong induction on `n`: the Hecke recurrence at the least prime factor `ℓ` of `n = ℓ m`
  -- expresses `a n` through `a ℓ`, `a m` and `a (m / ℓ)`.
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [ha.apply_one, hb.apply_one]
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hℓ := Nat.minFac_prime hn1
  generalize n.minFac = ℓ at hm hℓ
  subst hm
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
  have hmlt : m < ℓ * m := by
    simpa using Nat.mul_lt_mul_of_pos_right hℓ.one_lt (Nat.pos_of_ne_zero hm0)
  have hℓB : ℓ ≤ B := (Nat.le_mul_of_pos_right ℓ (Nat.pos_of_ne_zero hm0)).trans hnB
  rw [ha.apply_prime_mul hℓ, hb.apply_prime_mul hℓ, h ℓ hℓ hℓB, ih m hmlt hm0 (hmlt.le.trans hnB)]
  split_ifs with hℓm
  · have hle : m / ℓ ≤ m := Nat.div_le_self m ℓ
    rw [ih (m / ℓ) (hle.trans_lt hmlt) (Nat.div_ne_zero_iff_of_dvd hℓm |>.2 ⟨hm0, hℓ.ne_zero⟩)
      (hle.trans (hmlt.le.trans hnB))]
  · rfl

end IsHeckeEigensequence

/-- **Diamond–Shurman's Proposition 5.8.5, for sequences in a ring.** A pair `(e, a)` is a
normalized Hecke eigensequence exactly when `a 1 = 1`, `a` is multiplicative at coprime indices,
`a` satisfies the recurrence `a (ℓ ^ (r + 2)) = a ℓ · a (ℓ ^ (r + 1)) - e ℓ · a (ℓ ^ r)` along the
powers of every prime `ℓ`, and the recurrence at the index `0`, `a 0 + e ℓ · a 0 = a ℓ · a 0`,
holds at every prime. The last condition is automatic for a cusp form, where `a 0 = 0`; for a
normalized Eisenstein eigenform it says `a ℓ = 1 + e ℓ` when `a 0` is a non-zero-divisor (e.g.
over `ℂ` with `a 0 ≠ 0`). -/
theorem isHeckeEigensequence_iff_mul_of_coprime_and_prime_pow :
    IsHeckeEigensequence e a ↔
      a 1 = 1 ∧ (∀ ℓ : ℕ, ℓ.Prime → a 0 + e ℓ * a 0 = a ℓ * a 0) ∧
        (∀ u v : ℕ, u.Coprime v → a (u * v) = a u * a v) ∧
        ∀ ℓ : ℕ, ℓ.Prime → ∀ r : ℕ,
          a (ℓ ^ (r + 2)) = a ℓ * a (ℓ ^ (r + 1)) - e ℓ * a (ℓ ^ r) := by
  refine ⟨fun h ↦ ⟨h.apply_one, fun ℓ hℓ ↦ ?_, fun u v huv ↦ h.apply_mul_of_coprime huv,
    fun ℓ hℓ r ↦ h.apply_prime_pow_add_two hℓ r⟩, fun ⟨h1, h0, hmul, hpow⟩ ↦ ⟨h1, ?_⟩⟩
  · simpa using h.apply_prime_mul_add ℓ hℓ 0
  intro ℓ hℓ n
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using h0 ℓ hℓ
  rw [← eq_sub_iff_add_eq, mul_ite, mul_zero]
  exact prime_mul_eq_of_prime_pow_recurrence_of_coprime_mul_eq hℓ (Nat.coprime_one_right ℓ)
    (fun u v huv _ _ ↦ hmul u v huv) (hpow ℓ hℓ) n hn (Nat.coprime_one_right n)

end Ring

section CommRing

variable {R : Type*} [CommRing R] {e a : ℕ → R}

/-- **Along the powers of a prime a Hecke eigensequence is a shifted Lucas sequence**:
`a (ℓ ^ n) = lucasU (a ℓ) (e ℓ) (n + 1)`. -/
theorem IsHeckeEigensequence.apply_prime_pow (h : IsHeckeEigensequence e a) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (n : ℕ) : a (ℓ ^ n) = lucasU (a ℓ) (e ℓ) (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.apply_one]
  | one => simp [lucasU_two]
  | more n ih₀ ih₁ =>
    rw [h.apply_prime_pow_add_two hℓ, ih₀, ih₁, lucasU_add_two _ _ (n + 1)]

end CommRing

end TauCeti
