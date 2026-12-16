/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Rat.SquarefreePart
public import TauCeti.NumberTheory.DirichletCharacter.PrimeValues
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.Padics.PadicVal.Rat

/-!
# The primitive quadratic character of a rational square class

A nonzero rational number `u` determines the quadratic field `ℚ(√u)`, which depends only on the
square class of `u` in `ℚˣ / (ℚˣ) ^ 2`. Its discriminant is `Rat.squareClassDiscr u`: writing
`d = Rat.squarefreePart u`, it is `d` when `d ≡ 1 (mod 4)` and `4 * d` otherwise. This is a
fundamental discriminant, and its Kronecker character `Rat.squareClassCharacter u` is a primitive
quadratic Dirichlet character of conductor `|Rat.squareClassDiscr u|`. At an odd prime `p` at which
`u` is a `p`-adic unit it takes the value `(u / p) = legendreSym p (num u * den u)`, and it is the
only primitive Dirichlet character agreeing with these Legendre symbols at almost all primes.

The conductor is read off the `p`-adic valuations of `u`: an odd prime divides it exactly when the
valuation of `u` at that prime is odd, and its `2`-adic valuation is `0`, `2` or `3` according as
`d` is `1` modulo `4`, `3` modulo `4` or even. In particular its odd part is `1` exactly when `u`
lies in one of the square classes of `1`, `-1`, `2` and `-2`. The squarefreeness of the odd part
is the general `DirichletCharacter.IsPrimitive.squarefree_ordCompl_two`.

These characters are the characters `ψ(ω λ)` attached to the Legendre parameter `λ` of an elliptic
curve with full rational two-torsion, for `ω ∈ {1, -1, 2, -2}`, whose odd conductor primes are
primes of bad reduction (Bennett and Siksek, §6, Lemma 6.2 (ii)).

## Main definitions and results

* `Rat.squareClassDiscr`: the fundamental discriminant of the square class of `u`.
* `Rat.isFundamentalDiscr_squareClassDiscr`: it is a fundamental discriminant for `u ≠ 0`.
* `Rat.squareClassDiscr_eq_squareClassDiscr_iff`: it is a complete invariant of square classes.
* `Int.exists_eq_sq_mul_squareClassDiscr`: every integer `n ≡ 0, 1 (mod 4)` is `f²` times the
  discriminant of its square class, for a nonzero integer `f`.
* `Rat.prime_dvd_squareClassDiscr_iff`: an odd prime `p` divides it iff `padicValRat p u` is odd.
* `Rat.factorization_natAbs_squareClassDiscr_two`: the `2`-adic valuation of the conductor.
* `Rat.ordCompl_two_natAbs_squareClassDiscr_eq_one_iff`: the odd part of the conductor is `1`
  exactly on the square classes of `1`, `-1`, `2` and `-2`.
* `Rat.squareClassCharacter`: the Kronecker character of `Rat.squareClassDiscr u`.
* `Rat.isPrimitive_squareClassCharacter`: it is primitive for `u ≠ 0`.
* `Rat.squareClassCharacter_natCast_eq_legendreSym_num_mul_den`: its value `(u / p)` at an odd
  prime `p` at which `u` is a `p`-adic unit.
* `Rat.squareClassCharacter_mul_intCast`: multiplicativity in `u` at odd arguments prime to the
  numerators and denominators.
* `DirichletCharacter.IsPrimitive.level_eq_natAbs_squareClassDiscr`,
  `DirichletCharacter.IsPrimitive.apply_eq_squareClassCharacter`: uniqueness among primitive
  characters with the same values at almost all primes.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), §6, Lemma 6.2 (ii) and the proof of Proposition 6.1.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 6.
-/

public section

open DirichletCharacter Filter TauCeti TauCeti.Multiquadratic

namespace Rat

/-! ### The discriminant of a square class -/

/-- **The discriminant of the square class of a rational number.** For `d = Rat.squarefreePart u`
it is `d` when `d ≡ 1 (mod 4)` and `4 * d` otherwise: the discriminant of the quadratic field
`ℚ(√u)`, or `1` when `u` is a nonzero square. It is a fundamental discriminant for `u ≠ 0`
(`Rat.isFundamentalDiscr_squareClassDiscr`) and `0` at `u = 0`. -/
noncomputable def squareClassDiscr (u : ℚ) : ℤ :=
  fundamentalDiscriminant u.squarefreePart

theorem squareClassDiscr_def (u : ℚ) :
    u.squareClassDiscr = fundamentalDiscriminant u.squarefreePart :=
  (rfl)

@[simp]
theorem squareClassDiscr_zero : squareClassDiscr 0 = 0 := by
  simp [squareClassDiscr_def]

/-- The discriminant of the square class of a nonzero rational is a fundamental discriminant. -/
theorem isFundamentalDiscr_squareClassDiscr {u : ℚ} (hu : u ≠ 0) :
    Int.IsFundamentalDiscr u.squareClassDiscr :=
  isFundamentalDiscr_fundamentalDiscriminant (squarefree_squarefreePart hu)

@[simp]
theorem squareClassDiscr_eq_zero_iff {u : ℚ} : u.squareClassDiscr = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ squareClassDiscr_zero⟩
  by_contra hu
  exact (isFundamentalDiscr_squareClassDiscr hu).ne_zero h

theorem squareClassDiscr_ne_zero {u : ℚ} (hu : u ≠ 0) : u.squareClassDiscr ≠ 0 :=
  squareClassDiscr_eq_zero_iff.not.mpr hu

/-- The level `|Rat.squareClassDiscr u|` of the character of a nonzero square class is nonzero. -/
theorem natAbs_squareClassDiscr_ne_zero {u : ℚ} (hu : u ≠ 0) : u.squareClassDiscr.natAbs ≠ 0 :=
  Int.natAbs_ne_zero.mpr (squareClassDiscr_ne_zero hu)

/-- The discriminant depends only on the square class. -/
@[simp]
theorem squareClassDiscr_mul_sq (u : ℚ) {t : ℚ} (ht : t ≠ 0) :
    (u * t ^ 2).squareClassDiscr = u.squareClassDiscr := by
  rw [squareClassDiscr_def, squareClassDiscr_def, squarefreePart_mul_sq u ht]

@[simp]
theorem squareClassDiscr_inv (u : ℚ) : u⁻¹.squareClassDiscr = u.squareClassDiscr := by
  rw [squareClassDiscr_def, squareClassDiscr_def, squarefreePart_inv]

/-- **The discriminant is a complete invariant of square classes**: two rationals have the same
discriminant exactly when they differ by the square of a nonzero rational. -/
theorem squareClassDiscr_eq_squareClassDiscr_iff {u v : ℚ} :
    u.squareClassDiscr = v.squareClassDiscr ↔ ∃ t : ℚ, t ≠ 0 ∧ u = v * t ^ 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ht, hu⟩ ↦ hu ▸ squareClassDiscr_mul_sq v ht⟩
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨1, one_ne_zero, by simpa using h⟩
  have hu : u ≠ 0 := by
    rintro rfl
    exact squareClassDiscr_ne_zero hv (by simpa using h.symm)
  rw [squareClassDiscr_def, squareClassDiscr_def, fundamentalDiscriminant_inj] at h
  obtain ⟨c, hc, hcu⟩ := exists_eq_squarefreePart_mul_sq hu
  obtain ⟨c', hc', hcv⟩ := exists_eq_squarefreePart_mul_sq hv
  refine ⟨c / c', div_ne_zero hc hc', ?_⟩
  rw [hcu, hcv, h]
  field_simp

@[simp]
theorem squareClassDiscr_one : squareClassDiscr 1 = 1 := by
  simp [squareClassDiscr_def]

/-- The discriminant is `1` exactly on the square class of `1`. -/
theorem squareClassDiscr_eq_one_iff {u : ℚ} :
    u.squareClassDiscr = 1 ↔ ∃ t : ℚ, t ≠ 0 ∧ u = t ^ 2 := by
  simpa using squareClassDiscr_eq_squareClassDiscr_iff (u := u) (v := 1)

/-- The discriminant of the square class of a squarefree integer `d` is
`TauCeti.Multiquadratic.fundamentalDiscriminant d`. -/
theorem squareClassDiscr_intCast_of_squarefree {d : ℤ} (hd : Squarefree d) :
    (d : ℚ).squareClassDiscr = fundamentalDiscriminant d := by
  rw [squareClassDiscr_def, squarefreePart_intCast_of_squarefree hd]

/-- A fundamental discriminant is the discriminant of its own square class. -/
theorem squareClassDiscr_intCast_of_isFundamentalDiscr {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    (D : ℚ).squareClassDiscr = D :=
  hD.fundamentalDiscriminant_squarefreePart

/-- **Every discriminant is a square times the discriminant of its square class.** An integer
`n ≡ 0, 1 (mod 4)` is `f² * Rat.squareClassDiscr n` for a nonzero integer `f`. When `n` is not a
square this is the factorization `n = f² D` of the discriminant of a quadratic order into its
squared conductor and the discriminant `D` of its field. -/
theorem _root_.Int.exists_eq_sq_mul_squareClassDiscr {n : ℤ} (hn : n % 4 = 0 ∨ n % 4 = 1) :
    ∃ f : ℤ, f ≠ 0 ∧ n = f ^ 2 * (n : ℚ).squareClassDiscr := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨1, one_ne_zero, by simp⟩
  obtain ⟨f, D, hD, rfl⟩ := Int.exists_isFundamentalDiscr_eq_sq_mul hn
  have hf := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul hn0)
  refine ⟨f, hf, ?_⟩
  rw [show ((f ^ 2 * D : ℤ) : ℚ) = D * (f : ℚ) ^ 2 by push_cast; ring,
    squareClassDiscr_mul_sq _ (by exact_mod_cast hf),
    squareClassDiscr_intCast_of_isFundamentalDiscr hD]

/-- The discriminant of a square class is positive exactly when the class is positive. -/
@[simp]
theorem squareClassDiscr_pos_iff {u : ℚ} : 0 < u.squareClassDiscr ↔ 0 < u := by
  rw [← squarefreePart_pos_iff, squareClassDiscr_def, fundamentalDiscriminant_def]
  split_ifs <;> omega

/-- The discriminant of a square class is negative exactly when the class is negative. -/
@[simp]
theorem squareClassDiscr_neg_iff {u : ℚ} : u.squareClassDiscr < 0 ↔ u < 0 := by
  rw [← squarefreePart_neg_iff, squareClassDiscr_def, fundamentalDiscriminant_def]
  split_ifs <;> omega

/-! ### The conductor of a square class -/

/-- **The odd primes dividing the discriminant.** For `u ≠ 0` and an odd prime `p`, the prime `p`
divides `Rat.squareClassDiscr u` exactly when the `p`-adic valuation of `u` is odd. -/
theorem prime_dvd_squareClassDiscr_iff {u : ℚ} (hu : u ≠ 0) {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) : (p : ℤ) ∣ u.squareClassDiscr ↔ Odd (padicValRat p u) := by
  have hcop : IsCoprime (p : ℤ) 2 := by
    simpa using Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2)
  rw [squareClassDiscr_def, dvd_fundamentalDiscriminant_iff hcop, prime_dvd_squarefreePart_iff hu]

/-- **The `2`-adic valuation of the conductor.** For `u ≠ 0` with squarefree part `d`, the power of
`2` in `|Rat.squareClassDiscr u|` is `0` when `d ≡ 1 (mod 4)`, `2` when `d ≡ 3 (mod 4)` and `3`
when `d` is even. -/
theorem factorization_natAbs_squareClassDiscr_two {u : ℚ} (hu : u ≠ 0) :
    u.squareClassDiscr.natAbs.factorization 2 =
      if u.squarefreePart % 4 = 1 then 0 else if u.squarefreePart % 2 = 1 then 2 else 3 := by
  have h4 := TauCeti.Int.not_four_dvd_of_squarefree (squarefree_squarefreePart hu)
  rw [squareClassDiscr_def, fundamentalDiscriminant_def]
  obtain ⟨d, hd⟩ : ∃ d, d = u.squarefreePart := ⟨_, rfl⟩
  rw [← hd] at h4 ⊢
  split_ifs with h1 h2
  · rw [← one_mul d.natAbs, ← pow_zero 2, Nat.prime_two.factorization_pow_mul_of_not_dvd]
    rw [← Int.ofNat_dvd_left]
    omega
  · rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 2 ^ 2 by norm_num,
      Nat.prime_two.factorization_pow_mul_of_not_dvd]
    rw [← Int.ofNat_dvd_left]
    omega
  · obtain ⟨e, rfl⟩ : (2 : ℤ) ∣ d := by omega
    rw [← mul_assoc, Int.natAbs_mul, show (4 * 2 : ℤ).natAbs = 2 ^ 3 by norm_num,
      Nat.prime_two.factorization_pow_mul_of_not_dvd]
    rw [← Int.ofNat_dvd_left]
    omega

/-- **The odd primes dividing the odd part of the conductor.** For `u ≠ 0`, a prime `p` divides
the odd part of `|Rat.squareClassDiscr u|` exactly when `p` is odd and the `p`-adic valuation of
`u` is odd. -/
theorem prime_dvd_ordCompl_two_natAbs_squareClassDiscr_iff {u : ℚ} (hu : u ≠ 0) {p : ℕ}
    (hp : p.Prime) :
    p ∣ ordCompl[2] u.squareClassDiscr.natAbs ↔ p ≠ 2 ∧ Odd (padicValRat p u) := by
  have := Fact.mk hp
  have hD := natAbs_squareClassDiscr_ne_zero hu
  refine ⟨fun h ↦ ?_, fun ⟨hp2, hodd⟩ ↦ ?_⟩
  · have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hD h
    exact ⟨hp2, (prime_dvd_squareClassDiscr_iff hu hp2).mp
      (Int.ofNat_dvd_left.mpr (h.trans (Nat.ordCompl_dvd _ _)))⟩
  · exact Nat.dvd_ordCompl_of_dvd_not_dvd
      (Int.ofNat_dvd_left.mp ((prime_dvd_squareClassDiscr_iff hu hp2).mpr hodd))
      fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm

/-- **Square classes with trivial odd conductor.** The odd part of `|Rat.squareClassDiscr u|` is
`1` exactly when `u = ω * t ^ 2` for some `ω ∈ {1, -1, 2, -2}` and some nonzero rational `t`. -/
theorem ordCompl_two_natAbs_squareClassDiscr_eq_one_iff {u : ℚ} :
    ordCompl[2] u.squareClassDiscr.natAbs = 1 ↔
      ∃ ω ∈ ({1, -1, 2, -2} : Finset ℤ), ∃ t : ℚ, t ≠ 0 ∧ u = ω * t ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [squareClassDiscr_zero, Int.natAbs_zero, Nat.zero_div, zero_ne_one, false_iff]
    rintro ⟨ω, hω, t, ht, h⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hω
    have hω0 : (ω : ℚ) ≠ 0 := by rcases hω with rfl | rfl | rfl | rfl <;> norm_num
    exact mul_ne_zero hω0 (pow_ne_zero 2 ht) h.symm
  have h4 := TauCeti.Int.not_four_dvd_of_squarefree (squarefree_squarefreePart hu)
  -- The odd part is `1` exactly when `|Rat.squareClassDiscr u|` is its own `2`-part.
  have key : ordCompl[2] u.squareClassDiscr.natAbs = 1 ↔
      u.squarefreePart ∈ ({1, -1, 2, -2} : Finset ℤ) := by
    rw [← mul_eq_left₀ (pow_ne_zero _ two_ne_zero), Nat.ordProj_mul_ordCompl_eq_self,
      eq_comm, factorization_natAbs_squareClassDiscr_two hu, squareClassDiscr_def,
      fundamentalDiscriminant_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp <;> omega
  rw [key]
  refine ⟨fun h ↦ ⟨_, h, exists_eq_squarefreePart_mul_sq hu⟩, ?_⟩
  rintro ⟨ω, hω, t, ht, rfl⟩
  have hsf : Squarefree ω := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hω
    rcases hω with rfl | rfl | rfl | rfl
    · exact squarefree_one
    · exact squarefree_one.neg
    · exact Int.prime_two.squarefree
    · exact Int.prime_two.squarefree.neg
  rwa [squarefreePart_mul_sq _ ht, squarefreePart_intCast_of_squarefree hsf]

/-! ### The character of a square class -/

/-- **The primitive quadratic character of a rational square class**: the Kronecker character
`(D / ·)` of `D = Rat.squareClassDiscr u`, at level `|D|`. For `u ≠ 0` it is primitive
(`Rat.isPrimitive_squareClassCharacter`), and at an odd prime `p` at which `u` is a `p`-adic unit
it is the Legendre symbol `(u / p) = legendreSym p (num u * den u)`. At `u = 0` it is the trivial
character of level `0`, by convention. -/
noncomputable def squareClassCharacter (u : ℚ) : DirichletCharacter ℤ u.squareClassDiscr.natAbs :=
  if hu : u = 0 then 1 else fundamentalDiscriminantChar _ (isFundamentalDiscr_squareClassDiscr hu)

theorem squareClassCharacter_of_ne_zero {u : ℚ} (hu : u ≠ 0) :
    u.squareClassCharacter =
      fundamentalDiscriminantChar _ (isFundamentalDiscr_squareClassDiscr hu) :=
  dite_eq_right hu

/-- The character of the square class of `0` is the trivial character of level `0`, by
convention. -/
@[simp]
theorem squareClassCharacter_zero : squareClassCharacter 0 = 1 :=
  dite_eq_left rfl

/-- The character of a square class at an integer `n` is the Kronecker symbol `(D / n)` of its
discriminant. -/
@[simp]
theorem squareClassCharacter_intCast {u : ℚ} (hu : u ≠ 0) (n : ℤ) :
    u.squareClassCharacter n = kroneckerSym u.squareClassDiscr n := by
  rw [squareClassCharacter_of_ne_zero hu, fundamentalDiscriminantChar_intCast]

/-- The values of the character depend only on the square class. -/
@[simp]
theorem squareClassCharacter_mul_sq_intCast (u : ℚ) {t : ℚ} (ht : t ≠ 0) (n : ℤ) :
    (u * t ^ 2).squareClassCharacter n = u.squareClassCharacter n := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_mul]
  · rw [squareClassCharacter_intCast (mul_ne_zero hu (pow_ne_zero 2 ht)),
      squareClassCharacter_intCast hu, squareClassDiscr_mul_sq u ht]

/-- The character of a nonzero square class is primitive: its conductor is the level
`|Rat.squareClassDiscr u|`. -/
theorem isPrimitive_squareClassCharacter {u : ℚ} (hu : u ≠ 0) :
    u.squareClassCharacter.IsPrimitive := by
  rw [squareClassCharacter_of_ne_zero hu]
  exact isPrimitive_fundamentalDiscriminantChar _

theorem conductor_squareClassCharacter {u : ℚ} (hu : u ≠ 0) :
    u.squareClassCharacter.conductor = u.squareClassDiscr.natAbs :=
  (isPrimitive_def _).mp (isPrimitive_squareClassCharacter hu)

/-- The character of a square class is quadratic. -/
theorem isQuadratic_squareClassCharacter (u : ℚ) : u.squareClassCharacter.IsQuadratic := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [squareClassCharacter_zero]
    exact MulChar.isQuadratic_one
  · rw [squareClassCharacter_of_ne_zero hu]
    exact fundamentalDiscriminantChar_isQuadratic _

/-- **The character of a nonzero square class is trivial exactly on the square class of `1`.** -/
theorem squareClassCharacter_eq_one_iff {u : ℚ} (hu : u ≠ 0) :
    u.squareClassCharacter = 1 ↔ ∃ t : ℚ, t ≠ 0 ∧ u = t ^ 2 := by
  have : NeZero u.squareClassDiscr.natAbs := ⟨natAbs_squareClassDiscr_ne_zero hu⟩
  have h := (isFundamentalDiscr_squareClassDiscr hu).emod_four_eq_zero_or_one
  rw [eq_one_iff_conductor_eq_one, conductor_squareClassCharacter hu,
    ← squareClassDiscr_eq_one_iff]
  omega

/-- The character of the square class of `1` is trivial. -/
@[simp]
theorem squareClassCharacter_one : squareClassCharacter 1 = 1 :=
  (squareClassCharacter_eq_one_iff one_ne_zero).mpr ⟨1, one_ne_zero, by norm_num⟩

/-- **The value at `-1` is the sign of the square class.** -/
theorem squareClassCharacter_neg_one {u : ℚ} (hu : u ≠ 0) :
    u.squareClassCharacter (-1) = if 0 < u then 1 else -1 := by
  rw [squareClassCharacter_of_ne_zero hu, fundamentalDiscriminantChar_neg_one]
  split_ifs with h
  · exact Int.sign_eq_one_of_pos (squareClassDiscr_pos_iff.mpr h)
  · exact Int.sign_eq_neg_one_of_neg
      (squareClassDiscr_neg_iff.mpr (lt_of_le_of_ne (not_lt.mp h) hu))

/-- At an odd prime `p` the character of a nonzero square class is the Legendre symbol of its
squarefree part, including the value `0` when `p` divides the squarefree part. -/
theorem squareClassCharacter_natCast_eq_legendreSym {u : ℚ} (hu : u ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp : p ≠ 2) : u.squareClassCharacter p = legendreSym p u.squarefreePart := by
  rw [squareClassCharacter_of_ne_zero hu]
  exact fundamentalDiscriminantChar_fundamentalDiscriminant_natCast
    (squarefree_squarefreePart hu) hp

/-- At an odd integer `n` the character of a nonzero square class is the Kronecker symbol of its
squarefree part: the discriminant differs from the squarefree part by the square `1` or `4`, which
is prime to `n`. -/
theorem squareClassCharacter_intCast_eq_kroneckerSym_squarefreePart {u : ℚ} (hu : u ≠ 0) {n : ℤ}
    (hn : Odd n) :
    u.squareClassCharacter n = kroneckerSym u.squarefreePart n := by
  rw [squareClassCharacter_intCast hu, squareClassDiscr_def,
    kroneckerSym_fundamentalDiscriminant _ hn]

/-- At an odd integer `n` prime to `num u * den u`, the character of a nonzero square class is the
Kronecker symbol `(num u * den u / n)`. -/
theorem squareClassCharacter_intCast_eq_kroneckerSym_num_mul_den {u : ℚ} (hu : u ≠ 0) {n : ℤ}
    (hn : Odd n) (hcop : IsCoprime (u.num * u.den) n) :
    u.squareClassCharacter n = kroneckerSym (u.num * u.den) n := by
  obtain ⟨b, hb, h⟩ := exists_num_mul_den_eq_squarefreePart_mul_sq u
  rw [squareClassCharacter_intCast_eq_kroneckerSym_squarefreePart hu hn, h,
    kroneckerSym_mul_sq_of_isCoprime hb (h ▸ hcop)]

/-- A prime `p` not dividing `num u * den u` is coprime to it. -/
private theorem isCoprime_num_mul_den_of_not_dvd {u : ℚ} {p : ℕ} (hp : p.Prime)
    (h : ¬ (p : ℤ) ∣ u.num * u.den) : IsCoprime (u.num * u.den) p :=
  ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h).symm

/-- **The character of a square class at a good odd prime.** If `p` is an odd prime at which `u`
is a `p`-adic unit, the character takes the value `(u / p) = legendreSym p (num u * den u)`. -/
theorem squareClassCharacter_natCast_eq_legendreSym_num_mul_den {u : ℚ} (hu : u ≠ 0) {p : ℕ}
    [hp : Fact p.Prime] (hp2 : p ≠ 2) (hv : padicValRat p u = 0) :
    u.squareClassCharacter p = legendreSym p (u.num * u.den) := by
  obtain ⟨hnum, hden⟩ := (padicValRat.eq_zero_iff hu).mp hv
  have hcop : IsCoprime (u.num * u.den) p := by
    refine isCoprime_num_mul_den_of_not_dvd hp.out fun h ↦ ?_
    rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h with h | h
    · exact hnum (Int.ofNat_dvd_left.mp h)
    · exact hden (Int.natCast_dvd_natCast.mp h)
  have h := squareClassCharacter_intCast_eq_kroneckerSym_num_mul_den hu
    (by exact_mod_cast hp.out.odd_of_ne_two hp2) hcop
  rw [Int.cast_natCast] at h
  rw [h, kroneckerSym_eq_legendreSym _ _ hp2]

/-- At all but finitely many primes `p`, the character of a nonzero square class takes the value
`(num u * den u / p)`. -/
theorem eventually_squareClassCharacter_natCast_eq_jacobiSym {u : ℚ} (hu : u ≠ 0) :
    ∀ᶠ p : ℕ in cofinite, p.Prime → u.squareClassCharacter p = jacobiSym (u.num * u.den) p := by
  have hnd : u.num * u.den ≠ 0 := mul_ne_zero (num_ne_zero.mpr hu) (by exact_mod_cast u.den_ne_zero)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (max 2 (u.num * u.den).natAbs)] with p hpgt hp
  have hlt : (u.num * u.den).natAbs < p := (le_max_right _ _).trans_lt hpgt
  have hcop : IsCoprime (u.num * u.den) p := isCoprime_num_mul_den_of_not_dvd hp fun h ↦
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hnd) (Int.ofNat_dvd_left.mp h)).not_gt hlt
  have hodd : Odd p := hp.odd_of_ne_two ((le_max_left _ _).trans_lt hpgt).ne'
  have h := squareClassCharacter_intCast_eq_kroneckerSym_num_mul_den hu (by exact_mod_cast hodd)
    hcop
  rw [Int.cast_natCast] at h
  rw [h, kroneckerSym_eq_jacobiSym _ hodd]

/-- **Multiplicativity in the square class.** At an odd integer `n` prime to the numerators and
denominators of `u` and `v`, the character of `u * v` is the product of the characters of `u` and
of `v`. -/
theorem squareClassCharacter_mul_intCast {u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) {n : ℤ}
    (hn : Odd n) (hun : IsCoprime (u.num * u.den) n) (hvn : IsCoprime (v.num * v.den) n) :
    (u * v).squareClassCharacter n = u.squareClassCharacter n * v.squareClassCharacter n := by
  have hdu := squarefreePart_ne_zero hu
  have hdv := squarefreePart_ne_zero hv
  rw [squareClassCharacter_intCast_eq_kroneckerSym_squarefreePart (mul_ne_zero hu hv) hn,
    squareClassCharacter_intCast_eq_kroneckerSym_squarefreePart hu hn,
    squareClassCharacter_intCast_eq_kroneckerSym_squarefreePart hv hn,
    ← kroneckerSym_mul_left hdu hdv]
  -- The product of the two squarefree parts is that of `u * v` times an integral square `s ^ 2`.
  obtain ⟨s, hs, h⟩ :=
    exists_intCast_eq_squarefreePart_mul_sq (u.squarefreePart * v.squarefreePart)
  rw [← squarefreePart_mul] at h
  -- Each squarefree part divides `num * den`, so their product is prime to `n`.
  have hcop : IsCoprime (u.squarefreePart * v.squarefreePart) n :=
    (hun.of_isCoprime_of_dvd_left (squarefreePart_dvd_num_mul_den u)).mul_left
      (hvn.of_isCoprime_of_dvd_left (squarefreePart_dvd_num_mul_den v))
  rw [h, kroneckerSym_mul_sq_of_isCoprime hs (h ▸ hcop)]

end Rat

/-! ### Uniqueness among primitive characters -/

namespace DirichletCharacter.IsPrimitive

/-- A character agreeing with `(num u * den u / p)` at almost all primes agrees there with the
character of the square class of `u`. -/
private theorem eventually_apply_prime_eq_squareClassCharacter {N : ℕ}
    {χ : DirichletCharacter ℤ N} {u : ℚ} (hu : u ≠ 0)
    (h : ∀ᶠ p : ℕ in cofinite, p.Prime → χ p = jacobiSym (u.num * u.den) p) :
    ∀ᶠ p : ℕ in cofinite, p.Prime → χ p = u.squareClassCharacter p := by
  filter_upwards [h, Rat.eventually_squareClassCharacter_natCast_eq_jacobiSym hu] with p hχp hup hp
  rw [hχp hp, hup hp]

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℤ N} {u : ℚ}

/-- **The level of a primitive character with the values of a square class.** A primitive
character of nonzero level agreeing with `(num u * den u / p)` at all but finitely many primes `p`
has level `|Rat.squareClassDiscr u|`. -/
theorem level_eq_natAbs_squareClassDiscr (hχ : χ.IsPrimitive) (hu : u ≠ 0)
    (h : ∀ᶠ p : ℕ in cofinite, p.Prime → χ p = jacobiSym (u.num * u.den) p) :
    N = u.squareClassDiscr.natAbs := by
  have : NeZero u.squareClassDiscr.natAbs := ⟨Rat.natAbs_squareClassDiscr_ne_zero hu⟩
  exact hχ.level_eq_of_eventually_apply_prime_eq (Rat.isPrimitive_squareClassCharacter hu)
    (eventually_apply_prime_eq_squareClassCharacter hu h)

/-- **Uniqueness of the character of a square class.** A primitive character of nonzero level
agreeing with `(num u * den u / p)` at all but finitely many primes `p` is the character of the
square class of `u`: the two agree at every integer. -/
theorem apply_eq_squareClassCharacter (hχ : χ.IsPrimitive) (hu : u ≠ 0)
    (h : ∀ᶠ p : ℕ in cofinite, p.Prime → χ p = jacobiSym (u.num * u.den) p) (a : ℤ) :
    χ a = u.squareClassCharacter a := by
  have : NeZero u.squareClassDiscr.natAbs := ⟨Rat.natAbs_squareClassDiscr_ne_zero hu⟩
  exact hχ.apply_eq_of_eventually_apply_prime_eq (Rat.isPrimitive_squareClassCharacter hu)
    (eventually_apply_prime_eq_squareClassCharacter hu h) a

end DirichletCharacter.IsPrimitive

/-! ### Examples -/

/-- The square class of `-1` has discriminant `-4`. -/
example : (-1 : ℚ).squareClassDiscr = -4 := by
  have := Rat.squareClassDiscr_intCast_of_squarefree (d := -1) squarefree_one.neg
  push_cast at this
  rw [this, fundamentalDiscriminant_of_mod_four_ne_one (by norm_num)]
  norm_num

/-- The square class of `3` has discriminant `12`, not `3`. -/
example : (3 : ℚ).squareClassDiscr = 12 := by
  have := Rat.squareClassDiscr_intCast_of_squarefree (d := 3) Int.prime_three.squarefree
  push_cast at this
  rw [this, fundamentalDiscriminant_of_mod_four_ne_one (by norm_num)]
  norm_num

/-- The square classes of `8 / 9` and of `2` both have discriminant `8`. -/
example : (8 / 9 : ℚ).squareClassDiscr = 8 := by
  have := Rat.squareClassDiscr_intCast_of_squarefree (d := 2) Int.prime_two.squarefree
  push_cast at this
  rw [show (8 / 9 : ℚ) = 2 * (2 / 3) ^ 2 by norm_num, Rat.squareClassDiscr_mul_sq _ (by norm_num),
    this, fundamentalDiscriminant_of_mod_four_ne_one (by norm_num)]
  norm_num

/-- The character of the square class of `-1` is `χ₄`. -/
example (n : ℤ) : (-1 : ℚ).squareClassCharacter n = ZMod.χ₄ n := by
  have h := Rat.squareClassDiscr_intCast_of_squarefree (d := -1) squarefree_one.neg
  push_cast at h
  rw [Rat.squareClassCharacter_intCast (by norm_num), h,
    fundamentalDiscriminant_of_mod_four_ne_one (by norm_num), ← fundamentalDiscriminantChar_intCast
      (Int.isFundamentalDiscr_four_mul.mpr ⟨squarefree_one.neg, by norm_num⟩)]
  convert fundamentalDiscriminantChar_neg_four n using 3 <;> norm_num
