/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.GoodReduction
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.SquareClass
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.OddPart

/-!
# Conductors of the quadratic characters of Legendre parameters

Let `E` be a rational elliptic curve carried by a change of variables to the scaled Legendre
equation `y² = x (x - d) (x - d l)`. For a rational number `ω`, the square class of `ω l` has a
primitive quadratic Dirichlet character `Rat.squareClassCharacter (ω * l)`, of conductor
`|Rat.squareClassDiscr (ω * l)|`, and an odd prime `p` divides this conductor exactly when the
`p`-adic valuation of `ω l` is odd.

At an odd prime `p` of good reduction of `E` the parameter `l` is a `p`-adic unit
(`TauCeti.legendre_units_of_good_reduction`), so the valuations of `ω l` and of `ω` at `p` agree:
the character of `ω l` is ramified at `p` exactly when the character of `ω` is. For
`ω ∈ {1, -1, 2, -2}` the character of `ω` is ramified at no odd prime, so every odd prime dividing
the conductor of the character of `ω l` is a prime of bad reduction of `E`. Since a primitive
character is determined by its values at almost all primes, the same holds for the level of any
primitive character with the Legendre-symbol values of `ω l`. Semistability is not assumed, and
the odd part of the conductor may be `1`, as it is for `l = -1` and every such `ω`.

Consequently, the odd part of the conductor of the character of `ω l` divides the odd part of
every natural number divisible by all the odd primes of bad reduction of `E`, such as the
conductor of `E`: the odd part of a primitive quadratic conductor is squarefree. This needs no
identification of the conductor of `E`, only that its prime divisors include the odd bad primes.

The prime `2` is excluded: `y² = x (x - 1) (x + 9/16)` has good reduction at `2`, while the
character of the square class of `-9/16`, which is that of `-1`, has conductor `4`.

## Main results

* `TauCeti.prime_dvd_squareClassDiscr_mul_iff_of_hasGoodReductionAt`: at an odd prime of good
  reduction, `p` divides the discriminant of the square class of `ω l` exactly when it divides that
  of `ω`.
* `TauCeti.not_hasGoodReductionAt_of_prime_dvd_squareClassDiscr`: for `ω ∈ {1, -1, 2, -2}`, an odd
  prime dividing the discriminant of the square class of `ω l` is a prime of bad reduction.
* `TauCeti.not_hasGoodReductionAt_of_dvd_level`: for `ω ∈ {1, -1, 2, -2}`, an odd prime dividing the
  level of a primitive Dirichlet character with the Legendre-symbol values of `ω l` is a prime of
  bad reduction.
* `TauCeti.ordCompl_two_natAbs_squareClassDiscr_dvd_ordCompl_two`: for `ω ∈ {1, -1, 2, -2}`, the odd
  part of the conductor of the character of `ω l` divides the odd part of every natural number
  divisible by the odd primes of bad reduction.
* `TauCeti.ordCompl_two_level_dvd_ordCompl_two`: the same for the level of a primitive Dirichlet
  character with the Legendre-symbol values of `ω l`.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), 355–392, Lemma 6.2 (ii).
-/

public section

namespace TauCeti

open WeierstrassCurve Filter

variable {E : WeierstrassCurve ℚ} {p : Nat.Primes} {C : VariableChange ℚ} {d l : ℚ}

/-- **At a good odd prime, the character of `ω l` is ramified exactly when that of `ω` is.** Let
`E` be a rational curve carried by a change of variables to `y² = x (x - d) (x - d l)`, with good
reduction at an odd prime `p`. Then for every rational `ω`, the prime `p` divides
`Rat.squareClassDiscr (ω * l)` if and only if it divides `Rat.squareClassDiscr ω`. -/
theorem prime_dvd_squareClassDiscr_mul_iff_of_hasGoodReductionAt (hp : (p : ℕ) ≠ 2)
    (hC : C • E = scaledLegendre d l) (hgood : E.HasGoodReductionAt p) (ω : ℚ) :
    (p : ℤ) ∣ (ω * l).squareClassDiscr ↔ (p : ℤ) ∣ ω.squareClassDiscr := by
  have := Fact.mk p.prop
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  have := hgood.isElliptic
  have hl := ne_zero_of_isElliptic_of_smul_eq_scaledLegendre hC
  rw [Rat.prime_dvd_squareClassDiscr_iff (mul_ne_zero hω hl) hp,
    Rat.prime_dvd_squareClassDiscr_iff hω hp, padicValRat.mul hω hl,
    (legendre_units_of_good_reduction hp hC hgood).1, add_zero]

/-- **Odd primes dividing the conductor of the character of `ω l` are bad** (Bennett–Siksek,
Lemma 6.2 (ii)). Let `E` be a rational curve carried by a change of variables to
`y² = x (x - d) (x - d l)`, and let `ω ∈ {1, -1, 2, -2}`. If an odd prime `p` divides
`Rat.squareClassDiscr (ω * l)`, whose absolute value is the conductor of
`Rat.squareClassCharacter (ω * l)`, then `E` has bad reduction at `p`. -/
theorem not_hasGoodReductionAt_of_prime_dvd_squareClassDiscr (hp : (p : ℕ) ≠ 2)
    (hC : C • E = scaledLegendre d l) {ω : ℤ} (hω : ω ∈ ({1, -1, 2, -2} : Finset ℤ))
    (hpd : (p : ℤ) ∣ ((ω : ℚ) * l).squareClassDiscr) : ¬ E.HasGoodReductionAt p := by
  intro hgood
  rw [prime_dvd_squareClassDiscr_mul_iff_of_hasGoodReductionAt hp hC hgood] at hpd
  -- the odd part of the discriminant of the square class of `ω` is `1`
  have hω₀ : (ω : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hω)
  have h1 : ordCompl[2] (ω : ℚ).squareClassDiscr.natAbs = 1 :=
    Rat.ordCompl_two_natAbs_squareClassDiscr_eq_one_iff.mpr ⟨ω, hω, 1, one_ne_zero, by simp⟩
  have := Fact.mk p.prop
  have h := (Rat.prime_dvd_ordCompl_two_natAbs_squareClassDiscr_iff hω₀ p.prop).mpr
    ⟨hp, (Rat.prime_dvd_squareClassDiscr_iff hω₀ hp).mp hpd⟩
  rw [h1] at h
  exact p.prop.not_dvd_one h

/-- **Odd primes dividing the level of the character of `ω l` are bad** (Bennett–Siksek,
Lemma 6.2 (ii)). Let `E` be a rational curve carried by a change of variables to
`y² = x (x - d) (x - d l)`, let `ω ∈ {1, -1, 2, -2}`, and let `χ` be a primitive Dirichlet character
of nonzero level `N` whose value at all but finitely many primes `q` is the Legendre symbol
`(ω l / q)`, read as the Jacobi symbol of `num (ω l) * den (ω l)`. Then every odd prime dividing
`N` is a prime of bad reduction of `E`. -/
theorem not_hasGoodReductionAt_of_dvd_level (hp : (p : ℕ) ≠ 2) (hC : C • E = scaledLegendre d l)
    {ω : ℤ} (hω : ω ∈ ({1, -1, 2, -2} : Finset ℤ)) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℤ N} (hχ : χ.IsPrimitive)
    (h : ∀ᶠ q : ℕ in cofinite, q.Prime →
      χ q = jacobiSym (((ω : ℚ) * l).num * ((ω : ℚ) * l).den) q)
    (hpN : (p : ℕ) ∣ N) : ¬ E.HasGoodReductionAt p := by
  intro hgood
  have := hgood.isElliptic
  have hω₀ : (ω : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hω)
  have hN := hχ.level_eq_natAbs_squareClassDiscr
    (mul_ne_zero hω₀ (ne_zero_of_isElliptic_of_smul_eq_scaledLegendre hC)) h
  refine not_hasGoodReductionAt_of_prime_dvd_squareClassDiscr hp hC hω ?_ hgood
  rw [Int.ofNat_dvd_left, ← hN]
  exact hpN

/-! ### Divisibility of conductors by the odd character conductor -/

/-- If `E` is not elliptic, every prime is a prime of bad reduction, so a natural number divisible
by every odd prime of bad reduction of `E` is zero. -/
private theorem eq_zero_of_not_isElliptic (hE : ¬ E.IsElliptic) {M : ℕ}
    (hM : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ¬ E.HasGoodReductionAt p → (p : ℕ) ∣ M) : M = 0 := by
  obtain ⟨q, hMq, hq⟩ := Nat.exists_infinite_primes (M + 3)
  have hqM : q ∣ M := hM ⟨q, hq⟩ (show q ≠ 2 by omega) fun h ↦ hE h.isElliptic
  exact Nat.eq_zero_of_dvd_of_lt hqM (by omega)

/-- **The odd part of the conductor of the character of `ω l` divides the odd part of every
natural number divisible by the odd primes of bad reduction** (Bennett–Siksek, Lemma 6.2 (ii)).
Let `E` be a rational curve carried by a change of variables to `y² = x (x - d) (x - d l)`, let
`ω ∈ {1, -1, 2, -2}`, and let `M` be a natural number divisible by every odd prime at which `E` has
bad reduction, such as the conductor of `E`. Then the odd part of `|Rat.squareClassDiscr (ω * l)|`,
the conductor of `Rat.squareClassCharacter (ω * l)`, divides the odd part of `M`, and hence `M`
itself (`Nat.ordCompl_dvd`).

The odd part of the character conductor is squarefree, and its prime factors are primes of bad
reduction (`TauCeti.not_hasGoodReductionAt_of_prime_dvd_squareClassDiscr`). Semistability is not
assumed. -/
theorem ordCompl_two_natAbs_squareClassDiscr_dvd_ordCompl_two (hC : C • E = scaledLegendre d l)
    {ω : ℤ} (hω : ω ∈ ({1, -1, 2, -2} : Finset ℤ)) {M : ℕ}
    (hM : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ¬ E.HasGoodReductionAt p → (p : ℕ) ∣ M) :
    ordCompl[2] ((ω : ℚ) * l).squareClassDiscr.natAbs ∣ ordCompl[2] M := by
  by_cases hE : E.IsElliptic
  swap
  · rw [eq_zero_of_not_isElliptic hE hM, Nat.zero_div]
    exact dvd_zero _
  have hω₀ : (ω : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hω)
  have hu : (ω : ℚ) * l ≠ 0 :=
    mul_ne_zero hω₀ (ne_zero_of_isElliptic_of_smul_eq_scaledLegendre hC)
  have hD := Rat.natAbs_squareClassDiscr_ne_zero hu
  have : NeZero ((ω : ℚ) * l).squareClassDiscr.natAbs := ⟨hD⟩
  have hsq := DirichletCharacter.IsPrimitive.squarefree_ordCompl_two
    (Rat.isPrimitive_squareClassCharacter hu) (Rat.isQuadratic_squareClassCharacter _)
  refine Nat.dvd_ordCompl_of_dvd_not_dvd ?_ (Nat.not_dvd_ordCompl Nat.prime_two hD)
  -- A squarefree number divides `M` once each of its prime factors does.
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  refine Finset.prod_primes_dvd M (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp ↦ ?_
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp := Nat.prime_of_mem_primeFactors hp
  have hp2 := ((Rat.prime_dvd_ordCompl_two_natAbs_squareClassDiscr_iff hu hp).mp hpd).1
  refine hM ⟨p, hp⟩ hp2 (not_hasGoodReductionAt_of_prime_dvd_squareClassDiscr hp2 hC hω ?_)
  exact Int.ofNat_dvd_left.mpr (hpd.trans (Nat.ordCompl_dvd _ _))

/-- **The odd part of the level of the character of `ω l` divides the odd part of every natural
number divisible by the odd primes of bad reduction** (Bennett–Siksek, Lemma 6.2 (ii)). Let `E`
be a rational curve carried by a change of variables to `y² = x (x - d) (x - d l)`, let
`ω ∈ {1, -1, 2, -2}`, and let `χ` be a primitive Dirichlet character of nonzero level `N` whose
value at all but finitely many primes `q` is the Legendre symbol `(ω l / q)`, read as the Jacobi
symbol of `num (ω l) * den (ω l)`. If `M` is a natural number divisible by every odd prime at
which `E` has bad reduction, then the odd part of `N` divides the odd part of `M`. -/
theorem ordCompl_two_level_dvd_ordCompl_two (hC : C • E = scaledLegendre d l)
    {ω : ℤ} (hω : ω ∈ ({1, -1, 2, -2} : Finset ℤ)) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℤ N} (hχ : χ.IsPrimitive)
    (h : ∀ᶠ q : ℕ in cofinite, q.Prime →
      χ q = jacobiSym (((ω : ℚ) * l).num * ((ω : ℚ) * l).den) q) {M : ℕ}
    (hM : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ¬ E.HasGoodReductionAt p → (p : ℕ) ∣ M) :
    ordCompl[2] N ∣ ordCompl[2] M := by
  by_cases hE : E.IsElliptic
  swap
  · rw [eq_zero_of_not_isElliptic hE hM, Nat.zero_div]
    exact dvd_zero _
  have hω₀ : (ω : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hω)
  rw [hχ.level_eq_natAbs_squareClassDiscr
    (mul_ne_zero hω₀ (ne_zero_of_isElliptic_of_smul_eq_scaledLegendre hC)) h]
  exact ordCompl_two_natAbs_squareClassDiscr_dvd_ordCompl_two hC hω hM

/-! ### Examples -/

/-- The Legendre curve `y² = x (x - 1) (x - 3)` has bad reduction at `3`: the character of the
square class of `3` has conductor `12`, whose odd part is `3`. -/
example : ¬ (legendre (3 : ℚ)).HasGoodReductionAt ⟨3, Nat.prime_three⟩ := by
  have := Fact.mk Nat.prime_three
  refine not_hasGoodReductionAt_of_prime_dvd_squareClassDiscr (C := 1) (d := 1) (ω := 1)
    (by decide) (by rw [one_smul, scaledLegendre_one]) (by simp) ?_
  rw [Int.cast_one, one_mul, Rat.prime_dvd_squareClassDiscr_iff (by norm_num) (by decide)]
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 3) (by norm_num)
  rw [h3]
  exact odd_one

/-- For `y² = x (x - 1) (x - 15)` and `ω = 1`, the character of the square class of `15` has
conductor `60`, with odd part `15`. So `15` divides every natural number divisible by all the odd
primes of bad reduction of this curve. -/
example {M : ℕ} (hM : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 →
    ¬ (legendre (15 : ℚ)).HasGoodReductionAt p → (p : ℕ) ∣ M) : 15 ∣ M := by
  have h := ordCompl_two_natAbs_squareClassDiscr_dvd_ordCompl_two (C := 1) (d := 1) (ω := 1)
    (by rw [one_smul, scaledLegendre_one]) (by simp) hM
  rw [Int.cast_one, one_mul] at h
  refine Dvd.dvd.trans ?_ (h.trans (Nat.ordCompl_dvd M 2))
  -- the odd part of the conductor is divisible by `3` and by `5`
  have h3 : padicValRat 3 (15 : ℚ) = 1 := by
    have := Fact.mk Nat.prime_three
    rw [show (15 : ℚ) = (3 : ℕ) * (5 : ℕ) by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.self (by norm_num),
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by norm_num), Nat.cast_zero, add_zero]
  have h5 : padicValRat 5 (15 : ℚ) = 1 := by
    have := Fact.mk Nat.prime_five
    rw [show (15 : ℚ) = (5 : ℕ) * (3 : ℕ) by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.self (by norm_num),
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by norm_num), Nat.cast_zero, add_zero]
  have hd3 := (Rat.prime_dvd_ordCompl_two_natAbs_squareClassDiscr_iff (u := 15) (by norm_num)
    Nat.prime_three).mpr ⟨by norm_num, by rw [h3]; exact odd_one⟩
  have hd5 := (Rat.prime_dvd_ordCompl_two_natAbs_squareClassDiscr_iff (u := 15) (by norm_num)
    Nat.prime_five).mpr ⟨by norm_num, by rw [h5]; exact odd_one⟩
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hd3 hd5

end TauCeti
