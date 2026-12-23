/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.GoodReduction
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.SquareClass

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
primitive character with the Legendre-symbol values of `ω l`. Neither semistability nor full
rational two-torsion is assumed, and the odd part of the conductor may be `1`, as it is for
`l = -1` and every such `ω`.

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

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), 355–392, Lemma 6.2 (ii).
-/

public section

namespace TauCeti

open WeierstrassCurve Filter

variable {E : WeierstrassCurve ℚ} {p : Nat.Primes} {C : VariableChange ℚ} {d l : ℚ}

/-- A rational curve with good reduction at some prime, carried by a change of variables to the
scaled Legendre equation with parameter `l`, has `l ≠ 0`. -/
private theorem ne_zero_of_hasGoodReductionAt (hC : C • E = scaledLegendre d l)
    (hgood : E.HasGoodReductionAt p) : l ≠ 0 := by
  have := hgood.isElliptic
  have : (scaledLegendre d l).IsElliptic := hC ▸ inferInstance
  exact ((isElliptic_scaledLegendre_iff_ne_zero d l two_ne_zero).mp this).2.1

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
  have hl := ne_zero_of_hasGoodReductionAt hC hgood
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
  have hω₀ : (ω : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hω)
  have hN := hχ.level_eq_natAbs_squareClassDiscr
    (mul_ne_zero hω₀ (ne_zero_of_hasGoodReductionAt hC hgood)) h
  refine not_hasGoodReductionAt_of_prime_dvd_squareClassDiscr hp hC hω ?_ hgood
  rw [Int.ofNat_dvd_left, ← hN]
  exact hpN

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

end TauCeti
