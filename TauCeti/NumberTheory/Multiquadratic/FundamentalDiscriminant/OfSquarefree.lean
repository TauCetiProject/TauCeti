/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Rat.SquarefreePart
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic

/-!
# The fundamental discriminant of a squarefree radicand

For a squarefree integer `d`, the quadratic field `ℚ(√d)` has discriminant `d` when
`d ≡ 1 (mod 4)` and `4 * d` otherwise. This file packages that assignment as a function
`TauCeti.Multiquadratic.fundamentalDiscriminant` and proves the two facts the genus-field
constructions need of it: for squarefree `d` the value is a fundamental discriminant (so
`FundamentalDiscriminant/Factorization` splits it into prime discriminants), and it differs from
`d` by a square, so it names the *same* quadratic field `ℚ(√d)`.

The genus field of `ℚ(√d)` is the compositum of the `ℚ(√(radicand D*))` over the prime
discriminants `D*` dividing the discriminant of `ℚ(√d)`; this function supplies that discriminant
from the squarefree radicand `d`.

Conversely, every fundamental discriminant `D` arises this way from exactly one squarefree
radicand, the squarefree part `Rat.squarefreePart D` of `D`: the radicand of the quadratic field
of discriminant `D`.

It also records which primes divide the fundamental discriminant, feeding the prime-ramification
law in `Quadratic/Ramification.lean`: a prime coprime to `2` divides it exactly when it divides
`d`, and `2` divides it exactly when `d ≢ 1 (mod 4)`.

## Main definitions and results

* `TauCeti.Multiquadratic.fundamentalDiscriminant`: `d` if `d ≡ 1 (mod 4)`, else `4 * d`, with its
  defining equation `fundamentalDiscriminant_def`.
* `TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant`,
  `TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant_iff`:
  `fundamentalDiscriminant d` is a fundamental discriminant if and only if `d` is squarefree.
* `TauCeti.Multiquadratic.fundamentalDiscriminant_injective`,
  `TauCeti.Multiquadratic.fundamentalDiscriminant_inj`,
  `TauCeti.Multiquadratic.fundamentalDiscriminant_eq_one_iff`: `fundamentalDiscriminant` is
  injective on `ℤ` and takes the value `1` only at `1`.
* `Int.IsFundamentalDiscr.squarefree_ite`, `Int.IsFundamentalDiscr.fundamentalDiscriminant_ite`,
  `Int.IsFundamentalDiscr.existsUnique_squarefree_fundamentalDiscriminant_eq`,
  `TauCeti.Multiquadratic.isFundamentalDiscr_iff_exists_squarefree`: every fundamental discriminant
  `D` equals `fundamentalDiscriminant d` for a unique squarefree `d`, namely `D` if `D ≡ 1 (mod 4)`
  and `D / 4` otherwise.
* `TauCeti.Multiquadratic.squarefreePart_fundamentalDiscriminant`,
  `Int.IsFundamentalDiscr.fundamentalDiscriminant_squarefreePart`: the squarefree part inverts
  `fundamentalDiscriminant` on squarefree radicands and on fundamental discriminants.
* `TauCeti.Multiquadratic.exists_sq_mul_eq_fundamentalDiscriminant`: it equals `c² * d` for some
  `c ∈ {1, 2}`, so it lies in the square class of `d`.
* `TauCeti.Multiquadratic.exists_eq_sq_mul_fundamentalDiscriminant_squarefreePart`,
  `Int.IsFundamentalDiscr.fundamentalDiscriminant_squarefreePart_sq_mul`: every
  `n ≡ 0, 1 (mod 4)` is `f² D` for a nonzero integer `f` and the fundamental discriminant `D` of its
  square class, and `D` is the only fundamental discriminant with this property.
* `TauCeti.Multiquadratic.dvd_fundamentalDiscriminant_iff`: for `p` coprime to `2`,
  `p ∣ fundamentalDiscriminant d ↔ p ∣ d` (the ramified odd primes are the divisors of `d`).
* `TauCeti.Multiquadratic.two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one`:
  `2 ∤ fundamentalDiscriminant d ↔ d ≡ 1 (mod 4)` (`2` is unramified exactly then).
* `TauCeti.Multiquadratic.fundamentalDiscriminant_ne_zero`: it is nonzero for nonzero `d`.
* `TauCeti.Multiquadratic.abs_le_abs_fundamentalDiscriminant`: `|d| ≤ |fundamentalDiscriminant d|`.
* `TauCeti.Multiquadratic.fundamentalDiscriminant_primeDiscriminantRadicand`: a prime discriminant
  is the fundamental discriminant of its own radicand.
-/

public section

namespace TauCeti.Multiquadratic

/-- The **fundamental discriminant** attached to an integer `d`: the discriminant of the quadratic
field `ℚ(√d)` for squarefree `d`, namely `d` when `d ≡ 1 (mod 4)` and `4 * d` otherwise. -/
def fundamentalDiscriminant (d : ℤ) : ℤ := if d % 4 = 1 then d else 4 * d

@[simp] theorem fundamentalDiscriminant_of_mod_four_eq_one {d : ℤ} (hd : d % 4 = 1) :
    fundamentalDiscriminant d = d := ite_eq_left hd

@[simp] theorem fundamentalDiscriminant_of_mod_four_ne_one {d : ℤ} (hd : d % 4 ≠ 1) :
    fundamentalDiscriminant d = 4 * d := ite_eq_right hd

theorem fundamentalDiscriminant_def (d : ℤ) :
    fundamentalDiscriminant d = if d % 4 = 1 then d else 4 * d := by
  by_cases h : d % 4 = 1
  · rw [ite_eq_left h]; exact fundamentalDiscriminant_of_mod_four_eq_one h
  · rw [ite_eq_right h]; exact fundamentalDiscriminant_of_mod_four_ne_one h

/-- The fundamental discriminant attached to `1` is `1`. -/
@[simp] theorem fundamentalDiscriminant_one : fundamentalDiscriminant 1 = 1 := (rfl)

/-- `fundamentalDiscriminant` is injective on all integers: its residue modulo `4` distinguishes
the `d ≡ 1 (mod 4)` branch from the `4 * d` branch. -/
theorem fundamentalDiscriminant_injective : Function.Injective fundamentalDiscriminant := by
  intro d₁ d₂ h
  rw [fundamentalDiscriminant_def, fundamentalDiscriminant_def] at h
  split_ifs at h <;> omega

/-- `fundamentalDiscriminant` is injective, stated as an equality equivalence for `simp`. -/
@[simp] theorem fundamentalDiscriminant_inj {d₁ d₂ : ℤ} :
    fundamentalDiscriminant d₁ = fundamentalDiscriminant d₂ ↔ d₁ = d₂ :=
  fundamentalDiscriminant_injective.eq_iff

/-- `fundamentalDiscriminant d = 1` if and only if `d = 1`. -/
@[simp] theorem fundamentalDiscriminant_eq_one_iff {d : ℤ} :
    fundamentalDiscriminant d = 1 ↔ d = 1 :=
  fundamentalDiscriminant_injective.eq_iff' fundamentalDiscriminant_one

/-- `fundamentalDiscriminant d` is `d` or `4 * d`. Implementation helper for
`exists_sq_mul_eq_fundamentalDiscriminant`. -/
private theorem fundamentalDiscriminant_eq_self_or_four_mul (d : ℤ) :
    fundamentalDiscriminant d = d ∨ fundamentalDiscriminant d = 4 * d := by
  by_cases h : d % 4 = 1
  · exact Or.inl (fundamentalDiscriminant_of_mod_four_eq_one h)
  · exact Or.inr (fundamentalDiscriminant_of_mod_four_ne_one h)

/-- `c² * d = fundamentalDiscriminant d` for some `c ∈ {1, 2}`: the fundamental discriminant
differs from `d` by a nonzero square, so `ℚ(√(fundamentalDiscriminant d)) = ℚ(√d)`. The
`c = 1 ∨ c = 2` restriction is part of the statement, so the multiplier is genuinely a
unit-or-`2` square (not the vacuous `c = 0`). -/
theorem exists_sq_mul_eq_fundamentalDiscriminant (d : ℤ) :
    ∃ c : ℤ, (c = 1 ∨ c = 2) ∧ c ^ 2 * d = fundamentalDiscriminant d := by
  rcases fundamentalDiscriminant_eq_self_or_four_mul d with h | h
  · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
  · exact ⟨2, Or.inr rfl, by rw [h]; ring⟩

/-- `|d| ≤ |fundamentalDiscriminant d|`: the fundamental discriminant is `d` or `4 * d`. -/
theorem abs_le_abs_fundamentalDiscriminant (d : ℤ) : |d| ≤ |fundamentalDiscriminant d| := by
  rcases fundamentalDiscriminant_eq_self_or_four_mul d with h | h <;> rw [h]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
  linarith [abs_nonneg d]

/-- **The fundamental discriminant of a nonzero integer is nonzero**, being a nonzero square
multiple of it. -/
theorem fundamentalDiscriminant_ne_zero {d : ℤ} (hd : d ≠ 0) :
    fundamentalDiscriminant d ≠ 0 := by
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  rw [← hcd]
  exact mul_ne_zero (pow_ne_zero 2 (by rcases hc with rfl | rfl <;> norm_num)) hd

/-- **The fundamental discriminant of a squarefree integer is a fundamental discriminant.** When
`d ≡ 1 (mod 4)` the value is `d` itself (`≡ 1 (mod 4)`, squarefree); otherwise `d ≡ 2` or
`3 (mod 4)` (it cannot be `0 (mod 4)`, as `4 = 2²` would break squarefreeness) and the value is
`4 * d`. -/
theorem isFundamentalDiscr_fundamentalDiscriminant {d : ℤ} (hd : Squarefree d) :
    Int.IsFundamentalDiscr (fundamentalDiscriminant d) := by
  have h4 : d % 4 ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ : (4 : ℤ) ∣ d := by omega
    exact absurd (hd 2 ⟨q, by rw [hq]; ring⟩) (by norm_num [Int.isUnit_iff])
  by_cases hmod : d % 4 = 1
  · rw [fundamentalDiscriminant_of_mod_four_eq_one hmod]
    exact Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hmod, hd⟩)
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hmod]
    exact Int.isFundamentalDiscr_four_mul.mpr ⟨hd, by omega⟩

/-- `fundamentalDiscriminant d` is a fundamental discriminant if and only if `d` is squarefree. -/
@[simp] theorem isFundamentalDiscr_fundamentalDiscriminant_iff {d : ℤ} :
    Int.IsFundamentalDiscr (fundamentalDiscriminant d) ↔ Squarefree d := by
  refine ⟨fun hD ↦ ?_, isFundamentalDiscr_fundamentalDiscriminant⟩
  by_cases hmod : d % 4 = 1
  · rw [fundamentalDiscriminant_of_mod_four_eq_one hmod] at hD
    exact ((Int.isFundamentalDiscr_iff_squarefree.mp hD).resolve_right (by omega)).2
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hmod] at hD
    exact (Int.isFundamentalDiscr_four_mul.mp hD).1

/-- The radicand `if D % 4 = 1 then D else D / 4` of a fundamental discriminant `D` is
squarefree. -/
theorem _root_.Int.IsFundamentalDiscr.squarefree_ite {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    Squarefree (if D % 4 = 1 then D else D / 4) := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hmod, hsf⟩ | ⟨hmod, hsf, -⟩
  · rwa [ite_eq_left hmod]
  · rwa [ite_eq_right (by omega)]

/-- Applying `fundamentalDiscriminant` to `if D % 4 = 1 then D else D / 4` recovers a fundamental
discriminant `D`. -/
theorem _root_.Int.IsFundamentalDiscr.fundamentalDiscriminant_ite {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) :
    fundamentalDiscriminant (if D % 4 = 1 then D else D / 4) = D := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hmod, -⟩ | ⟨hmod, -, hdiv⟩
  · rw [ite_eq_left hmod, fundamentalDiscriminant_of_mod_four_eq_one hmod]
  · rw [ite_eq_right (by omega), fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
    omega

/-- **Unique squarefree radicand of a fundamental discriminant.** Every fundamental discriminant
`D` equals `fundamentalDiscriminant d` for a unique squarefree integer `d`, namely `D` when
`D ≡ 1 (mod 4)` and `D / 4` otherwise. -/
theorem _root_.Int.IsFundamentalDiscr.existsUnique_squarefree_fundamentalDiscriminant_eq {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) :
    ∃! d : ℤ, Squarefree d ∧ fundamentalDiscriminant d = D := by
  refine ⟨if D % 4 = 1 then D else D / 4, ⟨hD.squarefree_ite, hD.fundamentalDiscriminant_ite⟩, ?_⟩
  rintro d ⟨-, hd⟩
  exact fundamentalDiscriminant_injective (hd.trans hD.fundamentalDiscriminant_ite.symm)

/-- An integer is a fundamental discriminant if and only if it is `fundamentalDiscriminant d` for
some squarefree integer `d`. -/
theorem isFundamentalDiscr_iff_exists_squarefree {D : ℤ} :
    Int.IsFundamentalDiscr D ↔ ∃ d : ℤ, Squarefree d ∧ fundamentalDiscriminant d = D := by
  refine ⟨fun hD ↦ ⟨_, hD.squarefree_ite, hD.fundamentalDiscriminant_ite⟩, ?_⟩
  rintro ⟨d, hd, rfl⟩
  exact isFundamentalDiscr_fundamentalDiscriminant hd

/-- The squarefree part of the fundamental discriminant of a squarefree `d` is `d`, the two
differing by the square `1` or `4`. -/
@[simp]
theorem squarefreePart_fundamentalDiscriminant {d : ℤ} (hd : Squarefree d) :
    (fundamentalDiscriminant d : ℚ).squarefreePart = d := by
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  refine (Rat.squarefreePart_eq_iff hd).mpr ⟨c, ?_, ?_⟩
  · rcases hc with rfl | rfl <;> norm_num
  · rw [← hcd]
    push_cast
    ring

/-- **A fundamental discriminant is the fundamental discriminant of its squarefree part.** The
squarefree part of `D` is its unique squarefree radicand, `D` if `D ≡ 1 (mod 4)` and `D / 4`
otherwise. -/
theorem _root_.Int.IsFundamentalDiscr.fundamentalDiscriminant_squarefreePart {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) : fundamentalDiscriminant (D : ℚ).squarefreePart = D := by
  obtain ⟨d, ⟨hd, rfl⟩, -⟩ := hD.existsUnique_squarefree_fundamentalDiscriminant_eq
  rw [squarefreePart_fundamentalDiscriminant hd]

/-- The squarefree part of a fundamental discriminant `D` is `1` exactly when `D = 1`. -/
theorem _root_.Int.IsFundamentalDiscr.squarefreePart_eq_one_iff {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) : (D : ℚ).squarefreePart = 1 ↔ D = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← hD.fundamentalDiscriminant_squarefreePart, h]
  exact fundamentalDiscriminant_of_mod_four_eq_one rfl

/-- **A fundamental discriminant is determined by its square class.** If `n = f² D` with `f ≠ 0`
and `D` a fundamental discriminant, then `D` is the fundamental discriminant of the squarefree
part of `n`. -/
theorem _root_.Int.IsFundamentalDiscr.fundamentalDiscriminant_squarefreePart_sq_mul {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) {f : ℤ} (hf : f ≠ 0) :
    fundamentalDiscriminant ((f ^ 2 * D : ℤ) : ℚ).squarefreePart = D := by
  rw [show ((f ^ 2 * D : ℤ) : ℚ) = D * (f : ℚ) ^ 2 by push_cast; ring,
    Rat.squarefreePart_mul_sq _ (by exact_mod_cast hf), hD.fundamentalDiscriminant_squarefreePart]

/-- **Every discriminant is a square times a fundamental discriminant.** An integer `n ≡ 0, 1`
(mod `4`) is `f²` times the fundamental discriminant of its squarefree part, for a nonzero integer
`f`. When `n` is not a square this is the factorization `n = f² D` of the discriminant of a
quadratic order into its squared conductor and the discriminant `D` of its field. -/
theorem exists_eq_sq_mul_fundamentalDiscriminant_squarefreePart {n : ℤ}
    (hn : n % 4 = 0 ∨ n % 4 = 1) :
    ∃ f : ℤ, f ≠ 0 ∧ n = f ^ 2 * fundamentalDiscriminant (n : ℚ).squarefreePart := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨1, one_ne_zero, by simp⟩
  obtain ⟨s, hs0, hs⟩ := Rat.exists_intCast_eq_squarefreePart_mul_sq hn0
  set d := (n : ℚ).squarefreePart
  by_cases h1 : d % 4 = 1
  · exact ⟨s, hs0, by rw [fundamentalDiscriminant_of_mod_four_eq_one h1, hs]; ring⟩
  -- otherwise `d ≡ 2, 3 (mod 4)`, since a squarefree `d` is not divisible by `4`; an odd `s`
  -- would give `n ≡ d (mod 4)`, so `s` is even
  have hsf : Squarefree d := Rat.squarefree_squarefreePart (by exact_mod_cast hn0)
  have h4 : d % 4 ≠ 0 := fun h ↦ by
    obtain ⟨q, hq⟩ : (4 : ℤ) ∣ d := Int.dvd_of_emod_eq_zero h
    exact absurd (hsf 2 ⟨q, by rw [hq]; ring⟩) (by norm_num [Int.isUnit_iff])
  obtain ⟨t, rfl⟩ : (2 : ℤ) ∣ s := by
    by_contra h2
    obtain ⟨k, rfl⟩ : Odd s := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr h2)
    have hk : n = 4 * (d * (k ^ 2 + k)) + d := by rw [hs]; ring
    omega
  exact ⟨t, by rintro rfl; simp at hs0,
    by rw [fundamentalDiscriminant_of_mod_four_ne_one h1, hs]; ring⟩

/-- For `p` coprime to `2`, divisibility by `fundamentalDiscriminant d` is the same as divisibility
by `d`: the only extra factor in the `d ≢ 1 (mod 4)` case is `4`, which is coprime to `p`. -/
@[simp] theorem dvd_fundamentalDiscriminant_iff {d p : ℤ} (hp : IsCoprime p 2) :
    p ∣ fundamentalDiscriminant d ↔ p ∣ d := by
  rw [fundamentalDiscriminant_def]
  split_ifs with h
  · exact Iff.rfl
  · -- `p` is coprime to `2`, hence to `4 = 2 * 2`; so `p ∣ 4 * d ↔ p ∣ d`.
    have hp4 : IsCoprime p 4 := by
      have h : IsCoprime p (2 * 2) := hp.mul_right hp
      norm_num at h; exact h
    refine ⟨fun hpd => hp4.dvd_of_dvd_mul_right ?_, fun hpd => hpd.mul_left 4⟩
    rwa [mul_comm] at hpd

/-- The fundamental discriminant is odd exactly when `d ≡ 1 (mod 4)` (otherwise it is `4d`).
Not `@[simp]`: `Int.two_dvd_ne_zero` already normalises `¬ 2 ∣ x` to `x % 2 = 1`, so this `¬ ∣`
left-hand side is not a simp normal form (it is applied explicitly instead). -/
theorem two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one (d : ℤ) :
    ¬ (2 : ℤ) ∣ fundamentalDiscriminant d ↔ d % 4 = 1 := by
  rw [fundamentalDiscriminant_def]; split_ifs with h <;> omega

/-- **A prime discriminant is the fundamental discriminant of its own radicand.** For an odd prime
discriminant this is the congruence `p* ≡ 1 (mod 4)`; for `-4`, `8`, `-8` it is the factor `4`
removed by `primeDiscriminantRadicand`. So `ℚ(√(radicand D))` is the quadratic field of
discriminant `D`. -/
theorem fundamentalDiscriminant_primeDiscriminantRadicand {D : ℤ} (hD : IsPrimeDiscriminant D) :
    fundamentalDiscriminant (primeDiscriminantRadicand D) = D := by
  rcases isPrimeDiscriminant_iff.mp hD with hev | ⟨p, _hp, hodd, rfl⟩
  · rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hev]
    rcases hev with rfl | rfl | rfl <;> norm_num [fundamentalDiscriminant_def]
  · rw [primeDiscriminantRadicand_oddPrimeDiscriminant hodd,
      fundamentalDiscriminant_of_mod_four_eq_one
        (oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd)]

end TauCeti.Multiquadratic
