/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.TendstoCofinite
public import TauCeti.Data.Rat.SquarefreePart
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic
import TauCeti.Algebra.Group.Even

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
* `TauCeti.Multiquadratic.dvd_fundamentalDiscriminant_iff`: for `p` coprime to `2`,
  `p ∣ fundamentalDiscriminant d ↔ p ∣ d` (the ramified odd primes are the divisors of `d`).
* `TauCeti.Multiquadratic.two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one`:
  `2 ∤ fundamentalDiscriminant d ↔ d ≡ 1 (mod 4)` (`2` is unramified exactly then).
* `TauCeti.Multiquadratic.dvd_fundamentalDiscriminant`: `d ∣ fundamentalDiscriminant d`.
* `TauCeti.Multiquadratic.dvd_fundamentalDiscriminant_or_of_dvd_squarefreePart_mul`: a prime
  dividing the fundamental discriminant of the squarefree part of `d e` divides that of `d` or that
  of `e`.
* `TauCeti.Multiquadratic.not_dvd_of_isCoprime_fundamentalDiscriminant`,
  `TauCeti.Multiquadratic.emod_four_eq_one_of_isCoprime_fundamentalDiscriminant`: if the
  fundamental discriminants of `a` and `c` are coprime, then `a` and `c` have no common prime
  factor, and `a ≡ 1 (mod 4)` when `c` is even.
* `TauCeti.Multiquadratic.fundamentalDiscriminant_ne_zero`: it is nonzero for nonzero `d`.
* `TauCeti.Multiquadratic.fundamentalDiscriminant_pos_iff`: it is positive exactly when `d` is.
* `TauCeti.Multiquadratic.abs_le_abs_fundamentalDiscriminant`: `|d| ≤ |fundamentalDiscriminant d|`.
* `TauCeti.Multiquadratic.fundamentalDiscriminant_primeDiscriminantRadicand`: a prime discriminant
  is the fundamental discriminant of its own radicand.
* `TauCeti.Multiquadratic.prod_neg_four_oddPrimeDiscriminant`: for an odd prime `p`, the
  fundamental discriminant of `-p*` factors as `(-4) · p*`.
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

/-- The preimage of a finite set under `fundamentalDiscriminant` is finite. -/
instance : Filter.TendstoCofinite fundamentalDiscriminant :=
  Filter.tendstoCofinite_of_injective fundamentalDiscriminant_injective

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

/-- In a field of characteristic different from two, replacing the numerator `d` by
`fundamentalDiscriminant d` (either `d` or `4 * d`) preserves squareness of a quotient.
The replacement is a fundamental discriminant exactly when `d` is squarefree. -/
theorem isSquare_fundamentalDiscriminant_div_iff {K : Type*} [Field K] [NeZero (2 : K)]
    (d : ℤ) (a : K) :
    IsSquare ((fundamentalDiscriminant d : K) / a) ↔ IsSquare ((d : K) / a) := by
  obtain ⟨c, hc, he⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  have hc0 : (c : K) ≠ 0 := by rcases hc with rfl | rfl <;> simp [NeZero.ne]
  rw [← he, Int.cast_mul, Int.cast_pow, mul_div_assoc, hc0.isUnit.isSquare_sq_mul_iff]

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

/-- **The fundamental discriminant of `d` has the sign of `d`**: it is positive exactly when `d`
is, being `d` or `4 * d`. -/
@[simp] theorem fundamentalDiscriminant_pos_iff {d : ℤ} :
    0 < fundamentalDiscriminant d ↔ 0 < d := by
  rw [fundamentalDiscriminant_def]
  split_ifs <;> omega

/-- **The fundamental discriminant of a squarefree integer is a fundamental discriminant.** When
`d ≡ 1 (mod 4)` the value is `d` itself (`≡ 1 (mod 4)`, squarefree); otherwise `d ≡ 2` or
`3 (mod 4)` (it cannot be `0 (mod 4)`, as `4 = 2²` would break squarefreeness) and the value is
`4 * d`. -/
theorem isFundamentalDiscr_fundamentalDiscriminant {d : ℤ} (hd : Squarefree d) :
    Int.IsFundamentalDiscr (fundamentalDiscriminant d) := by
  have h4 := TauCeti.Int.not_four_dvd_of_squarefree hd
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

/-- An integer divides its fundamental discriminant, which is `d` or `4 * d`. -/
theorem dvd_fundamentalDiscriminant (d : ℤ) : d ∣ fundamentalDiscriminant d := by
  rcases fundamentalDiscriminant_eq_self_or_four_mul d with h | h <;> rw [h]
  exact dvd_mul_left _ _

/-- A prime dividing the fundamental discriminant of the squarefree part of `d e` divides the
fundamental discriminant of `d` or that of `e`. For squarefree `d` and `e`, this says that a prime
that ramifies in `ℚ(√(d e))` ramifies in `ℚ(√d)` or in `ℚ(√e)`. -/
theorem dvd_fundamentalDiscriminant_or_of_dvd_squarefreePart_mul {d e p : ℤ} (hp : Prime p)
    (h : p ∣ fundamentalDiscriminant ((d : ℚ) * e).squarefreePart) :
    p ∣ fundamentalDiscriminant d ∨ p ∣ fundamentalDiscriminant e := by
  obtain ⟨b, -, hb⟩ := Rat.exists_intCast_eq_squarefreePart_mul_sq (d * e)
  rw [Int.cast_mul] at hb
  set m := ((d : ℚ) * e).squarefreePart
  by_cases h2 : IsCoprime p 2
  · rw [dvd_fundamentalDiscriminant_iff h2] at h
    exact (hp.dvd_or_dvd (hb ▸ h.mul_right (b ^ 2))).imp
      (·.trans (dvd_fundamentalDiscriminant d)) (·.trans (dvd_fundamentalDiscriminant e))
  -- Otherwise `p = ±2`. If `d ≡ e ≡ 1 mod 4`, then `b` is odd and `m ≡ m b² = d e ≡ 1 mod 4`.
  have hp2 : Associated p 2 :=
    hp.irreducible.associated_of_dvd Int.prime_two.irreducible
      (by_contra fun hdvd ↦ h2 ((hp.irreducible.coprime_iff_not_dvd).mpr hdvd))
  simp only [hp2.dvd_iff_dvd_left] at h ⊢
  by_contra! hde
  simp only [two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one] at hde
  refine (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one m).mpr ?_ h
  have hde4 : m * b ^ 2 % 4 = 1 := by rw [← hb, Int.mul_emod, hde.1, hde.2]; rfl
  rw [Int.mul_emod, Int.sq_emod_four] at hde4
  rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2 <;> rw [hb2] at hde4 <;> omega

/-- If the fundamental discriminants of `a` and `c` are coprime, a non-unit dividing `c`, for
instance a prime factor of `c`, does not divide `a`. -/
theorem not_dvd_of_isCoprime_fundamentalDiscriminant {a c p : ℤ}
    (h : IsCoprime (fundamentalDiscriminant a) (fundamentalDiscriminant c)) (hp : ¬IsUnit p)
    (hpc : p ∣ c) : ¬p ∣ a := fun hpa ↦
  hp (h.isUnit_of_dvd' (hpa.trans (dvd_fundamentalDiscriminant a))
    (hpc.trans (dvd_fundamentalDiscriminant c)))

/-- If the fundamental discriminants of `a` and `c` are coprime and `c` is even, then
`a ≡ 1 (mod 4)`. -/
theorem emod_four_eq_one_of_isCoprime_fundamentalDiscriminant {a c : ℤ}
    (h : IsCoprime (fundamentalDiscriminant a) (fundamentalDiscriminant c)) (h2c : 2 ∣ c) :
    a % 4 = 1 :=
  (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one a).mp fun h2a ↦
    Int.prime_two.not_isUnit
      (h.isUnit_of_dvd' h2a (h2c.trans (dvd_fundamentalDiscriminant c)))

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

/-- For an odd prime `p`, the fundamental discriminant `-4p*` of `ℚ(√-p*)` is the product of the
distinct prime discriminants `-4` and `p*`. -/
theorem prod_neg_four_oddPrimeDiscriminant {p : ℕ} (hodd : Odd p) :
    ∏ P ∈ ({-4, oddPrimeDiscriminant p} : Finset ℤ), P =
      fundamentalDiscriminant (-oddPrimeDiscriminant p) := by
  have hmod : oddPrimeDiscriminant p % 4 = 1 := oddPrimeDiscriminant_mod_four_eq_one_iff.2 hodd
  rw [Finset.prod_pair (by omega), fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
  ring

end TauCeti.Multiquadratic
