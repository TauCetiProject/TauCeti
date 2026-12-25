/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Discriminant
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Simproc.Factors
import TauCeti.NumberTheory.LocalField.Quaternion.Examples
import TauCeti.NumberTheory.Quaternion.Definite
import TauCeti.NumberTheory.Quaternion.Ramification.Invariant
import TauCeti.NumberTheory.Quaternion.Ramification.Prime
import TauCeti.NumberTheory.Quaternion.Ramification.Subfield

/-!
# Worked examples: the ramified places of a quaternion algebra

This file checks the ramification predicates of `TauCeti.NumberTheory.Quaternion.Ramification.Basic`
on classical examples, together with the definiteness criteria of
`TauCeti.NumberTheory.Quaternion.Definite`, and computes the discriminant `D` of a list of symbol
algebras over `ℚ`: definite algebras of discriminant `2, 3, 5, 7, 11` and indefinite division
algebras of discriminant `6, 10, 15`.

**Hamilton's quaternions.** Over every number field, `ℍ[F,-1,-1]` is ramified at every real
place, since `-1` is negative there. Over `ℚ` it is ramified at the prime `p` exactly when
`p = 2`: the symbol `(-1, -1)_{ℚ_p}` is `+1` for odd `p` by Hensel's lemma and `-1` at `p = 2`.
So `ℍ[ℚ,-1,-1]` is ramified at exactly one finite and one real place, and `1 + 1 = 2` is even, as
the parity theorem `even_card_ramifiedFinitePlaces_add_card_ramifiedRealPlaces` demands. Its
discriminant is `D = 2`, which here equals the ramification bound `2`. It is definite, and `D`
has one prime factor, an odd number, as definiteness requires. The fields `ℚ(√2)` and `ℚ(√-7)` do
not embed in it: `2` is positive, and `-7` is a square in `ℚ_2`.

**Split symbols.** `ℍ[F,1,b]` is isomorphic to `M₂(F)`, so it is ramified nowhere and its
discriminant is the unit ideal. For `ℍ[ℚ,1,7]` the ramification bound is `14` while `D = 1`: the
discriminant is not the radical of the bound. Over `ℚ` it is indefinite, and `D = 1` has no prime
factors, so an indefinite algebra need not be a division algebra.

**Computed discriminants.** For the other algebras, each prime `p` dividing the ramification
bound `2 · num(a) · den(a) · num(b) · den(b)` is decided by Serre's closed formula for the Hilbert
symbol over `ℚ_p`, in Legendre symbols for odd `p` and by the signs `(u - 1)/2` and `(u² - 1)/8`
at `p = 2` (`TauCeti.NumberTheory.Quaternion.Ramification.Prime`), and
`TauCeti.QuaternionAlgebra.discNat_eq_of_forall_dvd_ramificationBound` assembles `D`:

* `ℍ[ℚ,-1,-3]`, `ℍ[ℚ,-2,-5]`, `ℍ[ℚ,-1,-7]` and `ℍ[ℚ,-1,-11]` have `D = 3, 5, 7, 11`;
* `ℍ[ℚ,-1,-13]` has `D = 2`, not `13`: `-1` is a square modulo `13`, and `(-1, -13)_2 = -1`;
* `ℍ[ℚ,-3,-2]` has `D = 2`, and its local invariants in `ℚ/ℤ` are `1/2` at `2` and at the real
  place, and `0` at every odd prime;
* `ℍ[ℚ,3,-1]`, `ℍ[ℚ,-2,5]` and `ℍ[ℚ,-3,5]` are indefinite, with `D = 6, 10, 15`, each with an even
  number of prime factors;
* `ℍ[ℚ,5,5]` has `D = 1`, although its ramification bound is `50`.

## Main results

* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_neg_one_neg_one_iff`: `ℍ[ℚ,-1,-1]` is ramified at
  `p` exactly when `p = 2`.
* `TauCeti.QuaternionAlgebra.ramifiedFinitePlaces_neg_one_neg_one_rat`: its only ramified finite
  place is the place above `2`.
* `TauCeti.QuaternionAlgebra.ramifiedRealPlaces_neg_one_neg_one`: `ℍ[F,-1,-1]` is ramified at
  every real place.
* `TauCeti.QuaternionAlgebra.discNat_neg_one_neg_one`: `ℍ[ℚ,-1,-1]` has discriminant `D = 2`.
* `TauCeti.QuaternionAlgebra.ramifiedFinitePlaces_one_left`,
  `TauCeti.QuaternionAlgebra.ramifiedRealPlaces_one_left`: `ℍ[F,1,b]` is ramified nowhere.
* `TauCeti.QuaternionAlgebra.discIdeal_one_left`, `TauCeti.QuaternionAlgebra.discNat_one_left`:
  `ℍ[F,1,b]` has unit discriminant.
* `TauCeti.QuaternionAlgebra.discNat_neg_one_neg_three`,
  `TauCeti.QuaternionAlgebra.discNat_neg_two_neg_five`,
  `TauCeti.QuaternionAlgebra.discNat_neg_one_neg_seven`,
  `TauCeti.QuaternionAlgebra.discNat_neg_one_neg_eleven`,
  `TauCeti.QuaternionAlgebra.discNat_neg_one_neg_thirteen`,
  `TauCeti.QuaternionAlgebra.discNat_neg_three_neg_two`: the definite algebras `ℍ[ℚ,-1,-3]`,
  `ℍ[ℚ,-2,-5]`, `ℍ[ℚ,-1,-7]`, `ℍ[ℚ,-1,-11]`, `ℍ[ℚ,-1,-13]` and `ℍ[ℚ,-3,-2]` have
  `D = 3, 5, 7, 11, 2, 2`.
* `TauCeti.QuaternionAlgebra.discNat_three_neg_one`,
  `TauCeti.QuaternionAlgebra.discNat_neg_two_five`,
  `TauCeti.QuaternionAlgebra.discNat_neg_three_five`: the indefinite algebras `ℍ[ℚ,3,-1]`,
  `ℍ[ℚ,-2,5]` and `ℍ[ℚ,-3,5]` have `D = 6, 10, 15`.
* `TauCeti.QuaternionAlgebra.discNat_five_five`: `ℍ[ℚ,5,5]` has `D = 1`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Chapter 14.
* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1.2, Theorem 1.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F]

/-! ### Hamilton's quaternions -/

/-- **Hamilton's quaternions over `ℚ`** are ramified at the prime `p` exactly when `p = 2`. -/
theorem isRamifiedAtPrime_neg_one_neg_one_iff (p : ℕ) [Fact p.Prime] :
    IsRamifiedAtPrime (-1) (-1) p ↔ p = 2 := by
  have hneg : Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (-1) = -1 := Units.ext (by simp)
  rw [isRamifiedAtPrime_def, hneg]
  rcases eq_or_ne p 2 with rfl | hp
  · simpa using hilbertSymbol_neg_one_neg_one_padicTwo
  · simp only [Padic.hilbertSymbol_neg_one_neg_one_of_ne_two p hp, hp, iff_false]
    decide

/-- The only finite place at which Hamilton's quaternions `ℍ[ℚ,-1,-1]` are ramified is the place
above `2`. -/
theorem ramifiedFinitePlaces_neg_one_neg_one_rat :
    ramifiedFinitePlaces (-1 : ℚˣ) (-1) =
      {(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩} := by
  ext v
  obtain ⟨⟨p, hp⟩, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective v
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_ramifiedFinitePlaces, ← isRamifiedAtPrime_iff_isRamifiedAt, Finset.mem_singleton,
    isRamifiedAtPrime_neg_one_neg_one_iff]
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
  exact congrArg (fun q : Nat.Primes ↦ (q : ℕ))
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h)

open Classical in
/-- Hamilton's quaternions `ℍ[F,-1,-1]` are ramified at every real place of `F`. -/
theorem ramifiedRealPlaces_neg_one_neg_one :
    ramifiedRealPlaces (-1 : Fˣ) (-1) = Finset.univ := by
  ext w
  simp [isRamifiedAtReal_iff]

open Classical in
/-- Hamilton's quaternions over `ℚ` are ramified at one finite and one real place, `1 + 1 = 2`
places in all. -/
example : (ramifiedFinitePlaces (-1 : ℚˣ) (-1)).card = 1 ∧
    (ramifiedRealPlaces (-1 : ℚˣ) (-1)).card = 1 := by
  refine ⟨by rw [ramifiedFinitePlaces_neg_one_neg_one_rat, Finset.card_singleton], ?_⟩
  rw [ramifiedRealPlaces_neg_one_neg_one, Finset.card_univ, Fintype.card_eq_one_iff]
  exact ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-- **Hamilton's quaternions over `ℚ`** have discriminant `D = 2`. -/
theorem discNat_neg_one_neg_one : discNat (-1 : ℚˣ) (-1) = 2 := by
  rw [discNat_def, ramifiedFinitePlaces_neg_one_neg_one_rat, Finset.prod_singleton]
  exact Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm ⟨2, Nat.prime_two⟩

/-- Hamilton's quaternions over `ℚ` are definite, and their discriminant `D = 2` has one prime
factor. -/
example : IsTotallyDefinite (-1 : ℚ) 0 (-1) ∧
    (discNat (-1 : ℚˣ) (-1)).primeFactors.card = 1 := by
  refine ⟨isTotallyDefinite_rat_iff.mpr (by norm_num), ?_⟩
  rw [discNat_neg_one_neg_one, Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton]

/-- The ramification bound of Hamilton's quaternions over `ℚ` is `2`, equal to their
discriminant. -/
example : ramificationBound (-1 : ℚˣ) (-1) = 2 := by
  norm_num [ramificationBound_def]

/-- Reduces a goal `discNat a b = n`, for explicit `a`, `b` and `n`, to the primes `p` dividing the
ramification bound `2 · num(a) · den(a) · num(b) · den(b)`: it checks that `n` is squarefree and
divides the bound, applies `TauCeti.QuaternionAlgebra.discNat_eq_of_forall_dvd_ramificationBound`,
and leaves the goal `p = p₁ ∨ … ∨ p = pₖ → (p ∣ n ↔ IsRamifiedAtPrime a b p)` over the prime
factors `p₁, …, pₖ` of the bound. -/
local macro "reduce_discNat_to_primes" : tactic => `(tactic| (
  refine discNat_eq_of_forall_dvd_ramificationBound
    (by norm_num [Nat.squarefree_iff_nodup_primeFactorsList]) (by norm_num [ramificationBound_def])
    fun p hp _ ↦ ?_
  norm_num [ramificationBound_def, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat] at hp
  revert hp))

/-! ### Quadratic fields that do not embed in Hamilton's quaternions -/

/-- `ℚ(√2)` does not embed in Hamilton's quaternions over `ℚ`: they are ramified at the real
place, and `2` is positive. -/
example {K : Type*} [Field K] [Algebra ℚ K] (x : K) (hx : x * x = 2) :
    IsEmpty (K →ₐ[ℚ] ℍ[ℚ,((-1 : ℚˣ) : ℚ),((-1 : ℚˣ) : ℚ)]) := by
  refine ⟨fun f ↦ ?_⟩
  have hx2 : x ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, rfl⟩
    refine Nat.prime_two.not_isSquare (Rat.isSquare_natCast_iff.1 ⟨q, ?_⟩)
    exact (algebraMap ℚ K).injective (by rw [map_mul, hx, map_natCast, Nat.cast_ofNat])
  have hw : IsRamifiedAtReal (-1 : ℚˣ) (-1) ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ := by
    simp [isRamifiedAtReal_iff]
  have h := neg_of_isRamifiedAtReal f hw hx2 (d := 2) (by rw [hx, map_ofNat])
  rw [map_ofNat] at h
  exact absurd h (by norm_num)

/-- `ℚ(√-7)` does not embed in Hamilton's quaternions over `ℚ`: they are ramified at `2`, and
`-7` is a square in `ℚ_2`. -/
example {K : Type*} [Field K] [Algebra ℚ K] (x : K) (hx : x * x = -7) :
    IsEmpty (K →ₐ[ℚ] ℍ[ℚ,((-1 : ℚˣ) : ℚ),((-1 : ℚˣ) : ℚ)]) := by
  refine ⟨fun f ↦ ?_⟩
  have hx7 : x ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, rfl⟩
    have hq : q * q = -7 :=
      (algebraMap ℚ K).injective (by rw [map_mul, hx, map_neg, map_ofNat])
    linarith [mul_self_nonneg q]
  refine not_isSquare_of_isRamifiedAtPrime f
    ((isRamifiedAtPrime_neg_one_neg_one_iff 2).2 rfl) hx7 (d := -7)
    (by rw [hx, map_neg, map_ofNat]) ?_
  -- `-7 = 1 + 4 * (-2)` is a square in `ℤ_2` by Hensel's lemma.
  have h2 : (-2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, Nat.cast_ofNat]
    exact dvd_neg.2 dvd_rfl
  have h7 := (HenselianRing.isSquare_one_add_four_mul_of_mem h2).map
    (PadicInt.Coe.ringHom (p := 2))
  have e : PadicInt.Coe.ringHom (1 + 4 * (-2 : ℤ_[2])) = algebraMap ℚ ℚ_[2] (-7) := by
    simp only [map_add, map_mul, map_neg, map_one, map_ofNat]
    norm_num
  rwa [e] at h7

/-! ### Definite algebras of prime discriminant -/

/-- The definite algebra `ℍ[ℚ,-1,-3]` has discriminant `D = 3`. -/
theorem discNat_neg_one_neg_three : discNat (-1) (Units.mk0 (-3 : ℚ) (by norm_num)) = 3 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 0) (β := 0) (m := -1) (n := -3) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 0) (β := 1) (m := -1) (n := -1)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

/-- The definite algebra `ℍ[ℚ,-2,-5]` has discriminant `D = 5`. -/
theorem discNat_neg_two_neg_five :
    discNat (Units.mk0 (-2 : ℚ) (by norm_num)) (Units.mk0 (-5 : ℚ) (by norm_num)) = 5 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 1) (β := 0) (m := -1) (n := -5) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 0) (β := 1) (m := -2) (n := -1)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

/-- The definite algebra `ℍ[ℚ,-1,-7]` has discriminant `D = 7`. -/
theorem discNat_neg_one_neg_seven : discNat (-1) (Units.mk0 (-7 : ℚ) (by norm_num)) = 7 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 0) (β := 0) (m := -1) (n := -7) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 0) (β := 1) (m := -1) (n := -1)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

/-- The definite algebra `ℍ[ℚ,-1,-11]` has discriminant `D = 11`. -/
theorem discNat_neg_one_neg_eleven : discNat (-1) (Units.mk0 (-11 : ℚ) (by norm_num)) = 11 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 0) (β := 0) (m := -1) (n := -11) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 0) (β := 1) (m := -1) (n := -1)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

/-- The definite algebra `ℍ[ℚ,-1,-13]` has discriminant `D = 2`, not `13`: `-1` is a square
modulo `13`, so the algebra is split at `13`, and it is ramified at `2` instead. -/
theorem discNat_neg_one_neg_thirteen : discNat (-1) (Units.mk0 (-13 : ℚ) (by norm_num)) = 2 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 0) (β := 0) (m := -1) (n := -13) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 0) (β := 1) (m := -1) (n := -1)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

/-- The definite algebra `ℍ[ℚ,-3,-2]` has discriminant `D = 2`: `-2` is a square modulo `3`, so the
algebra is split at `3`. -/
theorem discNat_neg_three_neg_two :
    discNat (Units.mk0 (-3 : ℚ) (by norm_num)) (Units.mk0 (-2 : ℚ) (by norm_num)) = 2 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 0) (β := 1) (m := -3) (n := -1) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 1) (β := 0) (m := -1) (n := -2)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

open ClassFieldTheory in
/-- The Brauer class of `ℍ[ℚ,-3,-2]` has local invariant `1/2` at the finite place above `2` and at
the real place, and at no other finite place. -/
example [Invertible (2 : ℚ)] :
    let x := brauerGroupEquivBr ℚ (.ofMul (BrauerGroup.quaternionClass
      (Units.mk0 (-3 : ℚ) (by norm_num)) (Units.mk0 (-2 : ℚ) (by norm_num))))
    (∀ v : HeightOneSpectrum (𝓞 ℚ), finiteInvAt ℚ v x = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ↔
      Rat.HeightOneSpectrum.natGenerator v = 2) ∧
    infiniteInvAt ℚ Rat.infinitePlace x = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  refine ⟨fun v ↦ ?_, (isRamifiedAtReal_iff_infiniteInvAt_eq_half
    (w := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩)).1 (isRamifiedAtReal_iff.2 (by simp))⟩
  rw [← isRamifiedAt_iff_finiteInvAt_eq_half, ← isRamifiedAtPrime_natGenerator_iff,
    ← prime_dvd_discNat_iff, discNat_neg_three_neg_two,
    Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v) Nat.prime_two]

/-! ### Indefinite division algebras -/

/-- The indefinite algebra `ℍ[ℚ,3,-1]` has discriminant `D = 6`. -/
theorem discNat_three_neg_one : discNat (Units.mk0 (3 : ℚ) (by norm_num)) (-1) = 6 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 0) (β := 0) (m := 3) (n := -1) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 1) (β := 0) (m := 1) (n := -1)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

/-- The indefinite algebra `ℍ[ℚ,-2,5]` has discriminant `D = 10`. -/
theorem discNat_neg_two_five :
    discNat (Units.mk0 (-2 : ℚ) (by norm_num)) (Units.mk0 (5 : ℚ) (by norm_num)) = 10 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 1) (β := 0) (m := -1) (n := 5) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 0) (β := 1) (m := -2) (n := 1)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

/-- The indefinite algebra `ℍ[ℚ,-3,5]` has discriminant `D = 15`. -/
theorem discNat_neg_three_five :
    discNat (Units.mk0 (-3 : ℚ) (by norm_num)) (Units.mk0 (5 : ℚ) (by norm_num)) = 15 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 0) (β := 0) (m := -3) (n := 5) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 1) (β := 0) (m := -1) (n := 5)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 0) (β := 1) (m := -3) (n := 1)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

/-- The symbol algebra `ℍ[ℚ,3,-1]` is indefinite, and its discriminant `D = 6` has two prime
factors, an even number. -/
example : ¬IsTotallyDefinite (3 : ℚ) 0 (-1) ∧
    (discNat (Units.mk0 (3 : ℚ) (by norm_num)) (-1)).primeFactors.card = 2 := by
  refine ⟨by norm_num [isTotallyDefinite_rat_iff], ?_⟩
  rw [discNat_three_neg_one]
  simp [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

/-! ### Split symbols -/

variable (b : Fˣ)

/-- The split symbol algebra `ℍ[F,1,b]` is ramified at no finite place. -/
theorem ramifiedFinitePlaces_one_left : ramifiedFinitePlaces (1 : Fˣ) b = ∅ := by
  ext v
  simp [isRamifiedAt_def]

/-- The split symbol algebra `ℍ[F,1,b]` is ramified at no real place. -/
theorem ramifiedRealPlaces_one_left : ramifiedRealPlaces (1 : Fˣ) b = ∅ := by
  ext w
  simp [isRamifiedAtReal_iff]

/-- The split symbol algebra `ℍ[F,1,b]` has unit discriminant. -/
theorem discIdeal_one_left : discIdeal (1 : Fˣ) b = 1 :=
  discIdeal_eq_one_iff.2 (ramifiedFinitePlaces_one_left b)

/-- The split symbol algebra `ℍ[ℚ,1,b]` has discriminant `D = 1`. -/
theorem discNat_one_left (b : ℚˣ) : discNat 1 b = 1 :=
  discNat_eq_one_iff.2 (ramifiedFinitePlaces_one_left b)

/-- For the split symbol algebra `ℍ[ℚ,1,7]` the ramification bound is `14`, but the discriminant
is `D = 1`. -/
example : ramificationBound 1 (Units.mk0 (7 : ℚ) (by norm_num)) = 14 ∧
    discNat 1 (Units.mk0 (7 : ℚ) (by norm_num)) = 1 := by
  refine ⟨?_, discNat_one_left _⟩
  norm_num [ramificationBound_def]

/-- The algebra `ℍ[ℚ,5,5]` is unramified at every prime: its discriminant is `D = 1`, although
its ramification bound is `50`. -/
theorem discNat_five_five :
    discNat (Units.mk0 (5 : ℚ) (by norm_num)) (Units.mk0 (5 : ℚ) (by norm_num)) = 1 := by
  reduce_discNat_to_primes
  rintro (rfl | rfl)
  · rw [isRamifiedAtPrime_two_iff (α := 0) (β := 0) (m := 5) (n := 5) (by decide)
      (by decide) (by norm_num) (by norm_num)]
    decide
  · rw [isRamifiedAtPrime_iff_of_ne_two (by decide) (α := 1) (β := 1) (m := 1) (n := 1)
      (by decide) (by decide) (by norm_num) (by norm_num)]
    norm_num

/-- The split symbol algebra `ℍ[ℚ,1,b]` is indefinite, and its discriminant `D = 1` has no prime
factors. -/
example (b : ℚˣ) : ¬IsTotallyDefinite (1 : ℚ) 0 b ∧ (discNat 1 b).primeFactors.card = 0 := by
  refine ⟨fun h ↦ ?_, by rw [discNat_one_left, Nat.primeFactors_one, Finset.card_empty]⟩
  exact (isTotallyDefinite_rat_iff.mp h).1.not_ge zero_le_one

end TauCeti.QuaternionAlgebra
