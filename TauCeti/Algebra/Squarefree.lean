/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Ring.Associated
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Squarefree elements, squares, and modular arithmetic

This file records general facts about squarefree elements in monoids, unique factorization monoids,
natural numbers, and integers that Mathlib does not provide directly.

## Main results

### General monoids and unique factorization monoids

* `Squarefree.not_isSquare`: a squarefree non-unit of a monoid is not a square.
* `TauCeti.squarefree_neg_iff` and `Squarefree.neg`: negation preserves and reflects squarefreeness
  in any monoid with distributive negation.
* `TauCeti.squarefree_map_iff`: a multiplicative equivalence preserves and reflects squarefreeness.
* `TauCeti.squarefree_mul_iff`: in any commutative decomposition monoid, a product `x * y` is
  squarefree iff `x` and `y` are relatively prime and individually squarefree, generalizing
  Mathlib's `squarefree_mul_iff` without zero or cancellation.
* `Finset.squarefree_prod_iff`: in any commutative decomposition monoid, a finite product is
  squarefree iff its factors are pairwise relatively prime and individually squarefree,
  generalizing Mathlib's `Finset.squarefree_prod_of_pairwise_isCoprime` (in both directions)
  without zero or cancellation.
* `Squarefree.associated_of_associated_sq_mul`: in a unique factorization monoid, the factors of a
  square times squarefree decomposition are unique up to associates, the uniqueness half of
  Mathlib's `exists_sq_mul_squarefree`.

### Natural numbers and integers

* `Nat.squarefree_and_forall_odd_prime_not_dvd_iff` and
  `Int.squarefree_and_forall_odd_prime_not_dvd_iff`: a natural number (resp. integer) is squarefree
  with no odd prime factor iff it lies in `{1, 2}` (resp. `{1, -1, 2, -2}`).
* `Squarefree.isSquare_iff_eq_one` and `Squarefree.isSquare_intCast_iff_eq_one`: a squarefree
  integer is an integer square (or a rational square) iff it equals `1`.
* `Nat.four_dvd_or_exists_odd_prime_and_dvd_of_squarefree`: squarefreeness of *every* prime
  divisor of an `n > 2`, read in any ring, yields the single branch that Mathlib's
  `Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt` splits into.

### Modular arithmetic of squarefree integers

* `TauCeti.Int.not_four_dvd_of_squarefree` and
  `TauCeti.Int.emod_four_eq_two_or_three_of_squarefree`: the modulo-four restrictions on
  squarefree integers.
* `TauCeti.Int.not_dvd_two_mul_and_sq_dvd_sq_sub_of_squarefree` and
  `TauCeti.Int.not_dvd_two_mul_sub_one_and_sq_dvd_sq_sub_sub_of_squarefree`: the integer
  arithmetic behind Dedekind's criterion for `ℤ[√d]` (`d ≢ 1 (mod 4)`) and for
  `ℤ[(1 + √d)/2]` (`d ≡ 1 (mod 4)`), with `d` squarefree and `p` any non-unit.
* `TauCeti.Int.emod_eight_eq_of_eq_mul_sq_of_not_four_dvd`: removing a square factor
  preserves residues modulo eight when the original integer is not divisible by four.
* `Squarefree.emod_eight_eq_iff_exists_eq_mul_sq` and
  `TauCeti.Int.exists_eq_emod_eight_mul_sq_iff_exists_squarefree_emod_eight_mul_sq`:
  for any residue `r` not divisible by four, membership in the rational square class of an integer
  congruent to `r` modulo eight can be tested on an integer squarefree part.
-/

public section

/-! ### General monoids and unique factorization monoids -/

/-- A squarefree non-unit of a monoid is not a square. -/
theorem Squarefree.not_isSquare {R : Type*} [Monoid R] {a : R}
    (ha : Squarefree a) (hu : ¬ IsUnit a) : ¬ IsSquare a := by
  rintro ⟨r, rfl⟩
  exact hu ((ha r dvd_rfl).mul (ha r dvd_rfl))

/-- Negation preserves and reflects squarefreeness in any monoid with distributive negation. -/
@[simp]
theorem TauCeti.squarefree_neg_iff {R : Type*} [Monoid R] [HasDistribNeg R] {a : R} :
    Squarefree (-a) ↔ Squarefree a :=
  ((Associated.refl a).neg_left).squarefree_iff

/-- Negation preserves squarefreeness in any monoid with distributive negation. -/
theorem Squarefree.neg {R : Type*} [Monoid R] [HasDistribNeg R] {n : R}
    (hn : Squarefree n) : Squarefree (-n) :=
  TauCeti.squarefree_neg_iff.mpr hn

/-- A multiplicative equivalence preserves and reflects squarefreeness. -/
@[simp]
theorem TauCeti.squarefree_map_iff {F M N : Type*} [Monoid M] [Monoid N] [EquivLike F M N]
    [MulEquivClass F M N] (f : F) {a : M} : Squarefree (f a) ↔ Squarefree a := by
  refine ⟨fun h x hx ↦ (isUnit_map_iff f x).mp (h _ (by simpa using map_dvd f hx)),
    fun h y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := EquivLike.surjective f y
  rw [← map_mul, map_dvd_iff] at hy
  exact (h x hy).map f

/-- In a commutative decomposition monoid, `x * y` is squarefree if and only if `x` and `y` are
relatively prime and each is squarefree. This drops the zero and cancellation assumptions of
Mathlib's `squarefree_mul_iff`. -/
theorem TauCeti.squarefree_mul_iff {M : Type*} [CommMonoid M] [DecompositionMonoid M] {x y : M} :
    Squarefree (x * y) ↔ IsRelPrime x y ∧ Squarefree x ∧ Squarefree y := by
  refine ⟨fun h ↦ ⟨IsRelPrime.of_squarefree_mul h, h.of_mul_left, h.of_mul_right⟩,
    fun ⟨hxy, hx, hy⟩ d hd ↦ ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ((dvd_mul_left d d).trans hd)
  have hax : IsRelPrime a y := hxy.of_dvd_left ha
  have hby : IsRelPrime x b := hxy.of_dvd_right hb
  have ha' : IsUnit a := hx a ((hax.mul_left hax).dvd_of_dvd_mul_right
    ((mul_dvd_mul (dvd_mul_right a b) (dvd_mul_right a b)).trans hd))
  have hb' : IsUnit b := hy b ((hby.mul_right hby).symm.dvd_of_dvd_mul_left
    ((mul_dvd_mul (dvd_mul_left b a) (dvd_mul_left b a)).trans hd))
  exact ha'.mul hb'

open scoped Function in
/-- In a commutative decomposition monoid, a finite product is squarefree if and only if its factors
are pairwise relatively prime and individually squarefree. The backward direction generalizes
Mathlib's `Finset.squarefree_prod_of_pairwise_isCoprime` by dropping zero and cancellation. -/
theorem Finset.squarefree_prod_iff {ι M : Type*} [CommMonoid M] [DecompositionMonoid M]
    {s : Finset ι} {f : ι → M} :
    Squarefree (∏ i ∈ s, f i) ↔
      (s : Set ι).Pairwise (IsRelPrime on f) ∧ ∀ i ∈ s, Squarefree (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, TauCeti.squarefree_mul_iff, IsRelPrime.prod_right_iff, ih,
      Finset.coe_cons, Set.pairwise_insert, Finset.forall_mem_cons]
    exact ⟨fun ⟨hrel, ha', hp, hs⟩ ↦
        ⟨⟨hp, fun i hi _ ↦ ⟨hrel i hi, (hrel i hi).symm⟩⟩, ha', hs⟩,
      fun ⟨⟨hp, hrel⟩, ha', hs⟩ ↦
        ⟨fun i hi ↦ (hrel i hi fun h ↦ ha (h ▸ hi)).1, ha', hp, hs⟩⟩

/-- **Uniqueness of the square times squarefree factorization.** In a unique factorization monoid,
if `e₁ ^ 2 * d₁` and `e₂ ^ 2 * d₂` are associated with `e₁ ≠ 0` and `d₁`, `d₂` squarefree, then the
square roots `e₁` and `e₂` are associated, and so are the squarefree parts `d₁` and `d₂`. This is
the uniqueness complementing Mathlib's existence statement `exists_sq_mul_squarefree`. -/
theorem Squarefree.associated_of_associated_sq_mul {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {e₁ e₂ d₁ d₂ : R} (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (he₁ : e₁ ≠ 0) (h : Associated (e₁ ^ 2 * d₁) (e₂ ^ 2 * d₂)) :
    Associated e₁ e₂ ∧ Associated d₁ d₂ := by
  have : Nontrivial R := nontrivial_of_ne e₁ 0 he₁
  obtain ⟨u, hu⟩ := h
  have hd₁u : Squarefree (d₁ * u) :=
    (associated_mul_unit_right d₁ u u.isUnit).squarefree_iff.mp hd₁
  have hu' : e₁ ^ 2 * (d₁ * u) = e₂ ^ 2 * d₂ := by rw [← mul_assoc]; exact hu
  have he₂ : e₂ ≠ 0 := by
    rintro rfl
    simp [he₁, hd₁u.ne_zero] at hu'
  have hsq : IsSquare (d₁ * u * d₂) := by
    refine IsSquare.of_mul_right (pow_ne_zero 2 he₂) ⟨e₁ * (d₁ * u), ?_⟩ (IsSquare.sq e₂)
    calc
      d₁ * u * d₂ * e₂ ^ 2 = d₁ * u * (e₂ ^ 2 * d₂) := by ac_rfl
      _ = d₁ * u * (e₁ ^ 2 * (d₁ * u)) := by rw [hu']
      _ = e₁ * (d₁ * u) * (e₁ * (d₁ * u)) := by rw [sq]; ac_rfl
  have hd' : Associated (d₁ * u) d₂ := hd₁u.associated_of_isSquare_mul hd₂ hsq
  obtain ⟨v, hv⟩ := hd'
  have hesq : Associated (e₁ ^ 2) (e₂ ^ 2) := by
    refine ⟨v⁻¹, mul_right_cancel₀ hd₁u.ne_zero ?_⟩
    calc
      e₁ ^ 2 * ↑v⁻¹ * (d₁ * u) = e₁ ^ 2 * (d₁ * u) * ↑v⁻¹ := by ac_rfl
      _ = e₂ ^ 2 * d₂ * ↑v⁻¹ := by rw [hu']
      _ = e₂ ^ 2 * (d₁ * u * v) * ↑v⁻¹ := by rw [← hv]
      _ = e₂ ^ 2 * (d₁ * u) := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  exact ⟨associated_of_dvd_dvd
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hesq.dvd)
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hesq.dvd'),
    (associated_mul_unit_right d₁ u u.isUnit).trans ⟨v, hv⟩⟩

/-! ### Natural numbers and integers -/

/-- A natural number is squarefree with no odd prime factor if and only if it is `1` or `2`. -/
theorem Nat.squarefree_and_forall_odd_prime_not_dvd_iff (n : ℕ) :
    (Squarefree n ∧ ∀ p : ℕ, p.Prime → Odd p → ¬ p ∣ n) ↔ n = 1 ∨ n = 2 := by
  refine ⟨fun ⟨hsf, hodd⟩ ↦ ?_, ?_⟩
  · rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd n with ⟨k, rfl⟩ | ⟨p, hp, hpn, hpo⟩
    · have hk1 : k ≤ 1 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · exact zero_le_one
        exact ((Nat.squarefree_pow_iff (by decide) hk0).1 hsf).2.le
      interval_cases k <;> simp
    · exact absurd hpn (hodd p hp hpo)
  · rintro (rfl | rfl)
    · exact ⟨squarefree_one, fun p hp _ h ↦ hp.ne_one (Nat.eq_one_of_dvd_one h)⟩
    · refine ⟨Nat.squarefree_two, fun p hp hpo h ↦ ?_⟩
      rcases (Nat.dvd_prime Nat.prime_two).mp h with rfl | rfl
      · exact hp.ne_one rfl
      · exact Nat.not_odd_iff_even.mpr even_two hpo

/-- An integer is squarefree with no odd prime factor if and only if it is `1`, `-1`, `2`,
or `-2`. -/
theorem Int.squarefree_and_forall_odd_prime_not_dvd_iff (a : ℤ) :
    (Squarefree a ∧ ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ a) ↔
      a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by
  simp_rw [← Int.squarefree_natAbs, Int.natCast_dvd,
    Nat.squarefree_and_forall_odd_prime_not_dvd_iff, Int.natAbs_eq_iff]
  tauto

/-- A squarefree integer is an integer square if and only if it equals `1`. -/
theorem Squarefree.isSquare_iff_eq_one {n : ℤ} (hn : Squarefree n) : IsSquare n ↔ n = 1 :=
  ⟨fun hs ↦ Int.eq_of_squarefree_of_isSquare_mul hn squarefree_one (by simpa using hs),
    by rintro rfl; exact IsSquare.one⟩

/-- A squarefree integer is a rational square if and only if it equals `1`. -/
theorem Squarefree.isSquare_intCast_iff_eq_one {n : ℤ} (hn : Squarefree n) :
    IsSquare ((n : ℤ) : ℚ) ↔ n = 1 :=
  Rat.isSquare_intCast_iff.trans hn.isSquare_iff_eq_one

namespace Nat

/-- **From uniform squarefreeness to the sharp branch.** If every prime dividing `n > 2` is
squarefree in `R`, then either `4 ∣ n` and `2` is squarefree there, or some *odd* prime divides
`n` and is squarefree there.

Mathlib's `Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt` supplies the dichotomy on `n`; what
this adds is carrying the squarefreeness through it. The point of stating it is that the two
hypotheses differ in usability: the uniform one can be established with no knowledge of `n` — over
`ℤ` it is free, since every rational prime is squarefree — while the branch-dependent one is what a
proof consumes. Anything proved from the sharp form is therefore available from the uniform form
through this lemma.

The ambient ring may be noncommutative. `Squarefree` is a `Monoid` notion and the integer casts
need `AddGroupWithOne`; `Ring` is the bundled class supplying both with a single `1`, which is
the unit `IsUnit` refers to inside `Squarefree`. -/
theorem four_dvd_or_exists_odd_prime_and_dvd_of_squarefree {R : Type*} [Ring R] {n : ℕ}
    (hn : 2 < n) (hsf : ∀ p : ℕ, p.Prime → p ∣ n → Squarefree ((p : ℤ) : R)) :
    (4 ∣ n ∧ Squarefree (2 : R)) ∨
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ Squarefree ((p : ℤ) : R) := by
  rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hn with h4 | ⟨p, hp, hpn, hodd⟩
  · exact Or.inl ⟨h4, by simpa using hsf 2 Nat.prime_two (dvd_trans ⟨2, rfl⟩ h4)⟩
  · have hp_ne_two : p ≠ 2 := by rintro rfl; rw [Nat.odd_iff] at hodd; omega
    exact Or.inr ⟨p, hp, hp_ne_two, hpn, hsf p hp hpn⟩

end Nat

/-! ### Modular arithmetic of squarefree integers -/

namespace TauCeti.Int

/-- A squarefree integer is not divisible by four. -/
theorem not_four_dvd_of_squarefree {n : ℤ} (hn : Squarefree n) : ¬ (4 : ℤ) ∣ n :=
  fun h => (Int.isUnit_iff.not.mpr (by decide)) (hn 2 (by simpa using h))

/-- A squarefree integer not congruent to one modulo four is congruent to two or three. -/
theorem emod_four_eq_two_or_three_of_squarefree {n : ℤ} (hn : Squarefree n)
    (h : n % 4 ≠ 1) : n % 4 = 2 ∨ n % 4 = 3 := by
  have := not_four_dvd_of_squarefree hn
  omega

/-- For a squarefree integer `d ≢ 1 (mod 4)` and a non-unit integer `p`, no `r` has both
`p ∣ 2r` and `p² ∣ r² - d`: any prime divisor `q` of `p` either divides `r` (giving `q² ∣ d`) or
satisfies `q = ±2` with `r` odd (giving `d ≡ r² ≡ 1 (mod 4)`). This is Dedekind's criterion for
`ℤ[√d]`. -/
theorem not_dvd_two_mul_and_sq_dvd_sq_sub_of_squarefree {p d : ℤ} (hp : ¬ IsUnit p)
    (hd : Squarefree d) (hd4 : d % 4 ≠ 1) (r : ℤ) :
    ¬ (p ∣ 2 * r ∧ p ^ 2 ∣ r ^ 2 - d) := by
  rintro ⟨h2r, hsq⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [zero_dvd_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, zero_pow two_ne_zero]
      at h2r hsq
    simp only [h2r, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      neg_eq_zero] at hsq
    exact hd.ne_zero hsq
  obtain ⟨q, hq_irr, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hp hp0
  have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have h2r' : q ∣ 2 * r := hqp.trans h2r
  have hsq' : q ^ 2 ∣ r ^ 2 - d := (pow_dvd_pow_of_dvd hqp 2).trans hsq
  by_cases hqr : q ∣ r
  · -- `q ∣ r` gives `q² ∣ r²`, hence `q² ∣ d`.
    have hqd : q * q ∣ d := by
      have := dvd_sub (pow_dvd_pow_of_dvd hqr 2) hsq'
      rwa [sub_sub_cancel, sq] at this
    exact hq.not_isUnit (hd _ hqd)
  · -- Otherwise `q ∣ 2`, so `q² = 4` and `r` is odd, whence `d ≡ r² ≡ 1 (mod 4)`.
    have h2 : q ∣ 2 := (hq.dvd_or_dvd h2r').resolve_right hqr
    have hq4 : q ^ 2 = 4 := by
      have habs : q.natAbs ∣ 2 := by simpa using Int.natAbs_dvd_natAbs.mpr h2
      rcases (Nat.dvd_prime Nat.prime_two).mp habs with h | h
      · exact absurd (Int.isUnit_iff_natAbs_eq.mpr h) hq.not_isUnit
      · rw [← Int.natAbs_sq, h]
        norm_num
    have hodd : r % 2 = 1 := by
      by_contra hev
      exact hqr (h2.trans (by omega))
    rw [hq4] at hsq'
    obtain ⟨k, hk⟩ := hsq'
    have hr2 : r ^ 2 % 4 = 1 := by
      have hr' : r = 2 * (r / 2) + 1 := by omega
      rw [hr']
      ring_nf
      omega
    omega

/-- For a squarefree integer `d ≡ 1 (mod 4)` and a non-unit integer `p`, no `r` has both
`p ∣ 2r - 1` and `p² ∣ r² - r - (d - 1)/4`: since `d = (2r - 1)² - 4 (r² - r - (d - 1)/4)`, both
would force `p² ∣ d`. This is Dedekind's criterion for `ℤ[(1 + √d)/2]`. -/
theorem not_dvd_two_mul_sub_one_and_sq_dvd_sq_sub_sub_of_squarefree {p d : ℤ} (hp : ¬ IsUnit p)
    (hd : Squarefree d) (hd4 : d % 4 = 1) (r : ℤ) :
    ¬ (p ∣ 2 * r - 1 ∧ p ^ 2 ∣ r ^ 2 - r - (d - 1) / 4) := by
  rintro ⟨⟨t, ht⟩, hsq⟩
  have h4 : d = (2 * r - 1) ^ 2 - 4 * (r ^ 2 - r - (d - 1) / 4) := by
    have : 4 * ((d - 1) / 4) = d - 1 := by omega
    linear_combination -this
  have hpd : p * p ∣ d := by
    rw [h4, ht, ← sq]
    exact dvd_sub (by rw [mul_pow]; exact dvd_mul_right _ _) (dvd_mul_of_dvd_right hsq _)
  exact hp (hd _ hpd)

/-- Removing an integer square factor preserves the residue modulo eight when the original
integer is not divisible by four. -/
theorem emod_eight_eq_of_eq_mul_sq_of_not_four_dvd {n s b : ℤ} (h : n = s * b ^ 2)
    (hn : ¬ (4 : ℤ) ∣ n) : n % 8 = s % 8 := by
  have hb : ¬ (2 : ℤ) ∣ b := by
    rintro ⟨k, rfl⟩
    apply hn
    refine ⟨s * k ^ 2, ?_⟩
    rw [h]
    ring
  have hsq : b ^ 2 % 8 = 1 := by
    have hodd : Odd b := Int.not_even_iff_odd.mp (fun h => hb h.two_dvd)
    have := Int.dvd_iff_emod_eq_zero.mp (Int.eight_dvd_sq_sub_one_of_odd hodd)
    omega
  rw [h, Int.mul_emod, hsq, mul_one, Int.emod_emod]

end TauCeti.Int

/-- For a squarefree integer `n` and any residue `r` not divisible by four, `n % 8 = r` holds if
and only if `n` lies in the rational square class of an integer congruent to `r` modulo eight. -/
theorem Squarefree.emod_eight_eq_iff_exists_eq_mul_sq {n r : ℤ} (hn : Squarefree n)
    (hr : ¬ (4 : ℤ) ∣ r) :
    n % 8 = r ↔ ∃ (c : ℤ) (q : ℚ), c % 8 = r ∧ (n : ℚ) = c * q ^ 2 := by
  refine ⟨fun h ↦ ⟨n, 1, h, by simp⟩, ?_⟩
  rintro ⟨c, q, hc, h⟩
  have hsq : IsSquare (n * c) := Rat.isSquare_intCast_iff.mp
    ⟨(c : ℚ) * q, by push_cast; rw [h]; ring⟩
  obtain ⟨z, hz⟩ := hsq
  obtain ⟨e, he⟩ : n ∣ z := (hn.dvd_pow_iff_dvd two_ne_zero).mp ⟨c, by simpa [sq] using hz.symm⟩
  have hce : c = n * e ^ 2 := by
    rw [he] at hz
    apply mul_left_cancel₀ hn.ne_zero
    linear_combination hz
  have hc4 : ¬ (4 : ℤ) ∣ c := by
    intro h4
    exact hr (by omega)
  exact (TauCeti.Int.emod_eight_eq_of_eq_mul_sq_of_not_four_dvd hce hc4).symm.trans hc

namespace TauCeti.Int

/-- For any residue `r` not divisible by four, an integer lies in the rational square class of an
integer congruent to `r` modulo eight if and only if its squarefree part is congruent to `r` modulo
eight. The nonzero square factor excludes zero, which has no squarefree part. -/
theorem exists_eq_emod_eight_mul_sq_iff_exists_squarefree_emod_eight_mul_sq
    {n r : ℤ} (hr : ¬ (4 : ℤ) ∣ r) :
    (∃ (c : ℤ) (q : ℚ), c % 8 = r ∧ q ≠ 0 ∧ (n : ℚ) = c * q ^ 2) ↔
      ∃ s b : ℤ, Squarefree s ∧ b ≠ 0 ∧ n = s * b ^ 2 ∧ s % 8 = r := by
  constructor
  · rintro ⟨c, q, hc, hq, h⟩
    have hn : n ≠ 0 := by
      intro hn
      have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      exact mul_ne_zero hc0 (pow_ne_zero 2 hq) (h.symm.trans (by simp [hn]))
    obtain ⟨b, s, hbs, hs⟩ := exists_sq_mul_squarefree n
    have hb : b ≠ 0 := by
      rintro rfl
      simp [hn.symm] at hbs
    have hns : n = s * b ^ 2 := by rw [← hbs, mul_comm]
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    refine ⟨s, b, hs, hb, hns, (hs.emod_eight_eq_iff_exists_eq_mul_sq hr).mpr ⟨c, q / b, hc, ?_⟩⟩
    have hnQ : (n : ℚ) = s * (b : ℚ) ^ 2 := by exact_mod_cast hns
    field_simp
    linear_combination h - hnQ
  · rintro ⟨s, b, -, hb, hn, hs⟩
    exact ⟨s, b, hs, by exact_mod_cast hb, by exact_mod_cast hn⟩

end TauCeti.Int
