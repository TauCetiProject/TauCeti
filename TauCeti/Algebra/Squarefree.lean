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
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Squarefree
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Squarefree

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
* `Squarefree.dvd_of_sq_dvd_mul_sq`: in a unique factorization monoid, if `d ^ 2` divides
  `q * s ^ 2` with `q` squarefree, then `d` divides `s`.
* `TauCeti.dvd_two_mul_sub_iff_dvd_sq_add_four_mul`: in a commutative ring with unique
  factorization, under Dedekind's criterion, the two roots of `X² - b X - a` modulo `p` agree
  exactly when `p` divides the discriminant.

### Natural numbers and integers

* `Int.squarefree_and_forall_odd_prime_not_dvd_iff`: a squarefree integer has no odd prime factor
  iff it lies in `{1, -1, 2, -2}`. The natural number case is in `TauCeti.Data.Nat.Squarefree`.
* `Squarefree.isSquare_int_iff_eq_one` and `Squarefree.isSquare_intCast_rat_iff_eq_one`:
  a squarefree integer is an integer square (or a rational square) iff it equals `1`.
* `Nat.four_dvd_or_exists_odd_prime_and_dvd_of_squarefree`: squarefreeness of *every* prime
  divisor of an `n > 2`, read in any ring, yields the single branch that Mathlib's
  `Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt` splits into.

### Modular arithmetic of squarefree integers

* `TauCeti.Int.not_four_dvd_of_squarefree`, `TauCeti.Int.emod_four_eq_two_of_squarefree` and
  `TauCeti.Int.emod_four_eq_two_or_three_of_squarefree`: the modulo-four restrictions on
  squarefree integers.
* `TauCeti.Int.not_dvd_two_mul_and_sq_dvd_sq_sub_of_squarefree` and
  `TauCeti.Int.not_dvd_two_mul_sub_one_and_sq_dvd_sq_sub_sub_of_squarefree`: the integer
  arithmetic behind Dedekind's criterion for `ℤ[√d]` (`d ≢ 1 (mod 4)`) and for
  `ℤ[(1 + √d)/2]` (`d ≡ 1 (mod 4)`), with `d` squarefree and `p` any non-unit.
* `TauCeti.Int.emod_eight_eq_of_eq_mul_sq_of_not_four_dvd`: removing a square factor
  preserves residues modulo eight when the original integer is not divisible by four.
* `TauCeti.Int.exists_eq_emod_eight_mul_sq_iff_exists_squarefree_emod_eight_mul_sq`:
  for any residue `r` not divisible by four, membership in the rational square class of an integer
  congruent to `r` modulo eight can be tested on an integer squarefree part.
* `TauCeti.Int.emod_eight_eq_iff_exists_eq_mul_sq`: if the integer itself is not divisible by
  four, its own residue suffices.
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
  have he₂ : e₂ ^ 2 ≠ 0 :=
    left_ne_zero_of_mul (h.ne_zero_iff.mp (mul_ne_zero (pow_ne_zero 2 he₁) hd₁.ne_zero))
  have hd : Associated d₁ d₂ := by
    obtain ⟨u, hu⟩ := h
    have hu' : Associated d₁ (d₁ * u) := associated_mul_unit_right d₁ u u.isUnit
    refine hu'.trans ((hu'.squarefree_iff.mp hd₁).associated_of_isSquare_mul hd₂ ?_)
    refine IsSquare.of_mul_right he₂ ⟨e₁ * (d₁ * u), ?_⟩ (IsSquare.sq e₂)
    rw [mul_assoc] at hu
    calc
      d₁ * u * d₂ * e₂ ^ 2 = d₁ * u * (e₂ ^ 2 * d₂) := by ac_rfl
      _ = d₁ * u * (e₁ ^ 2 * (d₁ * u)) := by rw [hu]
      _ = e₁ * (d₁ * u) * (e₁ * (d₁ * u)) := by rw [sq]; ac_rfl
  have hesq := h.of_mul_right hd hd₁.ne_zero
  exact ⟨associated_of_dvd_dvd
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hesq.dvd)
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hesq.dvd'), hd⟩

/-- In a unique factorization monoid, if the square of `d` divides `q * s ^ 2` with `q` squarefree,
then `d` divides `s`. -/
theorem Squarefree.dvd_of_sq_dvd_mul_sq {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {d q s : R} (hq : Squarefree q) (h : d ^ 2 ∣ q * s ^ 2) :
    d ∣ s := by
  obtain rfl | hs := eq_or_ne s 0
  · exact dvd_zero d
  -- Divide `d` and `s` by a greatest common divisor `g`; what remains of `d` is a unit.
  obtain ⟨d, s, g, hds, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' d s hs
  rw [mul_pow, mul_pow, mul_left_comm] at h
  have hdq : d ^ 2 ∣ q := hds.pow.dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left (pow_ne_zero 2 (left_ne_zero_of_mul hs))).1 h)
  exact mul_dvd_mul_left g (hq d (sq d ▸ hdq)).dvd

/-- Let `r` be a root of `f = X² - b X - a` modulo `p` in a commutative ring with unique
factorization, and suppose that Dedekind's criterion holds at `r`: no non-unit `q` has both
`q ∣ f'(r) = 2r - b` and `q² ∣ f(r)`. Then `r` and the second root `b - r` agree modulo `p` exactly
when `p` divides the discriminant `b² + 4a`. Indeed `(2r - b)² = b² + 4a + 4 f(r)`, and a common
divisor of the discriminant and `f(r)` is squarefree. -/
theorem TauCeti.dvd_two_mul_sub_iff_dvd_sq_add_four_mul {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {p a b r : R} (hr : p ∣ r ^ 2 - b * r - a)
    (h : ∀ q : R, ¬ IsUnit q → ¬ (q ∣ 2 * r - b ∧ q ^ 2 ∣ r ^ 2 - b * r - a)) :
    p ∣ 2 * r - b ↔ p ∣ b ^ 2 + 4 * a := by
  have hsq : (2 * r - b) ^ 2 = 4 * (r ^ 2 - b * r - a) + (b ^ 2 + 4 * a) := by ring
  rw [← dvd_add_right (b := 4 * (r ^ 2 - b * r - a)) (c := b ^ 2 + 4 * a) (hr.mul_left 4), ← hsq]
  refine ⟨fun hp ↦ dvd_pow hp two_ne_zero, fun hp ↦ ?_⟩
  have hsf : Squarefree p := fun q hq ↦ by
    rw [← sq] at hq
    by_contra hu
    exact h q hu
      ⟨(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp (hq.trans hp), hq.trans hr⟩
  exact hsf.isRadical 2 _ hp

/-! ### Natural numbers and integers -/

/-- An integer is squarefree with no odd prime factor if and only if it is `1`, `-1`, `2`,
or `-2`. -/
theorem Int.squarefree_and_forall_odd_prime_not_dvd_iff (a : ℤ) :
    (Squarefree a ∧ ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ a) ↔
      a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by
  simp_rw [← Int.squarefree_natAbs, Int.natCast_dvd,
    Nat.squarefree_and_forall_odd_prime_not_dvd_iff, Int.natAbs_eq_iff]
  tauto

/-- A squarefree integer is an integer square if and only if it equals `1`. -/
@[simp]
theorem Squarefree.isSquare_int_iff_eq_one {n : ℤ} (hn : Squarefree n) : IsSquare n ↔ n = 1 :=
  ⟨fun hs ↦ Int.eq_of_squarefree_of_isSquare_mul hn squarefree_one (by simpa using hs),
    by rintro rfl; exact IsSquare.one⟩

-- Reduce directly before Rat.isSquare_intCast_iff removes the cast.
/-- A squarefree integer is a rational square if and only if it equals `1`. -/
@[simp high]
theorem Squarefree.isSquare_intCast_rat_iff_eq_one {n : ℤ} (hn : Squarefree n) :
    IsSquare ((n : ℤ) : ℚ) ↔ n = 1 :=
  Rat.isSquare_intCast_iff.trans hn.isSquare_int_iff_eq_one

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

/-- An even squarefree integer is congruent to two modulo four. -/
theorem emod_four_eq_two_of_squarefree {n : ℤ} (hn : Squarefree n) (h : 2 ∣ n) : n % 4 = 2 := by
  have := not_four_dvd_of_squarefree hn
  omega

/-- A squarefree integer not congruent to one modulo four is congruent to two or three. -/
theorem emod_four_eq_two_or_three_of_squarefree {n : ℤ} (hn : Squarefree n)
    (h : n % 4 ≠ 1) : n % 4 = 2 ∨ n % 4 = 3 := by
  have := not_four_dvd_of_squarefree hn
  omega

/-- For a squarefree integer `d ≢ 1 (mod 4)` and a non-unit integer `p`, no `r` has both
`p ∣ 2r` and `p² ∣ r² - d`: a prime factor of `|p|` must divide `2` or `r`. The former forces
`d ≡ r² (mod 4)`, and the latter contradicts squarefreeness. This is Dedekind's criterion for
`ℤ[√d]`. -/
theorem not_dvd_two_mul_and_sq_dvd_sq_sub_of_squarefree {p d : ℤ} (hp : ¬ IsUnit p)
    (hd : Squarefree d) (hd4 : d % 4 ≠ 1) (r : ℤ) :
    ¬ (p ∣ 2 * r ∧ p ^ 2 ∣ r ^ 2 - d) := by
  rintro ⟨h2r, hsq⟩
  -- Taking a prime factor of |p| also covers p = 0.
  obtain ⟨q, hq, hqp⟩ := Nat.exists_prime_and_dvd (Int.isUnit_iff_natAbs_eq.not.mp hp)
  have hqp' : (q : ℤ) ∣ p := Int.natCast_dvd.mpr hqp
  have hq' := Nat.prime_iff_prime_int.mp hq
  have hsq' := (pow_dvd_pow_of_dvd hqp' 2).trans hsq
  rcases hq'.dvd_or_dvd (hqp'.trans h2r) with h2 | hqr
  · obtain rfl : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast h2)
    norm_num at hsq'
    have hr2 := Int.sq_emod_four r
    have := not_four_dvd_of_squarefree hd
    omega
  · have hqd := dvd_sub (pow_dvd_pow_of_dvd hqr 2) hsq'
    rw [sub_sub_cancel, sq] at hqd
    exact hq'.not_isUnit (hd _ hqd)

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

/-- For any residue `r` not divisible by four, an integer lies in the rational square class of an
integer congruent to `r` modulo eight if and only if its squarefree part is congruent to `r` modulo
eight. The nonzero square factor excludes zero, which has no squarefree part. -/
theorem exists_eq_emod_eight_mul_sq_iff_exists_squarefree_emod_eight_mul_sq
    {n r : ℤ} (hr : ¬ (4 : ℤ) ∣ r) :
    (∃ (c : ℤ) (q : ℚ), c % 8 = r ∧ q ≠ 0 ∧ (n : ℚ) = c * q ^ 2) ↔
      ∃ s b : ℤ, Squarefree s ∧ b ≠ 0 ∧ n = s * b ^ 2 ∧ s % 8 = r := by
  constructor
  · rintro ⟨c, q, hc, hq, h⟩
    have hc4 : ¬ (4 : ℤ) ∣ c := by omega
    have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have hn : n ≠ 0 := Int.cast_ne_zero.mp (h.trans_ne (mul_ne_zero hc0 (pow_ne_zero 2 hq)))
    obtain ⟨b, s, hbs, hs⟩ := exists_sq_mul_squarefree n
    have hb := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul (hbs.trans_ne hn))
    refine ⟨s, b, hs, hb, by rw [← hbs, mul_comm], ?_⟩
    -- The two integers have the same signed squarefree part.
    obtain ⟨e, t, het, ht⟩ := exists_sq_mul_squarefree c
    have hct : c = t * e ^ 2 := by rw [← het, mul_comm]
    have hst : s = t := by
      refine Rat.sq_mul_squarefree_unique hs ht b (e * q) (by exact_mod_cast hb) ?_
      calc
        (b : ℚ) ^ 2 * s = n := by exact_mod_cast hbs
        _ = _ := by rw [h, hct]; push_cast; ring
    rw [hst]
    exact (emod_eight_eq_of_eq_mul_sq_of_not_four_dvd hct hc4).symm.trans hc
  · rintro ⟨s, b, -, hb, hn, hs⟩
    exact ⟨s, b, hs, by exact_mod_cast hb, by exact_mod_cast hn⟩

/-- If neither `n` nor `r` is divisible by four, `n % 8 = r` holds if and only if `n` lies in the
rational square class of an integer congruent to `r` modulo eight. -/
theorem emod_eight_eq_iff_exists_eq_mul_sq {n r : ℤ} (hn : ¬ (4 : ℤ) ∣ n)
    (hr : ¬ (4 : ℤ) ∣ r) :
    n % 8 = r ↔ ∃ (c : ℤ) (q : ℚ), c % 8 = r ∧ (n : ℚ) = c * q ^ 2 := by
  refine ⟨fun h ↦ ⟨n, 1, h, by simp⟩, ?_⟩
  rintro ⟨c, q, hc, h⟩
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hq := (pow_ne_zero_iff two_ne_zero).mp (right_ne_zero_of_mul (h.symm.trans_ne hn0))
  obtain ⟨s, b, -, -, hns, hs⟩ :=
    (exists_eq_emod_eight_mul_sq_iff_exists_squarefree_emod_eight_mul_sq hr).mp ⟨c, q, hc, hq, h⟩
  exact (emod_eight_eq_of_eq_mul_sq_of_not_four_dvd hns hn).trans hs

end TauCeti.Int
