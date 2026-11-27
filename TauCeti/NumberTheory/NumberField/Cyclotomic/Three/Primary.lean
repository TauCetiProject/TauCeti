/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.RingTheory.Norm.Congruence

/-!
# Primary elements of the Eisenstein integers

Let `K = ℚ(ζ₃)`, so that `𝓞 K = ℤ[ω]` for a primitive cube root of unity `ω`. An element `π` of
`𝓞 K` is *primary* if `π ≡ 2 (mod 3)`. This is the normalisation of the cubic residue symbol used
in the statement of cubic reciprocity: a prime of `ℤ[ω]` not above `3` has exactly one primary
associate, so the cubic symbol can be indexed by primary primes.

The predicate `TauCeti.IsPrimaryEisenstein` is stated in an arbitrary commutative ring, where it
already satisfies the closure property `IsPrimaryEisenstein.neg_mul`. Its content is for `ℤ[ω]`:

* `IsPrimitiveRoot.isPrimaryEisenstein_add_mul_iff`: `a + b ω` is primary if and only if
  `a ≡ 2` and `b ≡ 0` modulo `3`;
* `TauCeti.isPrimaryEisenstein_intCast_iff`: a rational integer is primary exactly when it is
  `2` modulo `3`, with versions `TauCeti.isPrimaryEisenstein_natCast_iff` and
  `TauCeti.isPrimaryEisenstein_ofNat_iff` for natural numbers and numerals;
* `IsPrimitiveRoot.existsUnique_isPrimaryEisenstein_unit_mul`: an element not divisible by
  `ω - 1` has exactly one primary multiple by a unit of `ℤ[ω]`;
* `Prime.existsUnique_associated_isPrimaryEisenstein`: a prime of `ℤ[ω]` of norm different
  from `3` has exactly one primary associate.
* `TauCeti.IsPrimaryEisenstein.absNorm_span_singleton_coprime_three`: a primary element
  generates an ideal whose norm is prime to `3`.

The normalisation `c ≡ 1 (mod 3)`, `TauCeti.IsPrimary`, used in the analytic theory of cubic and
sextic Gauss sums, is closed under products, which makes primary generators of ideals
multiplicative. An element satisfies it exactly when its negative satisfies the normalisation
above (`TauCeti.isPrimaryEisenstein_neg_iff`), and its content for `ℤ[ω]` is:

* `IsPrimitiveRoot.isPrimary_add_mul_iff`: `a + b ω` is primary if and only if `a ≡ 1` and
  `b ≡ 0` modulo `3`;
* `IsPrimitiveRoot.existsUnique_isPrimary_unit_mul`,
  `IsPrimitiveRoot.exists_isPrimary_unit_mul_iff`: an element has a primary multiple by a unit
  exactly when it is not divisible by `ω - 1`, and then exactly one;
* `TauCeti.isPrimary_unit_iff`: `1` is the only primary unit;
* `Ideal.existsUnique_isPrimary_span_singleton_eq`: every ideal prime to `3` has exactly one
  primary generator;
* `TauCeti.IsPrimary.absNorm_span_singleton_modEq_one`: a primary element generates an ideal of
  norm `1` modulo `3`, a case of `TauCeti.IsPrimary.norm`, which says that in any algebra the norm
  of a primary element is primary.

The uniqueness of the primary associate uses Mathlib's special case of Kummer's lemma,
`IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent`.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 9, §3.
* S. D. Adhikari, *The early reciprocity laws: from Gauss to Eisenstein*, §3.
* M. C. Relyea, *On finite fields and higher reciprocity*, Lemmas 3.12 and 3.16.
* Xu, *Reciprocity Laws*, Proposition 4.5.
* A. Dunn and M. Radziwiłł, *Bias in cubic Gauss sums: Patterson's conjecture*, Ann. of Math. 200
  (2024), (1.4), for the normalisation `c ≡ 1 (mod 3)`.
* OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane `Re(s) > 7/8`*, preprint of
  30 September 2026, §4.1.
-/

public section

open NumberField

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R] {x y w : R}

/-- An element of a commutative ring is *primary* if it is congruent to `2` modulo `3`. In the
Eisenstein integers `ℤ[ω]` this is the normalisation of primes used in cubic reciprocity. Units
such as `-1` are primary, so the predicate is used together with primality. -/
def IsPrimaryEisenstein (x : R) : Prop :=
  (3 : R) ∣ x - 2

/-- Unfolding `IsPrimaryEisenstein` as a divisibility. -/
theorem isPrimaryEisenstein_iff : IsPrimaryEisenstein x ↔ (3 : R) ∣ x - 2 :=
  Iff.rfl

/-- If `x` and `y` are primary, then so is `-(x * y)`. -/
theorem IsPrimaryEisenstein.neg_mul (hx : IsPrimaryEisenstein x) (hy : IsPrimaryEisenstein y) :
    IsPrimaryEisenstein (-(x * y)) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  exact ⟨-(3 * s * t + 2 * s + 2 * t + 2), by linear_combination (-y) * hs - (2 + 3 * s) * ht⟩

/-- If `y` and `w * y` are both primary, then `w ≡ 1 (mod 3)`: a primary element is invertible
modulo `3`, with inverse `2`. -/
theorem IsPrimaryEisenstein.three_dvd_sub_one_of_mul (hy : IsPrimaryEisenstein y)
    (hwy : IsPrimaryEisenstein (w * y)) : (3 : R) ∣ w - 1 := by
  obtain ⟨s, hs⟩ := hy
  obtain ⟨t, ht⟩ := hwy
  exact ⟨2 * t - 2 * s - (w - 1) * (1 + 2 * s), by linear_combination 2 * ht - 2 * w * hs⟩

/-- An element of a commutative ring is *primary* if it is congruent to `1` modulo `3`. In the
Eisenstein integers `ℤ[ω]` this is the normalisation `c ≡ 1 (mod 3)` of the analytic theory of
cubic Gauss sums. Unlike `IsPrimaryEisenstein` it is closed under products (`IsPrimary.mul`), so
the primary generators of the ideals prime to `3` form a monoid. Its translation to
`IsPrimaryEisenstein` is `TauCeti.isPrimaryEisenstein_neg_iff`. -/
def IsPrimary (x : R) : Prop :=
  (3 : R) ∣ x - 1

/-- Unfolding `IsPrimary` as a divisibility. -/
theorem isPrimary_iff : IsPrimary x ↔ (3 : R) ∣ x - 1 :=
  Iff.rfl

/-- `x` is primary exactly when `-x` is primary in the sense of `IsPrimaryEisenstein`. -/
@[simp]
theorem isPrimaryEisenstein_neg_iff : IsPrimaryEisenstein (-x) ↔ IsPrimary x := by
  rw [isPrimaryEisenstein_iff, isPrimary_iff, show -x - 2 = -(x - 1 + 3) by ring, dvd_neg,
    dvd_add_left (dvd_refl 3)]

/-- `-x` is primary exactly when `x` is primary in the sense of `IsPrimaryEisenstein`. -/
@[simp]
theorem isPrimary_neg_iff : IsPrimary (-x) ↔ IsPrimaryEisenstein x := by
  rw [← isPrimaryEisenstein_neg_iff, neg_neg]

/-- The unit `1` is primary. -/
@[simp]
theorem isPrimary_one : IsPrimary (1 : R) :=
  ⟨0, by ring⟩

/-- A product of primary elements is primary. -/
theorem IsPrimary.mul (hx : IsPrimary x) (hy : IsPrimary y) : IsPrimary (x * y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  exact ⟨3 * s * t + s + t, by linear_combination y * hs + (1 + 3 * s) * ht⟩

/-- Multiplying by a primary element neither creates nor destroys primarity: if `x` is primary,
then `x * y` is primary exactly when `y` is. -/
theorem IsPrimary.mul_left_iff (hx : IsPrimary x) : IsPrimary (x * y) ↔ IsPrimary y := by
  rw [isPrimary_iff, isPrimary_iff, show x * y - 1 = y - 1 + (x - 1) * y by ring,
    dvd_add_left (dvd_mul_of_dvd_left hx y)]

/-- A power of a primary element is primary. -/
theorem IsPrimary.pow (hx : IsPrimary x) (n : ℕ) : IsPrimary (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- A finite product of primary elements is primary. -/
theorem IsPrimary.prod {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, IsPrimary (f i)) :
    IsPrimary (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsPrimary (fun _ _ ↦ IsPrimary.mul) isPrimary_one h

/-- The norm of a primary element is primary: `x ≡ 1 (mod 3)` in an `R`-algebra `S` gives
`N(x) ≡ 1 (mod 3)` in `R`. -/
theorem IsPrimary.norm {S : Type*} [CommRing S] [Algebra R S] {x : S} (hx : IsPrimary x) :
    IsPrimary (Algebra.norm R x) := by
  have h := Algebra.norm_sub_norm_mem_of_sub_mem_map (I := Ideal.span {(3 : R)}) (a := x)
    (b := (1 : S))
    (by rw [Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.mem_span_singleton]; exact hx)
  rwa [map_one, Ideal.mem_span_singleton] at h

/-- A ring homomorphism maps primary elements to primary elements. -/
theorem IsPrimary.map {S : Type*} [CommRing S] (f : R →+* S) (hx : IsPrimary x) :
    IsPrimary (f x) := by
  have h := map_dvd f hx
  rwa [map_sub, map_one, map_ofNat] at h

end CommRing

/-- In the ring of integers of a number field, a rational integer is primary exactly when it is
congruent to `2` modulo `3`. -/
@[simp]
theorem isPrimaryEisenstein_intCast_iff {K : Type*} [Field K] [NumberField K] {a : ℤ} :
    IsPrimaryEisenstein (a : 𝓞 K) ↔ a ≡ 2 [ZMOD 3] := by
  rw [isPrimaryEisenstein_iff, Int.modEq_comm, Int.modEq_iff_dvd]
  exact_mod_cast NumberField.RingOfIntegers.intCast_dvd_intCast (K := K) (m := 3) (n := a - 2)

/-- In the ring of integers of a number field, a natural number is primary exactly when it is
congruent to `2` modulo `3`. -/
@[simp]
theorem isPrimaryEisenstein_natCast_iff {K : Type*} [Field K] [NumberField K] {n : ℕ} :
    IsPrimaryEisenstein (n : 𝓞 K) ↔ n ≡ 2 [MOD 3] := by
  rw [← Int.cast_natCast, isPrimaryEisenstein_intCast_iff]
  exact Int.natCast_modEq_iff

/-- In the ring of integers of a number field, a numeral is primary exactly when it is congruent
to `2` modulo `3`. -/
@[simp]
theorem isPrimaryEisenstein_ofNat_iff {K : Type*} [Field K] [NumberField K] {n : ℕ}
    [n.AtLeastTwo] : IsPrimaryEisenstein (ofNat(n) : 𝓞 K) ↔ ofNat(n) ≡ 2 [MOD 3] :=
  isPrimaryEisenstein_natCast_iff

/-- In the ring of integers of a number field, a rational integer is primary exactly when it is
congruent to `1` modulo `3`. -/
@[simp]
theorem isPrimary_intCast_iff {K : Type*} [Field K] [NumberField K] {a : ℤ} :
    IsPrimary (a : 𝓞 K) ↔ a ≡ 1 [ZMOD 3] := by
  rw [isPrimary_iff, Int.modEq_comm, Int.modEq_iff_dvd]
  exact_mod_cast NumberField.RingOfIntegers.intCast_dvd_intCast (K := K) (m := 3) (n := a - 1)

/-- In the ring of integers of a number field, a natural number is primary exactly when it is
congruent to `1` modulo `3`. -/
@[simp]
theorem isPrimary_natCast_iff {K : Type*} [Field K] [NumberField K] {n : ℕ} :
    IsPrimary (n : 𝓞 K) ↔ n ≡ 1 [MOD 3] := by
  rw [← Int.cast_natCast, isPrimary_intCast_iff]
  exact Int.natCast_modEq_iff

/-- In the ring of integers of a number field, a numeral is primary exactly when it is congruent
to `1` modulo `3`. -/
@[simp]
theorem isPrimary_ofNat_iff {K : Type*} [Field K] [NumberField K] {n : ℕ} [n.AtLeastTwo] :
    IsPrimary (ofNat(n) : 𝓞 K) ↔ ofNat(n) ≡ 1 [MOD 3] :=
  isPrimary_natCast_iff

/-- In the ring of integers of a number field, a primary element is nonzero. -/
theorem IsPrimary.ne_zero {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} (hx : IsPrimary x) :
    x ≠ 0 := by
  rintro rfl
  exact absurd ((isPrimary_intCast_iff (a := 0)).mp (by simpa using hx)) (by decide)

end TauCeti

namespace IsPrimitiveRoot

open TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {ζ : K}
  (hζ : IsPrimitiveRoot ζ 3)

/-- **The coordinate criterion for primary Eisenstein integers.** For integers `a` and `b`, the
element `a + b ζ` of `𝓞 K = ℤ[ζ]` is primary if and only if `a ≡ 2` and `b ≡ 0` modulo `3`. -/
@[simp]
theorem isPrimaryEisenstein_add_mul_iff {a b : ℤ} :
    IsPrimaryEisenstein ((a : 𝓞 K) + b * hζ.toInteger) ↔ a ≡ 2 [ZMOD 3] ∧ b ≡ 0 [ZMOD 3] := by
  have h : (a : 𝓞 K) + b * hζ.toInteger - 2 = ((a - 2 : ℤ) : 𝓞 K) + b * hζ.toInteger := by
    push_cast; ring
  rw [isPrimaryEisenstein_iff, h, ← Int.cast_ofNat,
    hζ.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide), Int.modEq_comm,
    Int.modEq_iff_dvd, Int.modEq_zero_iff_dvd]

/-- Every element of `𝓞 K` not divisible by `ζ - 1` has a primary multiple by a unit. See Xu,
*Reciprocity Laws*, Proposition 4.5. -/
theorem exists_isPrimaryEisenstein_unit_mul {x : 𝓞 K} (hx : ¬ hζ.toInteger - 1 ∣ x) :
    ∃ u : (𝓞 K)ˣ, IsPrimaryEisenstein ((u : 𝓞 K) * x) := by
  -- The six-associate case analysis of Xu, Proposition 4.5.
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  set ω := hζ.toInteger
  have hab : ¬ (3 : ℤ) ∣ a + b := by
    rintro ⟨c, hc⟩
    apply hx
    have h3 : ω - 1 ∣ ((3 : ℤ) : 𝓞 K) := by exact_mod_cast hζ.toInteger_sub_one_dvd_prime'
    have hx : (a : 𝓞 K) + b * ω = ((3 : ℤ) : 𝓞 K) * c + b * (ω - 1) := by
      have hc' : (a : 𝓞 K) + b = 3 * c := by exact_mod_cast hc
      push_cast
      linear_combination hc'
    rw [hx]
    exact dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_left _ _)
  let η : (𝓞 K)ˣ := (hζ.toInteger_isPrimitiveRoot.isUnit (by decide)).unit
  have hη : (η : 𝓞 K) = ω := IsCyclotomicExtension.Rat.Three.coe_eta hζ
  have h2 : ω ^ 2 = -ω - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  have h3 : ω ^ 3 = 1 := hζ.toInteger_cube_eq_one
  -- A unit `u` with `u * (a + b ω) = a' + b' ω` and `a' ≡ 2`, `b' ≡ 0` modulo `3` works.
  have key (u : (𝓞 K)ˣ) (a' b' : ℤ) (h : (u : 𝓞 K) * (a + b * ω) = a' + b' * ω)
      (ha' : a' % 3 = 2) (hb' : b' % 3 = 0) :
      ∃ u : (𝓞 K)ˣ, IsPrimaryEisenstein ((u : 𝓞 K) * (a + b * ω)) :=
    ⟨u, by rw [h, hζ.isPrimaryEisenstein_add_mul_iff]; exact ⟨ha', hb'⟩⟩
  have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha3 with ha3 | ha3 | ha3 <;> rcases hb3 with hb3 | hb3 | hb3
  · omega
  · exact key (-η ^ 2) (a - b) a (by push_cast [hη]; linear_combination (-a) * h2 - b * h3)
      (by omega) (by omega)
  · exact key (η ^ 2) (b - a) (-a) (by push_cast [hη]; linear_combination a * h2 + b * h3)
      (by omega) (by omega)
  · exact key (-1) (-a) (-b) (by push_cast; ring) (by omega) (by omega)
  · exact key η (-b) (a - b) (by push_cast [hη]; linear_combination b * h2) (by omega) (by omega)
  · omega
  · exact key 1 a b (by push_cast; ring) (by omega) (by omega)
  · omega
  · exact key (-η) b (b - a) (by push_cast [hη]; linear_combination (-b) * h2)
      (by omega) (by omega)

/-- **Primary associates in `ℤ[ω]`.** Every element of `𝓞 K` not divisible by `ζ - 1` has exactly
one primary multiple by a unit. -/
theorem existsUnique_isPrimaryEisenstein_unit_mul {x : 𝓞 K} (hx : ¬ hζ.toInteger - 1 ∣ x) :
    ∃! u : (𝓞 K)ˣ, IsPrimaryEisenstein ((u : 𝓞 K) * x) := by
  obtain ⟨u, hu⟩ := hζ.exists_isPrimaryEisenstein_unit_mul hx
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  have hdvd : (3 : 𝓞 K) ∣ ((v * u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) - 1 :=
    hu.three_dvd_sub_one_of_mul (by simpa [← mul_assoc] using hv)
  -- `(ζ - 1) ^ 2 ∣ 3`, so `v * u⁻¹` is congruent to `1` modulo `(ζ - 1) ^ 2`.
  rcases IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent hζ (v * u⁻¹)
      ⟨1, by simpa using hζ.toInteger_sub_one_sq_dvd_three.trans hdvd⟩ with h | h
  · exact mul_inv_eq_one.mp h
  · have h0 : IsPrimaryEisenstein ((0 : ℤ) : 𝓞 K) := by
      rw [isPrimaryEisenstein_iff]
      convert hdvd using 1
      rw [h]
      push_cast
      ring
    exact absurd ((isPrimaryEisenstein_intCast_iff (a := 0)).mp h0) (by decide)

/-- **The coordinate criterion for primary elements.** For integers `a` and `b`, the element
`a + b ζ` of `𝓞 K = ℤ[ζ]` is primary (`≡ 1 (mod 3)`) if and only if `a ≡ 1` and `b ≡ 0`
modulo `3`. -/
@[simp]
theorem isPrimary_add_mul_iff {a b : ℤ} :
    IsPrimary ((a : 𝓞 K) + b * hζ.toInteger) ↔ a ≡ 1 [ZMOD 3] ∧ b ≡ 0 [ZMOD 3] := by
  have h : (a : 𝓞 K) + b * hζ.toInteger - 1 = ((a - 1 : ℤ) : 𝓞 K) + b * hζ.toInteger := by
    push_cast; ring
  rw [isPrimary_iff, h, ← Int.cast_ofNat,
    hζ.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide), Int.modEq_comm,
    Int.modEq_iff_dvd, Int.modEq_zero_iff_dvd]

/-- A primary element of `𝓞 K` is not divisible by `ζ - 1`, the prime above `3`. -/
theorem not_toInteger_sub_one_dvd_of_isPrimary {x : 𝓞 K} (hx : IsPrimary x) :
    ¬ hζ.toInteger - 1 ∣ x := fun hdvd ↦ by
  have h3 : hζ.toInteger - 1 ∣ (3 : 𝓞 K) := by exact_mod_cast hζ.toInteger_sub_one_dvd_prime'
  have h1 : hζ.toInteger - 1 ∣ (1 : 𝓞 K) := by
    simpa using dvd_sub hdvd (h3.trans hx)
  exact hζ.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_one h1)

/-- **Primary unit multiples in `ℤ[ω]`.** Every element of `𝓞 K` not divisible by `ζ - 1` has
exactly one primary multiple by a unit. -/
theorem existsUnique_isPrimary_unit_mul {x : 𝓞 K} (hx : ¬ hζ.toInteger - 1 ∣ x) :
    ∃! u : (𝓞 K)ˣ, IsPrimary ((u : 𝓞 K) * x) := by
  obtain ⟨u, hu, huniq⟩ := hζ.existsUnique_isPrimaryEisenstein_unit_mul hx
  refine ⟨-u, by simpa using hu, fun v hv ↦ ?_⟩
  rw [← neg_neg v, huniq (-v) (by simpa using hv)]

/-- An element of `𝓞 K` has a primary multiple by a unit exactly when it is not divisible by
`ζ - 1`. -/
theorem exists_isPrimary_unit_mul_iff {x : 𝓞 K} :
    (∃ u : (𝓞 K)ˣ, IsPrimary ((u : 𝓞 K) * x)) ↔ ¬ hζ.toInteger - 1 ∣ x :=
  ⟨fun ⟨_, hu⟩ hdvd ↦ hζ.not_toInteger_sub_one_dvd_of_isPrimary hu (dvd_mul_of_dvd_right hdvd _),
    fun hx ↦ (hζ.existsUnique_isPrimary_unit_mul hx).exists⟩

end IsPrimitiveRoot

namespace Prime

open TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- **Primary associates of Eisenstein primes.** A prime of `𝓞 K = ℤ[ω]` whose norm is not `3`
has exactly one primary associate. -/
theorem existsUnique_associated_isPrimaryEisenstein {π : 𝓞 K} (hπ : Prime π)
    (hN : Algebra.norm ℤ π ≠ 3) : ∃! ρ : 𝓞 K, Associated π ρ ∧ IsPrimaryEisenstein ρ := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hx : ¬ hζ.toInteger - 1 ∣ π := by
    rintro ⟨c, hc⟩
    have hc' : IsUnit c := (hπ.irreducible.isUnit_or_isUnit hc).resolve_left
      hζ.zeta_sub_one_prime'.not_isUnit
    apply hN
    rw [hc, map_mul, hζ.norm_toInteger_sub_one_of_prime_ne_two' (by decide),
      ← hc'.unit_spec, hc'.unit.norm_eq_one_of_isCyclotomicExtension_three]
    norm_num
  obtain ⟨u, hu, huniq⟩ := hζ.existsUnique_isPrimaryEisenstein_unit_mul hx
  refine ⟨u * π, ⟨⟨u, mul_comm _ _⟩, hu⟩, ?_⟩
  rintro ρ ⟨⟨v, rfl⟩, hρ⟩
  rw [mul_comm, huniq v (by simpa only [mul_comm π] using hρ)]

end Prime

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

omit [IsCyclotomicExtension {3} ℚ K] in
/-- A primary element `x` of the ring of integers of a number field generates an ideal whose norm
is prime to `3`, in every number field `K`. (When `K = ℚ(ω)`, so `𝓞 K = ℤ[ω]`, writing
`x = a + b ω` with `a ≡ 2` and `b ≡ 0` modulo `3` shows directly that the norm `a ^ 2 - a b + b ^ 2`
is `1` modulo `3`.) -/
theorem IsPrimaryEisenstein.absNorm_span_singleton_coprime_three {x : 𝓞 K}
    (hx : IsPrimaryEisenstein x) : (Ideal.absNorm (Ideal.span {x})).Coprime 3 := by
  -- A maximal ideal over `3` containing `x` would contain `x`, `3` and hence `x - 3 y = 2`
  -- (where `x = 2 + 3 y`), so `1 = 3 - 2`.
  refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun h3 => ?_).symm
  obtain ⟨P, hPmax, hunder, hPdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' Nat.prime_three _ h3
  have hxP : x ∈ P := (Ideal.span_singleton_le_iff_mem P).mp (Ideal.le_of_dvd hPdvd)
  have h3P : (3 : 𝓞 K) ∈ P := by
    have h : ((3 : ℕ) : ℤ) ∈ Ideal.span {((3 : ℕ) : ℤ)} := Ideal.mem_span_singleton_self _
    rw [← hunder, Ideal.under, Ideal.mem_comap] at h
    simpa using h
  obtain ⟨y, hy⟩ := hx
  have h2P : (2 : 𝓞 K) ∈ P := by
    have h2 : (2 : 𝓞 K) = x - 3 * y := by linear_combination -hy
    rw [h2]
    exact P.sub_mem hxP (P.mul_mem_right y h3P)
  refine hPmax.ne_top ((Ideal.eq_top_iff_one P).mpr ?_)
  have h1 : (1 : 𝓞 K) = 3 - 2 := by norm_num
  rw [h1]
  exact P.sub_mem h3P h2P

/-- The only primary unit of `𝓞 K = ℤ[ω]` is `1`: the six units are pairwise incongruent
modulo `3`. -/
@[simp]
theorem isPrimary_unit_iff {u : (𝓞 K)ˣ} : IsPrimary (u : 𝓞 K) ↔ u = 1 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have h1 : ¬ hζ.toInteger - 1 ∣ (1 : 𝓞 K) :=
    hζ.not_toInteger_sub_one_dvd_of_isPrimary isPrimary_one
  exact (hζ.existsUnique_isPrimary_unit_mul h1).unique (by simpa using hu) (by simp)

/-- The absolute norm of the ideal generated by a primary element of `𝓞 K = ℤ[ω]` is congruent to
`1` modulo `3`. -/
theorem IsPrimary.absNorm_span_singleton_modEq_one {x : 𝓞 K} (hx : IsPrimary x) :
    Ideal.absNorm (Ideal.span {x}) ≡ 1 [MOD 3] := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hnonneg : 0 ≤ Algebra.norm ℤ x := by
    obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
    rw [hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
    nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
  rw [← Int.natCast_modEq_iff, Ideal.absNorm_span_singleton, Int.natCast_natAbs,
    abs_of_nonneg hnonneg, Int.modEq_comm, Int.modEq_iff_dvd]
  exact hx.norm (R := ℤ)

end TauCeti

namespace Ideal

open TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- **Primary generators.** Every ideal of `𝓞 K = ℤ[ω]` prime to `3` has exactly one primary
generator. -/
theorem existsUnique_isPrimary_span_singleton_eq (I : Ideal (𝓞 K))
    (hI : IsCoprime I (span {(3 : 𝓞 K)})) : ∃! c : 𝓞 K, TauCeti.IsPrimary c ∧ span {c} = I := by
  have := IsCyclotomicExtension.Rat.three_pid K
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨x, rfl⟩ : ∃ x, I = span {x} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
  -- `ζ - 1` divides `3`, so it cannot divide a generator of an ideal prime to `3`.
  have hx : ¬ hζ.toInteger - 1 ∣ x := fun hdvd ↦ by
    have h3 : hζ.toInteger - 1 ∣ (3 : 𝓞 K) := by
      exact_mod_cast hζ.toInteger_sub_one_dvd_prime'
    rw [isCoprime_iff_sup_eq, eq_top_iff] at hI
    refine hζ.zeta_sub_one_prime'.not_isUnit (span_singleton_eq_top.mp (eq_top_iff.mpr ?_))
    exact hI.trans (sup_le (span_singleton_le_span_singleton.mpr hdvd)
      (span_singleton_le_span_singleton.mpr h3))
  obtain ⟨u, hu, huniq⟩ := hζ.existsUnique_isPrimary_unit_mul hx
  refine ⟨u * x, ⟨hu, span_singleton_mul_left_unit u.isUnit x⟩, ?_⟩
  rintro c ⟨hc, hcx⟩
  obtain ⟨v, rfl⟩ := (span_singleton_eq_span_singleton.mp hcx).symm
  rw [mul_comm, huniq v (by rwa [mul_comm] at hc)]

end Ideal

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

section Examples

variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
include hζ

/- `-1 - 3ω`, of norm `7`, is primary, while `3 + ω` (whose conjugate is `2 - ω` and whose primary
associate is `2 + 3ω = -ω²(3 + ω)`) and the element `2 + ω` are not; `1 - ω`, the prime above
`3`, is not primary. -/
example : IsPrimaryEisenstein (((-1 : ℤ) : 𝓞 K) + (-3 : ℤ) * hζ.toInteger) := by
  rw [hζ.isPrimaryEisenstein_add_mul_iff]; decide

example : ¬ IsPrimaryEisenstein (((3 : ℤ) : 𝓞 K) + (1 : ℤ) * hζ.toInteger) := by
  rw [hζ.isPrimaryEisenstein_add_mul_iff]; decide

example : ¬ IsPrimaryEisenstein (((2 : ℤ) : 𝓞 K) + (1 : ℤ) * hζ.toInteger) := by
  rw [hζ.isPrimaryEisenstein_add_mul_iff]; decide

example : ¬ IsPrimaryEisenstein (((1 : ℤ) : 𝓞 K) + (-1 : ℤ) * hζ.toInteger) := by
  rw [hζ.isPrimaryEisenstein_add_mul_iff]; decide

/- In the other normalisation, `1 + 3ω` (of norm `7`) is primary, while its associate `-1 - 3ω`,
which satisfies `IsPrimaryEisenstein`, is not. -/
example : IsPrimary (((1 : ℤ) : 𝓞 K) + (3 : ℤ) * hζ.toInteger) := by
  rw [hζ.isPrimary_add_mul_iff]; decide

example : ¬ IsPrimary (((-1 : ℤ) : 𝓞 K) + (-3 : ℤ) * hζ.toInteger) := by
  rw [hζ.isPrimary_add_mul_iff]; decide

/- `1 + 2ω = -ω (ω - 1)` generates the prime above `3`, so no unit multiple of it is primary: the
hypothesis of `IsPrimitiveRoot.existsUnique_isPrimary_unit_mul` cannot be dropped. -/
example (u : (𝓞 K)ˣ) : ¬ IsPrimary ((u : 𝓞 K) * (1 + 2 * hζ.toInteger)) := by
  have h2 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  rw [IsCyclotomicExtension.Rat.Three.coe_eta hζ] at h2
  exact fun h ↦ hζ.exists_isPrimary_unit_mul_iff.mp ⟨u, h⟩ ⟨-hζ.toInteger, by linear_combination h2⟩

end Examples

/- The rational integer `2` is primary, while `1` and `3` are not. -/
example : IsPrimaryEisenstein (2 : 𝓞 K) := by simp [Nat.ModEq]

example : ¬ IsPrimaryEisenstein ((1 : ℤ) : 𝓞 K) :=
  fun h ↦ absurd ((isPrimaryEisenstein_intCast_iff (a := 1)).mp h) (by decide)

example : ¬ IsPrimaryEisenstein (3 : 𝓞 K) := by simp [Nat.ModEq]

/- A natural number `q ≡ 2 (mod 3)`, such as a rational prime of this form, is primary. -/
example {q : ℕ} (hq : q % 3 = 2) : IsPrimaryEisenstein (q : 𝓞 K) := by simpa [Nat.ModEq] using hq

/- `-2`, the inert prime above `2`, is primary in the normalisation `IsPrimary`, while `-1` is not,
although `-1` satisfies `IsPrimaryEisenstein`: that normalisation is not closed under products,
since `(-1) * (-1) = 1` does not satisfy it. -/
example : IsPrimary (-2 : 𝓞 K) := by simp [Nat.ModEq]

example : ¬ IsPrimary ((-1 : ℤ) : 𝓞 K) := by rw [isPrimary_intCast_iff]; decide

example : IsPrimaryEisenstein ((-1 : ℤ) : 𝓞 K) := by rw [isPrimaryEisenstein_intCast_iff]; decide

end TauCeti
