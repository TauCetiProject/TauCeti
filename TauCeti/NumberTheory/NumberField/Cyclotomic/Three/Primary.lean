/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Primary elements of the Eisenstein integers

Let `K = ℚ(ζ₃)`, so that `𝓞 K = ℤ[ω]` for a primitive cube root of unity `ω`. Two normalisations
of elements of `𝓞 K` prime to `3` are in use, and this file names each by its predicate:

* `TauCeti.IsPrimaryEisenstein`, `π ≡ 2 (mod 3)`, the normalisation of the cubic residue symbol
  in the statement of cubic reciprocity. In this file (and in `CubicReciprocity`) *primary* means
  this normalisation: a prime of `ℤ[ω]` not above `3` has exactly one primary associate, so the
  cubic symbol can be indexed by primary primes;
* `TauCeti.IsOneModThree`, `c ≡ 1 (mod 3)`, the normalisation of the analytic theory of cubic and
  sextic Gauss sums, called *primary* by Dunn and Radziwiłł.

The predicate `TauCeti.IsPrimaryEisenstein` is stated in an arbitrary commutative ring, where it
already satisfies the closure property `IsPrimaryEisenstein.neg_mul`. Its content is for `ℤ[ω]`:

* `IsPrimitiveRoot.isPrimaryEisenstein_add_mul_iff`: `a + b ω` is primary if and only if
  `a ≡ 2` and `b ≡ 0` modulo `3`;
* `IsPrimitiveRoot.isCoprime_of_isPrimaryEisenstein_of_prime`: a primary prime with nonzero
  second coordinate has coprime coordinates;
* `TauCeti.isPrimaryEisenstein_intCast_iff`: a rational integer is primary exactly when it is
  `2` modulo `3`, with versions `TauCeti.isPrimaryEisenstein_natCast_iff` and
  `TauCeti.isPrimaryEisenstein_ofNat_iff` for natural numbers and numerals;
* `IsPrimitiveRoot.existsUnique_isPrimaryEisenstein_unit_mul`: an element not divisible by
  `ω - 1` has exactly one primary multiple by a unit of `ℤ[ω]`;
* `Prime.existsUnique_associated_isPrimaryEisenstein`: a prime of `ℤ[ω]` of norm different
  from `3` has exactly one primary associate.
* `TauCeti.IsPrimaryEisenstein.absNorm_span_singleton_coprime_three`: a primary element
  generates an ideal whose norm is prime to `3`.

The normalisation `c ≡ 1 (mod 3)`, `TauCeti.IsOneModThree`, is closed under products, which makes
generators `≡ 1 (mod 3)` of ideals multiplicative; `TauCeti.oneModThreeSubmonoid` packages these
elements as a submonoid. An element satisfies it exactly when its
negative is primary (`TauCeti.isPrimaryEisenstein_neg_iff`), and its content for `ℤ[ω]` is:

* `IsPrimitiveRoot.isOneModThree_add_mul_iff`: `a + b ω ≡ 1 (mod 3)` if and only if `a ≡ 1` and
  `b ≡ 0` modulo `3`;
* `IsPrimitiveRoot.isOneModThree_iff_exists_mod_nine`: the expansion of such elements modulo nine
  in powers of `λ = 1 + 2ω`;
* `IsPrimitiveRoot.existsUnique_isOneModThree_unit_mul`,
  `IsPrimitiveRoot.exists_isOneModThree_unit_mul_iff`: an element has a unit multiple
  `≡ 1 (mod 3)` exactly when it is not divisible by `ω - 1`, and then exactly one;
* `TauCeti.isOneModThree_unit_iff`: `1` is the only unit `≡ 1 (mod 3)`;
* `TauCeti.IsOneModThree.induction_on_prime`: every element `≡ 1 (mod 3)` is a product of primes
  `≡ 1 (mod 3)`, stated as an induction principle;
* `Ideal.existsUnique_isOneModThree_span_singleton_eq`: every ideal prime to `3` has exactly one
  generator `≡ 1 (mod 3)`;
* `TauCeti.IsOneModThree.absNorm_span_singleton_modEq_one`: an element `≡ 1 (mod 3)` generates an
  ideal of norm `1` modulo `3`, a case of `TauCeti.IsOneModThree.norm`, which says that in any
  algebra the norm of an element `≡ 1 (mod 3)` is `≡ 1 (mod 3)`;
* `TauCeti.IsOneModThree.exists_intCast_eq_add_apply`: for a map `σ` squaring the cube roots of
  unity, such as complex conjugation, the trace `x + σ x` of an element `≡ 1 (mod 3)` is a
  rational integer prime to `3`.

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

/-- An element of a commutative ring is *one modulo three* if it is congruent to `1` modulo `3`.
In the Eisenstein integers `ℤ[ω]` this is the normalisation `c ≡ 1 (mod 3)` of the analytic theory
of cubic Gauss sums, where such elements are called primary. Unlike `IsPrimaryEisenstein` it is
closed under products (`IsOneModThree.mul`), so the generators `≡ 1 (mod 3)` of the ideals prime
to `3` form a monoid. Its translation to `IsPrimaryEisenstein` is
`TauCeti.isPrimaryEisenstein_neg_iff`. -/
def IsOneModThree (x : R) : Prop :=
  (3 : R) ∣ x - 1

/-- Unfolding `IsOneModThree` as a divisibility. -/
theorem isOneModThree_iff : IsOneModThree x ↔ (3 : R) ∣ x - 1 :=
  Iff.rfl

/-- `x ≡ 1 (mod 3)` exactly when `-x` is primary (`-x ≡ 2 (mod 3)`). -/
@[simp]
theorem isPrimaryEisenstein_neg_iff : IsPrimaryEisenstein (-x) ↔ IsOneModThree x := by
  rw [isPrimaryEisenstein_iff, isOneModThree_iff, show -x - 2 = -(x - 1 + 3) by ring, dvd_neg,
    dvd_add_left (dvd_refl 3)]

/-- `-x ≡ 1 (mod 3)` exactly when `x` is primary (`x ≡ 2 (mod 3)`). -/
@[simp]
theorem isOneModThree_neg_iff : IsOneModThree (-x) ↔ IsPrimaryEisenstein x := by
  rw [← isPrimaryEisenstein_neg_iff, neg_neg]

/-- The unit `1` is one modulo three. -/
@[simp]
theorem isOneModThree_one : IsOneModThree (1 : R) :=
  ⟨0, by ring⟩

/-- A product of elements `≡ 1 (mod 3)` is `≡ 1 (mod 3)`. -/
theorem IsOneModThree.mul (hx : IsOneModThree x) (hy : IsOneModThree y) :
    IsOneModThree (x * y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  exact ⟨3 * s * t + s + t, by linear_combination y * hs + (1 + 3 * s) * ht⟩

/-- If `x ≡ 1 (mod 3)`, then `x * y ≡ 1 (mod 3)` exactly when `y ≡ 1 (mod 3)`. -/
theorem IsOneModThree.mul_left_iff (hx : IsOneModThree x) :
    IsOneModThree (x * y) ↔ IsOneModThree y := by
  rw [isOneModThree_iff, isOneModThree_iff, show x * y - 1 = y - 1 + (x - 1) * y by ring,
    dvd_add_left (dvd_mul_of_dvd_left hx y)]

/-- A power of an element `≡ 1 (mod 3)` is `≡ 1 (mod 3)`. -/
theorem IsOneModThree.pow (hx : IsOneModThree x) (n : ℕ) : IsOneModThree (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- A finite product of elements `≡ 1 (mod 3)` is `≡ 1 (mod 3)`. -/
theorem IsOneModThree.prod {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, IsOneModThree (f i)) : IsOneModThree (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsOneModThree (fun _ _ ↦ IsOneModThree.mul) isOneModThree_one h

variable (R) in
/-- The submonoid of elements `≡ 1 (mod 3)`. In `ℤ[ω]` these are the elements called primary in
the analytic theory of cubic Gauss sums, the domain of the characters built on them later. -/
def oneModThreeSubmonoid : Submonoid R where
  carrier := {x | IsOneModThree x}
  mul_mem' := IsOneModThree.mul
  one_mem' := isOneModThree_one

/-- Membership in `oneModThreeSubmonoid` is `IsOneModThree`. -/
@[simp]
theorem mem_oneModThreeSubmonoid : x ∈ oneModThreeSubmonoid R ↔ IsOneModThree x :=
  Iff.rfl

/-- The norm of an element `≡ 1 (mod 3)` is `≡ 1 (mod 3)`: `x ≡ 1 (mod 3)` in an `R`-algebra `S`
gives `N(x) ≡ 1 (mod 3)` in `R`. -/
theorem IsOneModThree.norm {S : Type*} [CommRing S] [Algebra R S] {x : S} (hx : IsOneModThree x) :
    IsOneModThree (Algebra.norm R x) := by
  have h := Algebra.norm_sub_norm_mem_of_sub_mem_map (I := Ideal.span {(3 : R)}) (a := x)
    (b := (1 : S))
    (by rw [Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.mem_span_singleton]; exact hx)
  rwa [map_one, Ideal.mem_span_singleton] at h

/-- A ring homomorphism maps elements `≡ 1 (mod 3)` to elements `≡ 1 (mod 3)`. -/
theorem IsOneModThree.map {S : Type*} [CommRing S] (f : R →+* S) (hx : IsOneModThree x) :
    IsOneModThree (f x) := by
  have h := map_dvd f hx
  rwa [map_sub, map_one, map_ofNat] at h

end CommRing

/-- In the ring of integers of a number field, a rational integer is primary exactly when it is
congruent to `2` modulo `3`. -/
@[simp]
theorem isPrimaryEisenstein_intCast_iff {K : Type*} [Field K] [NumberField K] {a : ℤ} :
    IsPrimaryEisenstein (a : 𝓞 K) ↔ a ≡ 2 [ZMOD 3] := by
  rw [isPrimaryEisenstein_iff, Int.modEq_comm, Int.modEq_iff_dvd]
  exact_mod_cast Int.cast_dvd_cast_iff (S := 𝓞 K) (a := 3) (b := a - 2)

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

/-- In the ring of integers of a number field, a rational integer is `≡ 1 (mod 3)` exactly when it
is so in `ℤ`. -/
@[simp]
theorem isOneModThree_intCast_iff {K : Type*} [Field K] [NumberField K] {a : ℤ} :
    IsOneModThree (a : 𝓞 K) ↔ a ≡ 1 [ZMOD 3] := by
  rw [isOneModThree_iff, Int.modEq_comm, Int.modEq_iff_dvd]
  exact_mod_cast Int.cast_dvd_cast_iff (S := 𝓞 K) (a := 3) (b := a - 1)

/-- In the ring of integers of a number field, a natural number is `≡ 1 (mod 3)` exactly when it is
so in `ℕ`. -/
@[simp]
theorem isOneModThree_natCast_iff {K : Type*} [Field K] [NumberField K] {n : ℕ} :
    IsOneModThree (n : 𝓞 K) ↔ n ≡ 1 [MOD 3] := by
  rw [← Int.cast_natCast, isOneModThree_intCast_iff]
  exact Int.natCast_modEq_iff

/-- In the ring of integers of a number field, a numeral is `≡ 1 (mod 3)` exactly when it is so in
`ℕ`. -/
@[simp]
theorem isOneModThree_ofNat_iff {K : Type*} [Field K] [NumberField K] {n : ℕ} [n.AtLeastTwo] :
    IsOneModThree (ofNat(n) : 𝓞 K) ↔ ofNat(n) ≡ 1 [MOD 3] :=
  isOneModThree_natCast_iff

/-- In the ring of integers of a number field, an element `≡ 1 (mod 3)` is nonzero. -/
theorem IsOneModThree.ne_zero {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (hx : IsOneModThree x) : x ≠ 0 := by
  rintro rfl
  exact absurd ((isOneModThree_intCast_iff (a := 0)).mp (by simpa using hx)) (by decide)

end TauCeti

namespace IsPrimitiveRoot

open TauCeti

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

/-- **The coordinate criterion for primary Eisenstein integers.** For integers `a` and `b`, the
element `a + b ζ` of `𝓞 K` is primary if and only if `a ≡ 2` and `b ≡ 0` modulo `3`. Here `K` is
any field of characteristic zero containing `ζ`. -/
@[simp]
theorem isPrimaryEisenstein_add_mul_iff [CharZero K] {a b : ℤ} :
    IsPrimaryEisenstein ((a : 𝓞 K) + b * hζ.toInteger) ↔ a ≡ 2 [ZMOD 3] ∧ b ≡ 0 [ZMOD 3] := by
  have h : (a : 𝓞 K) + b * hζ.toInteger - 2 = ((a - 2 : ℤ) : 𝓞 K) + b * hζ.toInteger := by
    push_cast; ring
  rw [isPrimaryEisenstein_iff, h, ← Int.cast_ofNat,
    hζ.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide), Int.modEq_comm,
    Int.modEq_iff_dvd, Int.modEq_zero_iff_dvd]

/-- **The coordinate criterion modulo `3`.** For integers `a` and `b`, the element `a + b ζ` of
`𝓞 K` is `≡ 1 (mod 3)` if and only if `a ≡ 1` and `b ≡ 0` modulo `3`. Here `K` is any field of
characteristic zero containing `ζ`. -/
@[simp]
theorem isOneModThree_add_mul_iff [CharZero K] {a b : ℤ} :
    IsOneModThree ((a : 𝓞 K) + b * hζ.toInteger) ↔ a ≡ 1 [ZMOD 3] ∧ b ≡ 0 [ZMOD 3] := by
  have h : -((a : 𝓞 K) + b * hζ.toInteger) = ((-a : ℤ) : 𝓞 K) + (-b : ℤ) * hζ.toInteger := by
    push_cast; ring
  rw [← isPrimaryEisenstein_neg_iff, h, hζ.isPrimaryEisenstein_add_mul_iff]
  simp only [Int.ModEq]
  omega

/-- An Eisenstein integer is one modulo three exactly when it can be written as
`1 + aλ² + bλ³` modulo `λ⁴ = 9`, with `λ = 1 + 2ζ` and rational integers `a, b`. -/
theorem isOneModThree_iff_exists_mod_nine [CharZero K] [IsCyclotomicExtension {3} ℚ K]
    {d : 𝓞 K} :
    IsOneModThree d ↔ ∃ a b : ℤ, (9 : 𝓞 K) ∣ d - (1 + a * (1 + 2 * hζ.toInteger) ^ 2 +
      b * (1 + 2 * hζ.toInteger) ^ 3) := by
  have hw : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  have hl : (1 + 2 * hζ.toInteger) ^ 2 = -3 := by linear_combination 4 * hw
  rw [isOneModThree_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨x, y, he⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) t
    refine ⟨-x - y, y, y * hζ.toInteger, ?_⟩
    rw [pow_succ _ 2, hl]
    push_cast
    linear_combination ht - 3 * he
  · rintro ⟨a, b, t, ht⟩
    rw [pow_succ _ 2, hl] at ht
    refine ⟨3 * t - a - b * (1 + 2 * hζ.toInteger), ?_⟩
    linear_combination ht

variable [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- A nonrational primary Eisenstein prime has coprime coordinates. -/
theorem isCoprime_of_isPrimaryEisenstein_of_prime {a b : ℤ}
    (hπ : IsPrimaryEisenstein ((a : 𝓞 K) + b * hζ.toInteger))
    (hp : Prime ((a : 𝓞 K) + b * hζ.toInteger)) (hb0 : b ≠ 0) : IsCoprime a b := by
  obtain ⟨ha, hb⟩ := hζ.isPrimaryEisenstein_add_mul_iff.mp hπ
  -- Dividing by a nontrivial common factor would leave a unit.
  by_contra hc
  let d : ℤ := Int.gcd a b
  have hd : ¬ IsUnit (d : 𝓞 K) := by
    rw [RingOfIntegers.isUnit_intCast, Int.isUnit_iff_natAbs_eq]
    exact fun h ↦ hc (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [d] using h))
  obtain ⟨x, hx⟩ := Int.gcd_dvd_left a b
  obtain ⟨y, hy⟩ := Int.gcd_dvd_right a b
  have hfac : (a : 𝓞 K) + b * hζ.toInteger =
      d * ((x : 𝓞 K) + y * hζ.toInteger) := by
    calc
      _ = ((d * x : ℤ) : 𝓞 K) + ((d * y : ℤ) : 𝓞 K) * hζ.toInteger := by
        rw [← hx, ← hy]
      _ = _ := by push_cast; ring
  have hu := (hp.irreducible.isUnit_or_isUnit hfac).resolve_left hd
  have hn := Int.isUnit_iff_abs_eq.mp (hu.map (Algebra.norm ℤ))
  rw [hζ.norm_intCast_add_intCast_mul_toInteger_of_three] at hn
  -- Its second coordinate is a nonzero multiple of three, impossible for norm one.
  have hy0 : y ≠ 0 := fun h ↦ hb0 (by rw [hy, h, mul_zero])
  have hy3 : (3 : ℤ) ∣ y := by
    have h := Int.modEq_zero_iff_dvd.mp hb
    rw [hy] at h
    exact (Int.prime_three.dvd_mul.mp h).resolve_left (fun hd3 ↦ by
      have hda := hd3.trans (Int.gcd_dvd_left a b)
      unfold Int.ModEq at ha
      omega)
  have hy2 : 9 ≤ y ^ 2 := by
    obtain ⟨k, rfl⟩ := hy3
    have hk : k ≠ 0 := by omega
    nlinarith [sq_pos_of_ne_zero hk]
  nlinarith [le_abs_self (x ^ 2 - x * y + y ^ 2), sq_nonneg (2 * x - y)]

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
    have h3 : ω - 1 ∣ ((3 : ℤ) : 𝓞 K) := by exact_mod_cast hζ.toInteger_sub_one_dvd_three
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
  have hsq : (hζ.toInteger - 1) ^ 2 ∣ (3 : 𝓞 K) := by
    simpa using hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_prime.dvd
  rcases IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent hζ (v * u⁻¹)
      ⟨1, by simpa using hsq.trans hdvd⟩ with h | h
  · exact mul_inv_eq_one.mp h
  · have h0 : IsPrimaryEisenstein ((0 : ℤ) : 𝓞 K) := by
      rw [isPrimaryEisenstein_iff]
      convert hdvd using 1
      rw [h]
      push_cast
      ring
    exact absurd ((isPrimaryEisenstein_intCast_iff (a := 0)).mp h0) (by decide)

/-- An element `≡ 1 (mod 3)` of `𝓞 K` is not divisible by `ζ - 1`, the prime above `3`. -/
theorem not_toInteger_sub_one_dvd_of_isOneModThree {x : 𝓞 K} (hx : IsOneModThree x) :
    ¬ hζ.toInteger - 1 ∣ x := fun hdvd ↦ by
  have h1 : hζ.toInteger - 1 ∣ (1 : 𝓞 K) := by
    simpa using dvd_sub hdvd (hζ.toInteger_sub_one_dvd_three.trans hx)
  exact hζ.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_one h1)

/-- **Unit multiples `≡ 1 (mod 3)` in `ℤ[ω]`.** Every element of `𝓞 K` not divisible by `ζ - 1`
has exactly one multiple by a unit that is `≡ 1 (mod 3)`. -/
theorem existsUnique_isOneModThree_unit_mul {x : 𝓞 K} (hx : ¬ hζ.toInteger - 1 ∣ x) :
    ∃! u : (𝓞 K)ˣ, IsOneModThree ((u : 𝓞 K) * x) := by
  obtain ⟨u, hu, huniq⟩ := hζ.existsUnique_isPrimaryEisenstein_unit_mul hx
  refine ⟨-u, by simpa using hu, fun v hv ↦ ?_⟩
  rw [← neg_neg v, huniq (-v) (by simpa using hv)]

/-- An element of `𝓞 K` has a multiple by a unit that is `≡ 1 (mod 3)` exactly when it is not
divisible by `ζ - 1`. -/
theorem exists_isOneModThree_unit_mul_iff {x : 𝓞 K} :
    (∃ u : (𝓞 K)ˣ, IsOneModThree ((u : 𝓞 K) * x)) ↔ ¬ hζ.toInteger - 1 ∣ x :=
  ⟨fun ⟨_, hu⟩ hdvd ↦
      hζ.not_toInteger_sub_one_dvd_of_isOneModThree hu (dvd_mul_of_dvd_right hdvd _),
    fun hx ↦ (hζ.existsUnique_isOneModThree_unit_mul hx).exists⟩

end IsPrimitiveRoot

namespace Prime

open TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- **Primary associates of Eisenstein primes.** A prime of `𝓞 K = ℤ[ω]` whose norm is not `3`
has exactly one primary associate. -/
theorem existsUnique_associated_isPrimaryEisenstein {π : 𝓞 K} (hπ : Prime π)
    (hN : Algebra.norm ℤ π ≠ 3) : ∃! ρ : 𝓞 K, Associated π ρ ∧ IsPrimaryEisenstein ρ := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) K (by norm_num)
  have hx : ¬ hζ.toInteger - 1 ∣ π := by
    rintro ⟨c, hc⟩
    have hc' : IsUnit c := (hπ.irreducible.isUnit_or_isUnit hc).resolve_left
      hζ.zeta_sub_one_prime'.not_isUnit
    apply hN
    rw [hc, map_mul, hζ.norm_toInteger_sub_one_of_prime_ne_two' (by decide),
      ← hc'.unit_spec, hc'.unit.norm_eq_one_of_isTotallyPositive (by simp)]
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

/-- The only unit of `𝓞 K = ℤ[ω]` that is `≡ 1 (mod 3)` is `1`: the six units are pairwise
incongruent modulo `3`. -/
@[simp]
theorem isOneModThree_unit_iff {u : (𝓞 K)ˣ} : IsOneModThree (u : 𝓞 K) ↔ u = 1 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have h1 : ¬ hζ.toInteger - 1 ∣ (1 : 𝓞 K) :=
    hζ.not_toInteger_sub_one_dvd_of_isOneModThree isOneModThree_one
  exact (hζ.existsUnique_isOneModThree_unit_mul h1).unique (by simpa using hu) (by simp)

/-- **Prime-factorisation induction for elements `≡ 1 (mod 3)`.** Every element `≡ 1 (mod 3)` of
`𝓞 K = ℤ[ω]` is a product of primes `≡ 1 (mod 3)`. So, to prove a property of the elements
`≡ 1 (mod 3)`, it suffices to prove it for `1` and for `p * y` where `p` is a prime `≡ 1 (mod 3)`
and `y` is an element `≡ 1 (mod 3)` satisfying the property. -/
@[elab_as_elim]
theorem IsOneModThree.induction_on_prime
    {motive : (x : 𝓞 K) → IsOneModThree x → Prop} {x : 𝓞 K} (hx : IsOneModThree x)
    (one : motive 1 isOneModThree_one)
    (mul : ∀ p y, Prime p → (hp : IsOneModThree p) → (hy : IsOneModThree y) →
      motive y hy → motive (p * y) (hp.mul hy)) :
    motive x hx := by
  have := IsCyclotomicExtension.Rat.three_pid K
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  -- Induct on a factorisation into primes of an associate `β` of `x`.
  suffices ∀ β x : 𝓞 K, Associated β x → ∀ hx : IsOneModThree x, motive x hx from
    this x x .rfl hx
  intro β
  induction β using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun x hβx hx ↦ absurd (hβx.eq_zero_iff.mp rfl) hx.ne_zero
  | h₂ β hβ =>
    -- The only unit `≡ 1 (mod 3)` is `1`.
    intro x hβx hx
    have h1 := (isOneModThree_unit_iff (u := (hβx.isUnit hβ).unit)).mp (by simpa using hx)
    obtain rfl : x = 1 := by rw [← (hβx.isUnit hβ).unit_spec, h1, Units.val_one]
    exact one
  | h₃ β ρ _ hρ ih =>
    -- Write `x = ρ β u` as `(v ρ) δ` with `v ρ ≡ 1 (mod 3)`, so that `δ ≡ 1 (mod 3)`.
    rintro _ ⟨u, rfl⟩ hx
    have hρ3 : ¬ hζ.toInteger - 1 ∣ ρ := fun h ↦ hζ.not_toInteger_sub_one_dvd_of_isOneModThree hx
      (h.trans (dvd_mul_of_dvd_left (dvd_mul_right ρ β) _))
    obtain ⟨v, hv, -⟩ := hζ.existsUnique_isOneModThree_unit_mul hρ3
    have hx' : ρ * β * u = (v * ρ) * (β * (v⁻¹ * u : (𝓞 K)ˣ)) := by
      rw [Units.val_mul]
      linear_combination -(ρ * β * u) * Units.mul_inv v
    revert hx
    rw [hx']
    intro hx
    have hδ := hv.mul_left_iff.mp hx
    exact mul _ _ (Associated.prime ⟨v, mul_comm _ _⟩ hρ) hv hδ (ih _ ⟨_, rfl⟩ hδ)

/-- The absolute norm of the ideal generated by an element `≡ 1 (mod 3)` of `𝓞 K = ℤ[ω]` is
congruent to `1` modulo `3`. -/
theorem IsOneModThree.absNorm_span_singleton_modEq_one {x : 𝓞 K} (hx : IsOneModThree x) :
    Ideal.absNorm (Ideal.span {x}) ≡ 1 [MOD 3] := by
  have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) K (by norm_num)
  rw [← Int.natCast_modEq_iff, Ideal.absNorm_span_singleton, Int.natCast_natAbs,
    abs_of_nonneg (RingOfIntegers.norm_nonneg_of_isTotallyComplex x), Int.modEq_comm,
    Int.modEq_iff_dvd]
  exact hx.norm (R := ℤ)

/-- If `σ` squares the cube roots of unity of `𝓞 K = ℤ[ω]` and `x ≡ 1 (mod 3)`, then the trace
`x + σ x` is a rational integer prime to `3`. -/
theorem IsOneModThree.exists_intCast_eq_add_apply {F : Type*} [FunLike F (𝓞 K) (𝓞 K)]
    [RingHomClass F (𝓞 K) (𝓞 K)] {σ : F} (hσ : ∀ y : 𝓞 K, y ^ 3 = 1 → σ y = y ^ 2) {x : 𝓞 K}
    (hx : IsOneModThree x) : ∃ t : ℤ, ¬ (3 : ℤ) ∣ t ∧ (t : 𝓞 K) = x + σ x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  obtain ⟨ha, hb⟩ := hζ.isOneModThree_add_mul_iff.mp hx
  refine ⟨2 * a - b, fun h ↦ ?_, ?_⟩
  · simp only [Int.ModEq] at ha hb
    omega
  · have hω : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
    simp only [map_add, map_mul, map_intCast, hσ _ hζ.toInteger_cube_eq_one]
    push_cast
    linear_combination (-(b : 𝓞 K)) * hω

end TauCeti

namespace Ideal

open TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- **Generators `≡ 1 (mod 3)`.** Every ideal of `𝓞 K = ℤ[ω]` prime to `3` has exactly one
generator `≡ 1 (mod 3)`. -/
theorem existsUnique_isOneModThree_span_singleton_eq (I : Ideal (𝓞 K))
    (hI : IsCoprime I (span {(3 : 𝓞 K)})) : ∃! c : 𝓞 K, IsOneModThree c ∧ span {c} = I := by
  have := IsCyclotomicExtension.Rat.three_pid K
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨x, rfl⟩ : ∃ x, I = span {x} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
  -- `ζ - 1` divides `3`, so it cannot divide a generator of an ideal prime to `3`.
  have hx : ¬ hζ.toInteger - 1 ∣ x := fun hdvd ↦ hζ.zeta_sub_one_prime'.not_isUnit
    (((isCoprime_span_singleton_iff _ _).mp hI).isUnit_of_dvd' hdvd hζ.toInteger_sub_one_dvd_three)
  obtain ⟨u, hu, huniq⟩ := hζ.existsUnique_isOneModThree_unit_mul hx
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

/- In the other normalisation, `1 + 3ω` (of norm `7`) is `≡ 1 (mod 3)`, while its associate
`-1 - 3ω`, which is primary, is not. -/
example : IsOneModThree (((1 : ℤ) : 𝓞 K) + (3 : ℤ) * hζ.toInteger) := by
  rw [hζ.isOneModThree_add_mul_iff]; decide

example : ¬ IsOneModThree (((-1 : ℤ) : 𝓞 K) + (-3 : ℤ) * hζ.toInteger) := by
  rw [hζ.isOneModThree_add_mul_iff]; decide

/- `1 + 2ω = -ω (ω - 1)` generates the prime above `3`, so no unit multiple of it is `≡ 1 (mod 3)`:
the hypothesis of `IsPrimitiveRoot.existsUnique_isOneModThree_unit_mul` cannot be dropped. -/
example (u : (𝓞 K)ˣ) : ¬ IsOneModThree ((u : 𝓞 K) * (1 + 2 * hζ.toInteger)) := by
  have h2 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  rw [IsCyclotomicExtension.Rat.Three.coe_eta hζ] at h2
  exact fun h ↦
    hζ.exists_isOneModThree_unit_mul_iff.mp ⟨u, h⟩ ⟨-hζ.toInteger, by linear_combination h2⟩

end Examples

/- The rational integer `2` is primary, while `1` and `3` are not. -/
example : IsPrimaryEisenstein (2 : 𝓞 K) := by simp [Nat.ModEq]

example : ¬ IsPrimaryEisenstein ((1 : ℤ) : 𝓞 K) :=
  fun h ↦ absurd ((isPrimaryEisenstein_intCast_iff (a := 1)).mp h) (by decide)

example : ¬ IsPrimaryEisenstein (3 : 𝓞 K) := by simp [Nat.ModEq]

/- A natural number `q ≡ 2 (mod 3)`, such as a rational prime of this form, is primary. -/
example {q : ℕ} (hq : q % 3 = 2) : IsPrimaryEisenstein (q : 𝓞 K) := by simpa [Nat.ModEq] using hq

/- `-2`, the inert prime above `2`, is `≡ 1 (mod 3)`, while `-1` is not, although `-1` is primary:
the normalisation `IsPrimaryEisenstein` is not closed under products, since `(-1) * (-1) = 1` does
not satisfy it. -/
example : IsOneModThree (-2 : 𝓞 K) := by simp [Nat.ModEq]

example : ¬ IsOneModThree ((-1 : ℤ) : 𝓞 K) := by rw [isOneModThree_intCast_iff]; decide

example : IsPrimaryEisenstein ((-1 : ℤ) : 𝓞 K) := by rw [isPrimaryEisenstein_intCast_iff]; decide

end TauCeti
