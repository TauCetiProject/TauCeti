/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.Ideal.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.Quadratic.Norm
public import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Invariants
public import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.NumberTheory.NumberField.Cyclotomic.InfinitePlace.PrimitiveRoot
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.RingTheory.Norm.Quadratic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Basic facts about the Gaussian integers as a ring of integers

Let `K = ℚ(i)` be given as a number field with `IsCyclotomicExtension {4} ℚ K`, so that
`𝓞 K = ℤ[i]` for a primitive fourth root of unity `i`. This file records the elementary facts
about `ℤ[i]` that the primary normalisation of quartic reciprocity is computed with. The
coordinates of `ℤ[i]` in the basis `1, i` are described for every quadratic cyclotomic field in
`TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic`.

* `TauCeti.one_add_pow_four_of_sq_eq_neg_one`: for a square root `x` of `-1` in a commutative
  ring, `(1 + x)⁴ = -4`;
* `TauCeti.associated_one_add_of_sq_eq_neg_one`: in a domain, `1 + x` does not depend on the
  choice of the square root `x` of `-1` up to a unit;
* `TauCeti.one_add_pow_three_dvd_iff_four_dvd_mul`: in a domain with `2 ≠ 0`, divisibility by
  `(1 + x)³` is divisibility of the product with `1 + x` by `4`;
* `IsPrimitiveRoot.apply_eq_I_or_eq_neg_I_of_four`: a complex embedding of a field sends a
  primitive fourth root of unity to `i` or `-i`;
* `IsPrimitiveRoot.minpoly_toInteger_eq_X_sq_add_one`: the minimal polynomial of `i` is
  `X² + 1` in any field of characteristic zero, the hypothesis of the `GaussianRationals` API, which
  `GaussianRationals.minpoly_eq_X_sq_sub_C` converts to the `X² - C d` form of the
  quadratic-field API;
* `IsPrimitiveRoot.apply_intCast_add_intCast_mul_toInteger_of_four`: any ring-homomorphism-like
  map `σ` of `ℤ[i]` cubing the fourth roots of unity sends `a + b i` to `a - b i`;
* `IsPrimitiveRoot.norm_intCast_add_intCast_mul_toInteger_of_four`: the norm of `a + b i` is
  `a² + b²`;
* `IsPrimitiveRoot.trace_ratCast_add_ratCast_mul_of_four`: the trace of `a + b i` is `2a`;
* `IsPrimitiveRoot.odd_norm_intCast_add_intCast_mul_toInteger_iff_of_four`: the norm of `a + b i`
  is odd exactly when `a + b` is;
* `IsPrimitiveRoot.isUnit_intCast_add_intCast_mul_toInteger_iff_of_four`: `a + b i` is a unit
  exactly when `a² + b² = 1`;
* `IsPrimitiveRoot.mem_zpowers_unit_toInteger_of_four`: every unit is a power of `i`;
* `TauCeti.finrank_eq_two_of_isCyclotomicExtension_four`: `[K : ℚ] = 2`;
* `TauCeti.card_infinitePlace_eq_one_of_four`: `K` has a single infinite place;
* `TauCeti.exists_intCast_add_intCast_mul_I_eq_of_four`,
  `TauCeti.exists_apply_eq_intCast_add_intCast_mul_I_of_four`: every complex embedding maps
  `ℤ[i]` onto the Gaussian lattice `ℤ + ℤ i` of `ℂ`;
* `TauCeti.norm_le_norm_add_apply_of_four`: the square `|x|, |y| ≤ 1/2` lies in the Voronoi
  cell of `0` for the image of `ℤ[i]` under a complex embedding;
* `TauCeti.isPrincipalIdealRing_ringOfIntegers_four`: `ℤ[i]` is a principal ideal domain;
* `TauCeti.exists_gal_apply_eq_pow_three_of_four`: complex conjugation of `ℤ[i]` cubes every
  fourth root of unity;
* `TauCeti.intCast_norm_eq_mul_of_four`: the norm of `x` is `x σ(x)` for such a conjugation `σ`,
  and `TauCeti.apply_apply_eq_self_of_four` records that `σ` is an involution;
* `TauCeti.exists_natCast_eq_mul_of_mod_four_ne_three`: a split or ramified rational prime is a
  product of conjugate Gaussian integers of absolute norm equal to that prime;
* `IsPrimitiveRoot.isCoprime_mul_sub_mul_mul_add_mul_of_four`: if `a + b i` and `c + d i` are
  coprime in `ℤ[i]` with coprime coordinate pairs `(a, b)` and `(c, d)`, then `a d - b c` and
  `a c + b d` are coprime in `ℤ`;
* `TauCeti.absNorm_span_natCast_four`: the absolute norm of `q ℤ[i]` is `q²`;
* `NumberField.RingOfIntegers.natCast_absNorm_span_singleton_of_four`: the absolute norm of
  `x ℤ[i]` is the norm of `x`;
* `NumberField.RingOfIntegers.norm_sub_add_norm_add_of_four`: the parallelogram law for the norm of
  `ℤ[i]`, and `NumberField.RingOfIntegers.norm_sub_le_of_four`: the resulting bound for the norm of
  a difference;
* `NumberField.RingOfIntegers.exists_two_mul_norm_sub_mul_le_of_four`: division in `ℤ[i]` with a
  remainder of norm at most half the norm of the divisor;
* `Ideal.absNorm_mod_four_ne_three_of_four`: the absolute norm of an ideal of `ℤ[i]` is not `3`
  modulo `4`;
* `TauCeti.prime_natCast_of_mod_four_eq_three`: a rational prime `q ≡ 3 (mod 4)` stays prime in
  `ℤ[i]`, and
  `TauCeti.idealQuotientMk_span_natCast_pow_eq_idealQuotientMk_apply_of_mod_four_eq_three`
  identifies the `q`-th power map on `ℤ[i] ⧸ q ℤ[i]` with complex conjugation.

The conjugation argument follows the cubic case in
[TauCetiProject/TauCeti#21047](https://github.com/TauCetiProject/TauCeti/pull/21047).
-/

public section

open NumberField Polynomial TauCeti.NumberField

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- A square root `x` of `-1` satisfies `(1 + x)⁴ = -4`. -/
theorem one_add_pow_four_of_sq_eq_neg_one {x : R} (hx : x ^ 2 = -1) : (1 + x) ^ 4 = -4 := by
  linear_combination (x ^ 2 + 4 * x + 5) * hx

/-- In a domain, `1 + x` and `1 + y` are associated for any two square roots `x` and `y` of `-1`:
either `y = x`, or `y = -x` and `1 - x = (1 + x) (-x)` with `-x` a unit. -/
theorem associated_one_add_of_sq_eq_neg_one [IsDomain R] {x y : R} (hx : x ^ 2 = -1)
    (hy : y ^ 2 = -1) : Associated (1 + x) (1 + y) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hx.symm) with rfl | rfl
  · rfl
  · have hu : IsUnit (-x) := IsUnit.of_mul_eq_one x (by linear_combination -hx)
    exact ⟨hu.unit, by rw [IsUnit.unit_spec]; linear_combination -hx⟩

/-- For a square root `x` of `-1` in a domain in which `2 ≠ 0`, `(1 + x)³ ∣ y` if and only if
`4 ∣ y (1 + x)`, since `(1 + x)⁴ = -4`. This trades divisibility by `(1 + x)³` for divisibility
by an integer. -/
theorem one_add_pow_three_dvd_iff_four_dvd_mul [IsDomain R] (h2 : (2 : R) ≠ 0) {x y : R}
    (hx : x ^ 2 = -1) : (1 + x) ^ 3 ∣ y ↔ (4 : R) ∣ y * (1 + x) := by
  have hne : 1 + x ≠ 0 := fun h ↦ h2 (by linear_combination (1 - x) * h + hx)
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨-c, by linear_combination c * one_add_pow_four_of_sq_eq_neg_one hx⟩
  · rintro ⟨c, hc⟩
    refine ⟨-c, mul_right_cancel₀ hne ?_⟩
    linear_combination hc + c * one_add_pow_four_of_sq_eq_neg_one hx

/-- The fourth cyclotomic field `ℚ(i)` has degree `2` over `ℚ`. -/
theorem finrank_eq_two_of_isCyclotomicExtension_four
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {4} ℚ K] :
    Module.finrank ℚ K = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank 4 K]
  decide

/-- The fourth cyclotomic field `ℚ(i)` has a single infinite place. -/
theorem card_infinitePlace_eq_one_of_four {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] : Fintype.card (InfinitePlace K) = 1 := by
  rw [IsCyclotomicExtension.Rat.card_infinitePlace_eq_totient_div_two (n := 4) (by norm_num)]
  decide

end TauCeti

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4)
include hζ

/-- A complex embedding sends a primitive fourth root of unity to `i` or `-i`. -/
theorem apply_eq_I_or_eq_neg_I_of_four (ι : K →+* ℂ) :
    ι ζ = Complex.I ∨ ι ζ = -Complex.I := by
  refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
  rw [← map_pow, hζ.sq_eq_neg_one, map_neg, map_one, Complex.I_sq]

/-- The minimal polynomial over `ℤ` of a primitive fourth root of unity `i ∈ 𝓞 K` is `X² + 1`,
for any field `K` of characteristic zero.
This is the minimal-polynomial hypothesis of the `GaussianRationals` API;
`GaussianRationals.minpoly_eq_X_sq_sub_C` converts it to the `X² - C d` form taken by the
quadratic-field lemmas such as `TauCeti.NumberField.norm_int_add_mul_gen`. -/
theorem minpoly_toInteger_eq_X_sq_add_one [CharZero K] :
    minpoly ℤ hζ.toInteger = X ^ 2 + 1 := by
  -- `Φ₄ = Φ₂(X²) = X² + 1`.
  rw [← RingOfIntegers.minpoly_coe, coe_toInteger, ← cyclotomic_eq_minpoly hζ (by norm_num),
    ← expand_cyclotomic_of_dvd (m := 2) (n := 2) dvd_rfl, cyclotomic_two]
  simp

/-- Any ring-homomorphism-like map `σ` of `𝓞 K = ℤ[i]` that cubes the fourth roots of unity sends
`a + b i` to `a - b i`. -/
theorem apply_intCast_add_intCast_mul_toInteger_of_four
    {F : Type*} [FunLike F (𝓞 K) (𝓞 K)] [RingHomClass F (𝓞 K) (𝓞 K)] {σ : F}
    (hσ : ∀ x : 𝓞 K, x ^ 4 = 1 → σ x = x ^ 3) (a b : ℤ) :
    σ ((a : 𝓞 K) + b * hζ.toInteger) = (a : 𝓞 K) - b * hζ.toInteger := by
  have hsq := hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one
  rw [map_add, map_mul, map_intCast, map_intCast, hσ _ hζ.toInteger_isPrimitiveRoot.pow_eq_one]
  linear_combination ((b : 𝓞 K) * hζ.toInteger) * hsq

/-- The rational trace of `a + b i` in `ℚ(i)` is `2a`. -/
theorem trace_ratCast_add_ratCast_mul_of_four [CharZero K] [IsCyclotomicExtension {4} ℚ K]
    (a b : ℚ) : Algebra.trace ℚ K ((a : K) + (b : K) * ζ) = 2 * a := by
  have : NumberField K := { to_finiteDimensional :=
    IsCyclotomicExtension.finiteDimensional {4} ℚ K }
  have htrace : Algebra.trace ℚ K ζ = 0 := by
    simpa only [hζ.coe_toInteger] using _root_.NumberField.trace_gen_eq_zero
      (GaussianRationals.minpoly_eq_X_sq_sub_C hζ.minpoly_toInteger_eq_X_sq_add_one)
  let : Algebra.IsQuadraticExtension ℚ K :=
    ⟨TauCeti.finrank_eq_two_of_isCyclotomicExtension_four⟩
  simpa only [eq_ratCast, htrace, mul_zero, zero_add] using
    Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul ℚ K b a ζ

variable [NumberField K] [IsCyclotomicExtension {4} ℚ K]

private theorem adjoin_toInteger_four : Algebra.adjoin ℚ {(hζ.toInteger : K)} = ⊤ :=
  IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ

/-- The norm of `a + b i` in `𝓞 K = ℤ[i]` is `a² + b²`. -/
@[simp]
theorem norm_intCast_add_intCast_mul_toInteger_of_four (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + b * hζ.toInteger) = a ^ 2 + b ^ 2 := by
  rw [TauCeti.NumberField.norm_int_add_mul_gen
    (GaussianRationals.minpoly_eq_X_sq_sub_C hζ.minpoly_toInteger_eq_X_sq_add_one)
    (adjoin_toInteger_four hζ)]
  ring

/-- The norm of `a + b i` in `𝓞 K = ℤ[i]` is odd exactly when `a + b` is odd. -/
theorem odd_norm_intCast_add_intCast_mul_toInteger_iff_of_four {a b : ℤ} :
    Odd (Algebra.norm ℤ ((a : 𝓞 K) + b * hζ.toInteger)) ↔ Odd (a + b) := by
  rw [norm_intCast_add_intCast_mul_toInteger_of_four]
  simp [Int.odd_add, parity_simps]

/-- An element `a + b i` of `𝓞 K = ℤ[i]` is a unit exactly when `a² + b² = 1`, that is, when it is
one of `±1, ±i`. -/
theorem isUnit_intCast_add_intCast_mul_toInteger_iff_of_four {a b : ℤ} :
    IsUnit ((a : 𝓞 K) + b * hζ.toInteger) ↔ a ^ 2 + b ^ 2 = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hn := h.map (Algebra.norm ℤ)
    rw [norm_intCast_add_intCast_mul_toInteger_of_four, Int.isUnit_iff] at hn
    rcases hn with hn | hn
    · exact hn
    · nlinarith [sq_nonneg a, sq_nonneg b]
  · refine IsUnit.of_mul_eq_one ((a : 𝓞 K) - b * hζ.toInteger) ?_
    have hsq := hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one
    have h' : ((a : 𝓞 K)) ^ 2 + (b : 𝓞 K) ^ 2 = 1 := by exact_mod_cast h
    linear_combination (-(b : 𝓞 K) ^ 2) * hsq + h'

/-- Every unit of `𝓞 K = ℤ[i]` is a power of `i`. -/
theorem mem_zpowers_unit_toInteger_of_four (u : (𝓞 K)ˣ) :
    u ∈ Subgroup.zpowers (hζ.toInteger_isPrimitiveRoot.isUnit four_ne_zero).unit := by
  have hsq := hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one
  obtain ⟨a, b, hab⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) (u : 𝓞 K)
  have h := hζ.isUnit_intCast_add_intCast_mul_toInteger_iff_of_four.1 (hab ▸ u.isUnit)
  have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
  have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
  have hpow {k : ℕ} (hk : hζ.toInteger ^ k = u) :
      u ∈ Subgroup.zpowers (hζ.toInteger_isPrimitiveRoot.isUnit four_ne_zero).unit :=
    ⟨k, Units.ext (by simpa using hk)⟩
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  interval_cases a <;> interval_cases b <;> try exact absurd h (by decide)
  · exact hpow (k := 2) (by rw [hsq, ← hab]; simp)
  · exact hpow (k := 3) (by rw [pow_succ, hsq, ← hab]; simp)
  · exact hpow (k := 1) (by rw [pow_one, ← hab]; simp)
  · exact hpow (k := 0) (by rw [pow_zero, ← hab]; simp)

end IsPrimitiveRoot

namespace TauCeti

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- **`ℤ[i]` is a principal ideal domain.** This is
`TauCeti.NumberField.GaussianRationals.isPrincipalIdealRing` at a primitive fourth root of
unity. -/
theorem isPrincipalIdealRing_ringOfIntegers_four : IsPrincipalIdealRing (𝓞 K) :=
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  NumberField.GaussianRationals.isPrincipalIdealRing hζ.minpoly_toInteger_eq_X_sq_add_one
    hζ.adjoin_toInteger_four

end TauCeti

namespace TauCeti

open IsCyclotomicExtension.Rat

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- Complex conjugation of `𝓞 K = ℤ[i]`, the automorphism corresponding to `-1 ∈ (ZMod 4)ˣ`, cubes
every fourth root of unity. -/
theorem exists_gal_apply_eq_pow_three_of_four :
    ∃ σ : Gal(K/ℚ), galEquivZMod 4 K σ = -1 ∧
      ∀ x : 𝓞 K, x ^ 4 = 1 →
        MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) σ x = x ^ 3 := by
  refine ⟨(galEquivZMod 4 K).symm (-1), MulEquiv.apply_symm_apply _ _, fun x hx ↦ ?_⟩
  rw [MulSemiringAction.toRingEquiv_apply_apply, galEquivZMod_smul_of_pow_eq 4 K _ hx,
    MulEquiv.apply_symm_apply]
  -- The representative of `-1` in `ZMod 4` is `3`.
  rfl

/-- If `σ` cubes the fourth roots of unity of `𝓞 K = ℤ[i]`, then the norm of `x` is `x σ(x)`. -/
theorem intCast_norm_eq_mul_of_four
    {F : Type*} [FunLike F (𝓞 K) (𝓞 K)] [RingHomClass F (𝓞 K) (𝓞 K)] {σ : F}
    (hσ : ∀ x : 𝓞 K, x ^ 4 = 1 → σ x = x ^ 3) (x : 𝓞 K) :
    (Algebra.norm ℤ x : 𝓞 K) = x * σ x := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hsq := hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  rw [hζ.norm_intCast_add_intCast_mul_toInteger_of_four,
    hζ.apply_intCast_add_intCast_mul_toInteger_of_four hσ]
  push_cast
  linear_combination (b : 𝓞 K) ^ 2 * hsq

/-- Any ring-homomorphism-like map `σ` of `𝓞 K = ℤ[i]` that cubes the fourth roots of unity is an
involution. -/
theorem apply_apply_eq_self_of_four
    {F : Type*} [FunLike F (𝓞 K) (𝓞 K)] [RingHomClass F (𝓞 K) (𝓞 K)] {σ : F}
    (hσ : ∀ x : 𝓞 K, x ^ 4 = 1 → σ x = x ^ 3) (x : 𝓞 K) :
    σ (σ x) = x := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  have hsub : (a : 𝓞 K) - b * hζ.toInteger = (a : 𝓞 K) + (-b : ℤ) * hζ.toInteger := by
    push_cast; ring
  rw [hζ.apply_intCast_add_intCast_mul_toInteger_of_four hσ, hsub,
    hζ.apply_intCast_add_intCast_mul_toInteger_of_four hσ]
  push_cast
  ring

/-- A split or ramified rational prime is a product of conjugate Gaussian integers of absolute
norm `q`. Here `σ` is any ring-homomorphism-like map cubing the fourth roots of unity. -/
theorem exists_natCast_eq_mul_of_mod_four_ne_three
    {F : Type*} [FunLike F (𝓞 K) (𝓞 K)] [RingHomClass F (𝓞 K) (𝓞 K)] {σ : F}
    (hσ : ∀ x : 𝓞 K, x ^ 4 = 1 → σ x = x ^ 3) {q : ℕ}
    (hq : q.Prime) (hq3 : q % 4 ≠ 3) :
    ∃ β : 𝓞 K, β ≠ 0 ∧ (q : 𝓞 K) = σ β * β ∧ Ideal.absNorm (Ideal.span {β}) = q := by
  have := Fact.mk hq
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq hq3
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  let β : 𝓞 K := x + y * hζ.toInteger
  have hn : Algebra.norm ℤ β = (q : ℤ) := by
    have hn := hζ.norm_intCast_add_intCast_mul_toInteger_of_four (x : ℤ) (y : ℤ)
    simp only [Int.cast_natCast] at hn
    rw [hn]
    exact_mod_cast hxy
  have hqβ : (q : 𝓞 K) = σ β * β := by
    have h := intCast_norm_eq_mul_of_four hσ β
    rw [hn, Int.cast_natCast] at h
    exact h.trans (mul_comm _ _)
  refine ⟨β, ?_, hqβ, ?_⟩
  · intro h
    rw [h, mul_zero, Nat.cast_eq_zero] at hqβ
    exact hq.ne_zero hqβ
  · rw [Ideal.absNorm_span_singleton, hn, Int.natAbs_natCast]

end TauCeti

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 4)

/-- If `a + b i` and `c + d i` are coprime in `𝓞 K = ℤ[i]` and each has coprime integer
coordinates (`IsCoprime a b` and `IsCoprime c d`), then the imaginary and real parts
`a d - b c` and `a c + b d` of `(a - b i) (c + d i)` are coprime in `ℤ`. -/
theorem isCoprime_mul_sub_mul_mul_add_mul_of_four {a b c d : ℤ}
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hcop : IsCoprime ((a : 𝓞 K) + (b : 𝓞 K) * hζ.toInteger)
      ((c : 𝓞 K) + (d : 𝓞 K) * hζ.toInteger)) :
    IsCoprime (a * d - b * c) (a * c + b * d) := by
  obtain ⟨σ, -, hτ⟩ := TauCeti.exists_gal_apply_eq_pow_three_of_four (K := K)
  let τ := MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) σ
  set i := hζ.toInteger
  set π₁ : 𝓞 K := (a : 𝓞 K) + (b : 𝓞 K) * i
  set π₂ : 𝓞 K := (c : 𝓞 K) + (d : 𝓞 K) * i
  set m : ℤ := a * c + b * d
  set k : ℤ := a * d - b * c
  have hsq : i ^ 2 = -1 := hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one
  have hi_unit : IsUnit i := hζ.toInteger_isPrimitiveRoot.isUnit (by decide)
  have hτπ₁ : τ π₁ = (a : 𝓞 K) - (b : 𝓞 K) * i :=
    hζ.apply_intCast_add_intCast_mul_toInteger_of_four hτ a b
  have hid1 : (c : 𝓞 K) * π₁ - (m : 𝓞 K) = ((b : 𝓞 K) * i) * π₂ := by
    simp only [π₁, π₂, m]; push_cast; linear_combination (-(b : 𝓞 K) * d) * hsq
  have hid2 : (a : 𝓞 K) * π₂ - (m : 𝓞 K) = ((d : 𝓞 K) * i) * π₁ := by
    simp only [π₁, π₂, m]; push_cast; linear_combination (-(b : 𝓞 K) * d) * hsq
  have hid3 : τ π₁ * π₂ - (m : 𝓞 K) = (k : 𝓞 K) * i := by
    rw [hτπ₁]; simp only [π₂, m, k]; push_cast; linear_combination (-(b : 𝓞 K) * d) * hsq
  have hcπ₂ : IsCoprime (c : 𝓞 K) π₂ := by
    simpa only [π₂, mul_one] using ((isCoprime_mul_unit_right_right hi_unit (c : 𝓞 K) (d : 𝓞 K)).mpr
      hcd.intCast).mul_add_left_right 1
  have haπ₁ : IsCoprime (a : 𝓞 K) π₁ := by
    simpa only [π₁, mul_one] using ((isCoprime_mul_unit_right_right hi_unit (a : 𝓞 K) (b : 𝓞 K)).mpr
      hab.intCast).mul_add_left_right 1
  have hmπ₂ : IsCoprime (m : 𝓞 K) π₂ := by
    obtain ⟨u, v, huv⟩ := hcπ₂.mul_left hcop
    exact ⟨u, v + u * ((b : 𝓞 K) * i), by linear_combination huv - u * hid1⟩
  have hmπ₁ : IsCoprime (m : 𝓞 K) π₁ := by
    obtain ⟨u, v, huv⟩ := haπ₁.mul_left hcop.symm
    exact ⟨u, v + u * ((d : 𝓞 K) * i), by linear_combination huv - u * hid2⟩
  have hmτπ₁ : IsCoprime (m : 𝓞 K) (τ π₁) := by
    simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_intCast] using
      hmπ₁.map τ.toRingHom
  obtain ⟨u, v, huv⟩ := hmτπ₁.mul_right hmπ₂
  have hki : IsCoprime (m : 𝓞 K) ((k : 𝓞 K) * i) :=
    ⟨u + v, v, by linear_combination huv - v * hid3⟩
  exact (RingOfIntegers.isCoprime_intCast.mp
    ((isCoprime_mul_unit_right_right hi_unit _ _).mp hki)).symm

end IsPrimitiveRoot

namespace TauCeti

open Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- The absolute norm of `q 𝓞 K` is `q²`, since `𝓞 K` has rank two. -/
theorem absNorm_span_natCast_four (q : ℕ) : absNorm (span {(q : 𝓞 K)}) = q ^ 2 := by
  rw [absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_of_isCyclotomicExtension_four]

end TauCeti

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- The absolute norm of `x 𝓞 K` is the norm of `x`: `K` is totally complex, so this is
`natCast_absNorm_span_singleton_of_isTotallyComplex`. -/
theorem natCast_absNorm_span_singleton_of_four (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℤ) = Algebra.norm ℤ x := by
  have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) K (by norm_num)
  exact natCast_absNorm_span_singleton_of_isTotallyComplex x

/-- **The parallelogram law** for the norm of `𝓞 K = ℤ[i]`, the square of the complex absolute
value. -/
theorem norm_sub_add_norm_add_of_four (x y : 𝓞 K) :
    Algebra.norm ℤ (x - y) + Algebra.norm ℤ (x + y) =
      2 * (Algebra.norm ℤ x + Algebra.norm ℤ y) := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  obtain ⟨c, d, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) y
  rw [show ((a : 𝓞 K) + b * hζ.toInteger) - (c + d * hζ.toInteger) =
      ((a - c : ℤ) : 𝓞 K) + (b - d : ℤ) * hζ.toInteger by push_cast; ring,
    show ((a : 𝓞 K) + b * hζ.toInteger) + (c + d * hζ.toInteger) =
      ((a + c : ℤ) : 𝓞 K) + (b + d : ℤ) * hζ.toInteger by push_cast; ring]
  simp only [hζ.norm_intCast_add_intCast_mul_toInteger_of_four]
  ring

/-- The norm of a difference in `𝓞 K = ℤ[i]` is at most twice the sum of the norms. -/
theorem norm_sub_le_of_four (x y : 𝓞 K) :
    Algebra.norm ℤ (x - y) ≤ 2 * (Algebra.norm ℤ x + Algebra.norm ℤ y) := by
  have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) K (by norm_num)
  linarith [norm_sub_add_norm_add_of_four x y, norm_nonneg_of_isTotallyComplex (x + y)]

/-- **Division with the nearest remainder in `𝓞 K = ℤ[i]`**: modulo `y ≠ 0`, every element is
congruent to one of norm at most half the norm of `y`. -/
theorem exists_two_mul_norm_sub_mul_le_of_four (x : 𝓞 K) {y : 𝓞 K} (hy : y ≠ 0) :
    ∃ z, 2 * Algebra.norm ℤ (x - z * y) ≤ Algebra.norm ℤ y := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hsq := hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one
  have hy' := Algebra.norm_ne_zero_iff (R := ℤ).2 hy
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  obtain ⟨c, d, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) y
  rw [hζ.norm_intCast_add_intCast_mul_toInteger_of_four] at hy' ⊢
  set n := c ^ 2 + d ^ 2 with hn
  have hn0 : 0 < n := (by positivity : 0 ≤ n).lt_of_ne' hy'
  -- balanced division gives a multiple of `n` at distance at most `n / 2`
  have key (A : ℤ) : ∃ m : ℤ, 4 * (A - m * n) ^ 2 ≤ n ^ 2 := by
    clear_value n
    lift n to ℕ using hn0.le
    have hn0' : 0 < n := by exact_mod_cast hn0
    have h₁ := Int.le_bmod (x := A) hn0'
    have h₂ := Int.bmod_lt (x := A) hn0'
    refine ⟨A.bdiv n, ?_⟩
    rw [← Int.bmod_eq_self_sub_bdiv_mul]
    have h₃ : -(n : ℤ) ≤ 2 * A.bmod n := by lia
    have h₄ : 2 * A.bmod n ≤ n := by lia
    nlinarith
  obtain ⟨m, hm⟩ := key (a * c + b * d)
  obtain ⟨k, hk⟩ := key (b * c - a * d)
  refine ⟨m + k * hζ.toInteger, ?_⟩
  rw [show ((a : 𝓞 K) + b * hζ.toInteger) - (m + k * hζ.toInteger) * (c + d * hζ.toInteger) =
      ((a - (m * c - k * d) : ℤ) : 𝓞 K) + (b - (m * d + k * c) : ℤ) * hζ.toInteger by
    push_cast; linear_combination (-(k : 𝓞 K) * d) * hsq,
    hζ.norm_intCast_add_intCast_mul_toInteger_of_four]
  have hnorm : n * ((a - (m * c - k * d)) ^ 2 + (b - (m * d + k * c)) ^ 2) =
      (a * c + b * d - m * n) ^ 2 + (b * c - a * d - k * n) ^ 2 := by rw [hn]; ring
  nlinarith [hnorm]

end NumberField.RingOfIntegers

namespace Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- The absolute norm of an ideal of `𝓞 K = ℤ[i]` is a sum of two squares, so it is not `3`
modulo `4`. -/
theorem absNorm_mod_four_ne_three_of_four (I : Ideal (𝓞 K)) : absNorm I % 4 ≠ 3 := by
  have := TauCeti.isPrincipalIdealRing_ringOfIntegers_four K
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  obtain ⟨x, rfl⟩ := IsPrincipalIdealRing.principal I
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  have hN := NumberField.RingOfIntegers.natCast_absNorm_span_singleton_of_four
    ((a : 𝓞 K) + (b : 𝓞 K) * hζ.toInteger)
  rw [hζ.norm_intCast_add_intCast_mul_toInteger_of_four] at hN
  rw [submodule_span_eq]
  intro h
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) hN
  push_cast at h4
  rw [(ZMod.natCast_eq_natCast_iff' _ 3 4).2 h] at h4
  exact (by decide : ∀ a b : ZMod 4, ((3 : ℕ) : ZMod 4) ≠ a ^ 2 + b ^ 2) _ _ h4

end Ideal

namespace TauCeti

open Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- **Rational primes `q ≡ 3 (mod 4)` are inert in `𝓞 K = ℤ[i]`.** This is the analogue for the
ring of integers of the fourth cyclotomic field of one direction of Mathlib's
`GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`. -/
theorem prime_natCast_of_mod_four_eq_three {q : ℕ}
    (hq : q.Prime) (hq3 : q % 4 = 3) : Prime (q : 𝓞 K) := by
  have hN := absNorm_span_natCast_four (K := K) q
  have hne : span {(q : 𝓞 K)} ≠ ⊤ := by
    rintro htop
    rw [htop, absNorm_top] at hN
    nlinarith [hq.two_le]
  obtain ⟨P, hP, hle⟩ := exists_le_maximal _ hne
  -- `N P ∣ q²`, and `N P ≠ q` since `4 ∣ N P - 1`, so `N P = q²` and `P = q 𝓞 K`.
  have hPN : absNorm P = q ^ 2 := by
    obtain ⟨k, hk, hPk⟩ := (Nat.dvd_prime_pow hq).mp (hN ▸ absNorm_dvd_absNorm_of_le hle)
    interval_cases k
    · exact absurd (absNorm_eq_one_iff.mp (by rw [hPk, pow_zero])) hP.ne_top
    · rw [pow_one] at hPk
      have h4 := NumberField.dvd_absNorm_sub_one (n := 4) (P := P) (by
        rw [hPk, Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hq3]
        rfl)
      omega
    · exact hPk
  obtain ⟨C, hC⟩ := dvd_iff_le.mpr hle
  have hC1 : absNorm C = 1 := by
    rw [hC, map_mul, hPN] at hN
    exact (Nat.mul_eq_left (pow_ne_zero 2 hq.ne_zero)).mp hN
  rw [absNorm_eq_one_iff.mp hC1, mul_top] at hC
  exact (span_singleton_prime (by exact_mod_cast hq.ne_zero)).mp (hC ▸ hP.isPrime)

/-- Modulo an inert prime `Q = q 𝓞 K` with `q ≡ 3 (mod 4)`, the `q`-th power map on `𝓞 K ⧸ Q`
agrees with complex conjugation `σ`. -/
theorem idealQuotientMk_span_natCast_pow_eq_idealQuotientMk_apply_of_mod_four_eq_three {q : ℕ}
    (hq : q.Prime) (hq3 : q % 4 = 3)
    {F : Type*} [FunLike F (𝓞 K) (𝓞 K)] [RingHomClass F (𝓞 K) (𝓞 K)] {σ : F}
    (hσ : ∀ x : 𝓞 K, x ^ 4 = 1 → σ x = x ^ 3) (x : 𝓞 K) :
    (Ideal.Quotient.mk (span {(q : 𝓞 K)}) x) ^ q =
      Ideal.Quotient.mk (span {(q : 𝓞 K)}) (σ x) := by
  have : Fact q.Prime := ⟨hq⟩
  set Q := span {(q : 𝓞 K)}
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  have hint (c : ℤ) : (c : 𝓞 K ⧸ Q) ^ q = (c : 𝓞 K ⧸ Q) := by
    let φ : ZMod q →+* 𝓞 K ⧸ Q := ZMod.castHom dvd_rfl (𝓞 K ⧸ Q)
    have hc : (c : 𝓞 K ⧸ Q) = φ (c : ZMod q) := by simp [φ]
    rw [hc, ← map_pow, ZMod.pow_card]
  have hiq : (Ideal.Quotient.mk Q hζ.toInteger) ^ q =
      Ideal.Quotient.mk Q (σ hζ.toInteger) := by
    have h4 : (Ideal.Quotient.mk Q hζ.toInteger) ^ 4 = 1 := by
      rw [← map_pow, hζ.toInteger_isPrimitiveRoot.pow_eq_one, map_one]
    obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
    rw [hσ _ hζ.toInteger_isPrimitiveRoot.pow_eq_one, map_pow, hk, pow_add, pow_mul, h4,
      one_pow, one_mul]
  simp only [map_add, map_mul, map_intCast, add_pow_char, mul_pow, hint, hiq]

/-! ### The Gaussian integers in the complex plane -/

section Complex

variable {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {4} ℚ K] (ι : K →+* ℂ)

/-- **Complex embeddings send Gaussian integers into `ℤ + ℤ i`**: every complex embedding of
`ℚ(i)` sends `𝓞 K = ℤ[i]` into the Gaussian lattice `ℤ + ℤ i` of `ℂ`. The reverse inclusion is
`exists_apply_eq_intCast_add_intCast_mul_I_of_four`. -/
theorem exists_intCast_add_intCast_mul_I_eq_of_four (x : 𝓞 K) :
    ∃ a b : ℤ, (a + b * Complex.I : ℂ) = ι x := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  rcases hζ.apply_eq_I_or_eq_neg_I_of_four ι with h | h
  · exact ⟨a, b, by simp [← RingOfIntegers.coe_eq_algebraMap, hζ.coe_toInteger, h]⟩
  · exact ⟨a, -b, by simp [← RingOfIntegers.coe_eq_algebraMap, hζ.coe_toInteger, h]⟩

/-- Every point of the Gaussian lattice `ℤ + ℤ i` of `ℂ` is the image of an element of
`𝓞 K = ℤ[i]` under any complex embedding of `ℚ(i)`. -/
theorem exists_apply_eq_intCast_add_intCast_mul_I_of_four (a b : ℤ) :
    ∃ x : 𝓞 K, ι x = a + b * Complex.I := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  rcases hζ.apply_eq_I_or_eq_neg_I_of_four ι with h | h
  · exact ⟨a + b * hζ.toInteger, by simp [← RingOfIntegers.coe_eq_algebraMap, hζ.coe_toInteger, h]⟩
  · exact ⟨a - b * hζ.toInteger, by simp [← RingOfIntegers.coe_eq_algebraMap, hζ.coe_toInteger, h]⟩

/-- The square `|x|, |y| ≤ 1/2` lies in the Voronoi cell of `0` for the image of `𝓞 K = ℤ[i]`
under any complex embedding of `ℚ(i)`. -/
theorem norm_le_norm_add_apply_of_four {w : ℂ} (hre : |w.re| ≤ 1 / 2) (him : |w.im| ≤ 1 / 2)
    (b : 𝓞 K) : ‖w‖ ≤ ‖w + ι b‖ := by
  -- a real number within `1/2` of `0` is at least as close to `0` as to any integer
  have key {x : ℝ} (hx : |x| ≤ 1 / 2) (m : ℤ) : x ^ 2 ≤ (x + m) ^ 2 := by
    rw [abs_le] at hx
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
      nlinarith
    · simp
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  obtain ⟨m, n, hmn⟩ := exists_intCast_add_intCast_mul_I_eq_of_four ι b
  rw [← hmn, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    zero_add, add_zero]
  nlinarith [key hre m, key him n]

end Complex

end TauCeti
