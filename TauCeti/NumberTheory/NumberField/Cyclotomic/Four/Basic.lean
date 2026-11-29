/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.Ideal.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Norm
public import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Invariants
public import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion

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
* `IsPrimitiveRoot.minpoly_toInteger_eq_X_sq_add_one`: the minimal polynomial of `i` is
  `X² + 1`, the hypothesis of the `GaussianRationals` API, which
  `GaussianRationals.minpoly_eq_X_sq_sub_C` converts to the `X² - C d` form of the
  quadratic-field API;
* `IsPrimitiveRoot.apply_intCast_add_intCast_mul_toInteger_of_four`: any ring-homomorphism-like
  map `σ` of `ℤ[i]` cubing the fourth roots of unity sends `a + b i` to `a - b i`;
* `IsPrimitiveRoot.map_coe_intCast_add_intCast_mul_toInteger_of_four`: any ring homomorphism
  `τ : K →+* L` sends `(a + b i : 𝓞 K)` to `a + b * τ ζ`;
* `IsPrimitiveRoot.norm_intCast_add_intCast_mul_toInteger_of_four`: the norm of `a + b i` is
  `a² + b²`;
* `IsPrimitiveRoot.odd_norm_intCast_add_intCast_mul_toInteger_iff_of_four`: the norm of `a + b i`
  is odd exactly when `a + b` is;
* `IsPrimitiveRoot.isUnit_intCast_add_intCast_mul_toInteger_iff_of_four`: `a + b i` is a unit
  exactly when `a² + b² = 1`;
* `TauCeti.finrank_eq_two_of_isCyclotomicExtension_four`: `[K : ℚ] = 2`;
* `TauCeti.isTotallyComplex_four`, `TauCeti.subsingleton_infinitePlace_four`,
  `TauCeti.complexPlaceFour`: `K` is totally complex with a unique (complex) infinite place;
* `TauCeti.isPrincipalIdealRing_ringOfIntegers_four`, `TauCeti.classNumber_eq_one_four`: `ℤ[i]` is
  a principal ideal domain, so `ℚ(i)` has class number `1`;
* `TauCeti.units_pow_four_eq_one_four`, `TauCeti.map_coe_unit_pow_four_eq_one_four`: every unit of
  `ℤ[i]` (and its image under any multiplicative homomorphism out of `ℚ(i)`) is a fourth root of
  unity;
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

end TauCeti

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] [NumberField K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4)
include hζ

/-- The minimal polynomial over `ℤ` of a primitive fourth root of unity `i ∈ 𝓞 K` is `X² + 1`.
This is the minimal-polynomial hypothesis of the `GaussianRationals` API;
`GaussianRationals.minpoly_eq_X_sq_sub_C` converts it to the `X² - C d` form taken by the
quadratic-field lemmas such as `TauCeti.NumberField.norm_int_add_mul_gen`. -/
theorem minpoly_toInteger_eq_X_sq_add_one : minpoly ℤ hζ.toInteger = X ^ 2 + 1 := by
  have h : minpoly ℤ ζ = X ^ 2 + 1 := by
    rw [← cyclotomic_eq_minpoly hζ (by norm_num), show (4 : ℕ) = 2 ^ (1 + 1) by norm_num,
      cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  -- The image of `hζ.toInteger` in `K` is `ζ` by definition (`IsPrimitiveRoot.coe_toInteger`).
  rw [← RingOfIntegers.minpoly_coe]
  exact h

omit [NumberField K] in
/-- Any ring-homomorphism-like map `σ` of `𝓞 K = ℤ[i]` that cubes the fourth roots of unity sends
`a + b i` to `a - b i`. -/
theorem apply_intCast_add_intCast_mul_toInteger_of_four
    {F : Type*} [FunLike F (𝓞 K) (𝓞 K)] [RingHomClass F (𝓞 K) (𝓞 K)] {σ : F}
    (hσ : ∀ x : 𝓞 K, x ^ 4 = 1 → σ x = x ^ 3) (a b : ℤ) :
    σ ((a : 𝓞 K) + b * hζ.toInteger) = (a : 𝓞 K) - b * hζ.toInteger := by
  have hsq := hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one
  rw [map_add, map_mul, map_intCast, map_intCast, hσ _ hζ.toInteger_isPrimitiveRoot.pow_eq_one]
  linear_combination ((b : 𝓞 K) * hζ.toInteger) * hsq

omit [NumberField K] in
/-- Any ring homomorphism `τ : K →+* L` maps `(a + b * i : 𝓞 K)` to `a + b * τ ζ`. -/
theorem map_coe_intCast_add_intCast_mul_toInteger_of_four {L : Type*} [Ring L]
    (τ : K →+* L) (a b : ℤ) :
    τ (((a : 𝓞 K) + b * hζ.toInteger : 𝓞 K) : K) = a + b * τ ζ := by
  simp [RingOfIntegers.coe_eq_algebraMap, hζ.coe_toInteger]

variable [IsCyclotomicExtension {4} ℚ K]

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

end IsPrimitiveRoot

namespace TauCeti

/-- The fourth cyclotomic field `ℚ(i)` has degree `2` over `ℚ`. -/
theorem finrank_eq_two_of_isCyclotomicExtension_four
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {4} ℚ K] :
    Module.finrank ℚ K = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank 4 K]
  decide

/-- A fourth cyclotomic extension of `ℚ` is totally complex. -/
instance isTotallyComplex_four {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {4} ℚ K] : IsTotallyComplex K :=
  IsCyclotomicExtension.Rat.isTotallyComplex K (n := 4) (by decide)

/-- A fourth cyclotomic extension of `ℚ` has a unique infinite place. -/
instance subsingleton_infinitePlace_four {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] : Subsingleton (InfinitePlace K) :=
  InfinitePlace.subsingleton_of_finrank_eq_two
    (finrank_eq_two_of_isCyclotomicExtension_four (K := K))

/-- The unique complex infinite place of a fourth cyclotomic extension of `ℚ`. -/
noncomputable def complexPlaceFour (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] : {w : InfinitePlace K // w.IsComplex} :=
  ⟨Classical.arbitrary (InfinitePlace K), IsTotallyComplex.isComplex _⟩

/-- Every unit of `𝓞 K = ℤ[i]` is a fourth root of unity (`±1` or `±i`). -/
theorem units_pow_four_eq_one_four {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {4} ℚ K] (u : (𝓞 K)ˣ) : u ^ 4 = 1 := by
  have := IsCyclotomicExtension.numberField {4} ℚ K
  have hrank : Units.rank K = 0 :=
    Units.rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two K
      (finrank_eq_two_of_isCyclotomicExtension_four (K := K))
  have htor : Units.torsionOrder K = 4 := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 4)]
    decide
  simpa [htor] using NumberField.Units.pow_torsionOrder_eq_one_of_rank_eq_zero hrank u

/-- Any multiplicative homomorphism out of `ℚ(i)` maps every unit of `ℤ[i]` to a fourth root of
unity. -/
theorem map_coe_unit_pow_four_eq_one_four {K L : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {4} ℚ K] [Monoid L] {M : Type*} [FunLike M K L]
    [MonoidHomClass M K L] (φ : M) (u : (𝓞 K)ˣ) :
    φ ((u : 𝓞 K) : K) ^ 4 = 1 := by
  rw [← map_pow, RingOfIntegers.coe_eq_algebraMap, ← map_pow, ← Units.val_pow_eq_pow_val,
    units_pow_four_eq_one_four u, Units.val_one, map_one, map_one]

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- **`ℤ[i]` is a principal ideal domain.** This is
`TauCeti.NumberField.GaussianRationals.isPrincipalIdealRing` at a primitive fourth root of
unity. -/
theorem isPrincipalIdealRing_ringOfIntegers_four : IsPrincipalIdealRing (𝓞 K) :=
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  NumberField.GaussianRationals.isPrincipalIdealRing hζ.minpoly_toInteger_eq_X_sq_add_one
    hζ.adjoin_toInteger_four

/-- The fourth cyclotomic field `ℚ(i)` has class number `1`. -/
theorem classNumber_eq_one_four : classNumber K = 1 :=
  classNumber_eq_one_iff.mpr (isPrincipalIdealRing_ringOfIntegers_four K)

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
norm `q`. Here `σ` is any ring homomorphism cubing the fourth roots of unity. -/
theorem exists_natCast_eq_mul_of_mod_four_ne_three {σ : 𝓞 K →+* 𝓞 K}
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

/-- The absolute norm of `x 𝓞 K` is the norm of `x`, which is nonnegative in `𝓞 K = ℤ[i]` as a
sum of two squares. -/
theorem natCast_absNorm_span_singleton_of_four (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℤ) = Algebra.norm ℤ x := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  rw [Ideal.absNorm_span_singleton, Int.natCast_natAbs, abs_eq_self]
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  rw [hζ.norm_intCast_add_intCast_mul_toInteger_of_four]
  positivity

end NumberField.RingOfIntegers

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

end TauCeti
