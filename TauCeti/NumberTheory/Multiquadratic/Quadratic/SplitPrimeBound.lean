/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.FieldTheory.Trace
import TauCeti.NumberTheory.DirichletCharacter.ArithmeticFunction
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Internal.QuadraticIntegralBasis
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Small split primes in imaginary quadratic fields

Let `K` be an imaginary quadratic field, given as a number field of degree two over `ℚ` with
`NumberField.discr K < 0`; write `d = |disc K|`, `h` for its class number and `χ` for its
quadratic character `χ_D`. A small class group forces small primes to be inert:

`d ≤ 4 p ^ h` for every prime `p` that splits in `K`.

Indeed, if `𝔭` is a prime of norm `p` above a split prime, then `𝔭 ^ h = (z)` is principal, and
`z` is not rational: otherwise `p` would divide the integer `z`, and the conjugate prime `𝔮 ≠ 𝔭`
above `p` would contain `𝔭 ^ h`. A non-rational algebraic integer `z` of `K` has norm at least
`d / 4`, because the order `ℤ[z]` has discriminant `tr(z)² - 4 N(z) < 0`, a square multiple of
`disc K`. Hence `4 p ^ h = 4 N(z) ≥ d`.

Consequently, below `(d / 4) ^ (1 / h)` the character `χ` agrees with Liouville's function `λ` at
integers prime to `d`: every prime factor of such an integer is unramified and too small to split,
so it is inert, and `χ` and `λ` are completely multiplicative.

These two facts are where the class number enters Goldfeld's effective lower bound for `h`, as
made quantitative by Oesterlé: on an initial segment of length `(d / 4) ^ (1 / h)` the
`L`-function of `χ` looks like the Dirichlet series of `λ`.

## Main results

All in the namespace `TauCeti.Multiquadratic`:

* `abs_discr_le_four_mul_norm`: a non-rational algebraic integer `z` of an imaginary quadratic
  field satisfies `|disc K| ≤ 4 N(z)`.
* `natAbs_discr_le_four_mul_pow_classNumber_of_absNorm_eq`: if a prime `p ∤ disc K` is the norm
  of an ideal of `𝓞 K`, then `d ≤ 4 p ^ h`.
* `natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one`:
  the same bound for every prime `p` with `χ(p) = 1`.
* `fundamentalDiscriminantChar_discr_eq_liouville`: if `4 n ^ h < d` and `n` is prime to `d`,
  then `χ(n) = λ(n)`.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1984/85), Astérisque 121–122, §1.4, p. 312, and §3.5, p. 318.
-/

public section

open Ideal Module NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K]

/-- **Non-rational integers of an imaginary quadratic field have norm at least `|disc K| / 4`.**
If `K` has degree two over `ℚ` and negative discriminant, and `z ∈ 𝓞 K` is not rational, then
`|disc K| ≤ 4 N(z)`. The order `ℤ[z]` has discriminant `tr(z)² - 4 N(z)`, which is at most
`-|disc K|`. -/
theorem abs_discr_le_four_mul_norm (hK : finrank ℚ K = 2) (hD : discr K < 0) {z : 𝓞 K}
    (hz : (z : K) ∉ (algebraMap ℚ K).range) :
    |discr K| ≤ 4 * Algebra.norm ℤ z := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨b, hb, hbint⟩ :=
    Internal.exists_basis_eq_one_self_of_notMem_range_of_isIntegral hK hz z.isIntegral_coe
  have hle := abs_discr_le_of_basis_isIntegral b hbint
  rw [hb, TauCeti.Algebra.discr_one_elem_eq_trace_sq_sub_four_mul_norm] at hle
  set t := Algebra.trace ℚ K z
  -- The norm of `2 z - tr(z)` is `4 N(z) - tr(z)²`, and norms are nonnegative since `K` is
  -- imaginary.
  have hpos : 0 ≤ 4 * Algebra.norm ℚ (z : K) - t ^ 2 := by
    obtain ⟨θ, d, hmin, hgen, -⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
    have hd : d < 0 := (isTotallyComplex_iff_neg_of_minpoly_eq_X_sq_sub_C hmin hgen).mp
      (IsTotallyComplex.of_discr_lt_zero hD hK)
    have hnorm : Algebra.norm ℚ (algebraMap ℚ K (-t) + algebraMap ℚ K 2 * (z : K)) =
        4 * Algebra.norm ℚ (z : K) - t ^ 2 := by
      rw [Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul]
      ring
    rw [← hnorm]
    rcases eq_or_ne (algebraMap ℚ K (-t) + algebraMap ℚ K 2 * (z : K)) 0 with h0 | h0
    · rw [h0, Algebra.norm_zero]
    · exact (norm_pos_of_radicand_neg hmin hgen hd h0).le
  rw [abs_sub_comm, abs_of_nonneg hpos] at hle
  have hq : |(discr K : ℚ)| ≤ ((4 * Algebra.norm ℤ z : ℤ) : ℚ) := by
    push_cast
    rw [Algebra.coe_norm_int]
    linarith [sq_nonneg t]
  exact_mod_cast hq

/-- The conjugate prime `𝔮 ≠ 𝔭` above a split prime `p` does not contain `𝔭 ^ h`, so a generator
of `𝔭 ^ h` is not rational, and `|disc K| ≤ 4 N(𝔭) ^ h`. -/
private theorem natAbs_discr_le_four_mul_absNorm_pow_classNumber (hK : finrank ℚ K = 2)
    (hD : discr K < 0) {p : ℕ} (hp : p.Prime) {𝔭 𝔮 : Ideal (𝓞 K)} [h𝔭 : 𝔭.IsPrime]
    [h𝔮 : 𝔮.IsPrime] (hne : 𝔭 ≠ 𝔮) (hp𝔭𝔮 : span {(p : 𝓞 K)} = 𝔭 * 𝔮) :
    (discr K).natAbs ≤ 4 * absNorm 𝔭 ^ classNumber K := by
  have hprinc : (𝔭 ^ classNumber K).IsPrincipal := by
    simpa [classNumber, Nat.card_eq_fintype_card] using isPrincipal_pow_natCard_classGroup 𝔭
  set z := Submodule.IsPrincipal.generator (𝔭 ^ classNumber K)
  have hspan : span {z} = 𝔭 ^ classNumber K := span_singleton_generator _
  have hz : (z : K) ∉ (algebraMap ℚ K).range := by
    intro hmem
    obtain ⟨n, hn⟩ := RingOfIntegers.exists_intCast_eq_of_coe_mem_range hmem
    have hn𝔭 : (n : 𝓞 K) ∈ 𝔭 := by
      refine Ideal.pow_le_self (classNumber_ne_zero K) ?_
      rw [hn, ← hspan]
      exact mem_span_singleton_self z
    have hp𝔭 : (p : 𝓞 K) ∈ 𝔭 := by
      refine mul_le_left (I := 𝔭) (J := 𝔮) ?_
      rw [← hp𝔭𝔮]
      exact mem_span_singleton_self _
    -- `p` divides `n`, since otherwise `1 ∈ 𝔭`.
    have hpn : (p : ℤ) ∣ n := by
      by_contra hpn
      obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpn).map
        (Int.castRingHom (𝓞 K))
      refine h𝔭.ne_top ((eq_top_iff_one _).mpr ?_)
      rw [← hab]
      simp only [eq_intCast, Int.cast_natCast]
      exact add_mem (mul_mem_left _ _ hp𝔭) (mul_mem_left _ _ hn𝔭)
    -- Hence `𝔭 ^ h = (n) ⊆ (p) ⊆ 𝔮`, so `𝔭 ⊆ 𝔮`, and the nonzero prime `𝔭` is maximal.
    have hle : 𝔭 ^ classNumber K ≤ 𝔮 := by
      rw [← hspan, ← hn, span_singleton_le_iff_mem]
      refine mul_le_right (I := 𝔭) (J := 𝔮) ?_
      rw [← hp𝔭𝔮, mem_span_singleton]
      exact_mod_cast (Int.cast_dvd_cast (α := 𝓞 K) _ _ hpn)
    have h𝔭0 : 𝔭 ≠ ⊥ := by
      rintro rfl
      rw [bot_mul, span_singleton_eq_bot] at hp𝔭𝔮
      exact hp.ne_zero (by exact_mod_cast hp𝔭𝔮)
    exact hne ((h𝔭.isMaximal h𝔭0).eq_of_le h𝔮.ne_top (h𝔮.le_of_pow_le hle))
  have hnorm := abs_discr_le_four_mul_norm hK hD hz
  have hN : Algebra.norm ℤ z = ((absNorm 𝔭 ^ classNumber K : ℕ) : ℤ) := by
    rw [← map_pow, ← hspan, absNorm_span_singleton, Int.natCast_natAbs,
      abs_of_nonneg (by linarith [abs_nonneg (discr K)])]
  rw [hN, ← Int.natCast_natAbs] at hnorm
  exact_mod_cast hnorm

/-- **Split primes are at least `(|disc K| / 4) ^ (1 / h)`.** If `K` has degree two over `ℚ` and
negative discriminant, and `p` is a prime with `χ_D(p) = 1`, that is `p` splits in `K`, then
`|disc K| ≤ 4 p ^ h` with `h` the class number of `K`. -/
theorem natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one
    (hK : finrank ℚ K = 2) (hD : discr K < 0) (p : ℕ) [hp : Fact p.Prime]
    (h : fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) p = 1) :
    (discr K).natAbs ≤ 4 * p ^ classNumber K := by
  obtain ⟨𝔭, 𝔮, h𝔭, h𝔮, hne, hp𝔭𝔮⟩ :=
    exists_span_natCast_eq_mul_of_fundamentalDiscriminantChar_discr_eq_one hK p h
  -- The two primes above `p` have norms multiplying to `p ^ 2`, and neither norm is `1`.
  have hprod : absNorm 𝔭 * absNorm 𝔮 = p ^ 2 := by
    rw [← map_mul, ← hp𝔭𝔮, absNorm_span_natCast, RingOfIntegers.rank, hK]
  have h𝔭1 : absNorm 𝔭 ≠ 1 := absNorm_eq_one_iff.not.mpr h𝔭.ne_top
  have h𝔮1 : absNorm 𝔮 ≠ 1 := absNorm_eq_one_iff.not.mpr h𝔮.ne_top
  have h𝔭p : absNorm 𝔭 = p := by
    obtain ⟨k, hk, hk𝔭⟩ := (Nat.dvd_prime_pow hp.out).mp (Dvd.intro _ hprod)
    interval_cases k
    · exact absurd hk𝔭 (by simpa using h𝔭1)
    · simpa using hk𝔭
    · rw [hk𝔭] at hprod
      exact absurd (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) (hprod.trans (mul_one _).symm))
        h𝔮1
  simpa [h𝔭p] using natAbs_discr_le_four_mul_absNorm_pow_classNumber hK hD hp.out hne hp𝔭𝔮

/-- **The split-prime size bound.** If `K` has degree two over `ℚ` and negative discriminant, and
some ideal of `𝓞 K` has norm a prime `p` not dividing `disc K`, then `p` splits in `K` and
`|disc K| ≤ 4 p ^ h` with `h` the class number of `K`.

Both hypotheses on `K` are needed: the real field `ℚ(√13)` has class number one and the split
prime `3`, with `13 > 4 * 3`; the field `ℚ(∛2)` of degree three has discriminant `-108`, class
number one and a prime ideal of norm `5`. -/
theorem natAbs_discr_le_four_mul_pow_classNumber_of_absNorm_eq (hK : finrank ℚ K = 2)
    (hD : discr K < 0) {P : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hP : absNorm P = p)
    (hpD : ¬ (p : ℤ) ∣ discr K) :
    (discr K).natAbs ≤ 4 * p ^ classNumber K := by
  have : Fact p.Prime := ⟨hp⟩
  refine
    natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one hK hD p ?_
  rcases fundamentalDiscriminantChar_isQuadratic (isFundamentalDiscr_discr hK) p with
    h0 | h1 | hm1
  · exact absurd ((mem_ramifiedPrimes_iff_dvd_discr hp).mp
      ((fundamentalDiscriminantChar_discr_eq_zero_iff hK p).mp h0)) hpD
  · exact h1
  · -- An inert `p` generates a prime of norm `p ^ 2`, which would have to be `P`.
    have hprime := isPrime_span_natCast_of_fundamentalDiscriminantChar_discr_eq_neg_one hK p hm1
    have hle : span {(p : 𝓞 K)} ≤ P := by
      rw [span_singleton_le_iff_mem, ← hP]
      exact absNorm_mem P
    have hne : span {(p : 𝓞 K)} ≠ ⊥ := by
      rw [Ne, span_singleton_eq_bot]
      exact_mod_cast hp.ne_zero
    have hP1 : P ≠ ⊤ := fun h ↦ hp.ne_one (hP.symm.trans (absNorm_eq_one_iff.mpr h))
    have hnorm := congrArg absNorm ((hprime.isMaximal hne).eq_of_le hP1 hle)
    rw [absNorm_span_natCast, RingOfIntegers.rank, hK, hP] at hnorm
    exact absurd hnorm (by nlinarith [hp.two_le])

/-- **The quadratic character agrees with Liouville's function on small integers.** If `K` has
degree two over `ℚ` and negative discriminant, `n` is prime to `d = |disc K|` and
`4 n ^ h < d`, that is `n < (d / 4) ^ (1 / h)` with `h` the class number of `K`, then
`χ_D(n) = λ(n)`. Every prime factor of `n` is unramified, and too small to split by
`natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one`, so `χ_D` is
`-1` there.

Coprimality is needed: `χ_D` vanishes at the primes dividing `d`, where `λ` is `-1`. -/
theorem fundamentalDiscriminantChar_discr_eq_liouville (hK : finrank ℚ K = 2) (hD : discr K < 0)
    {n : ℕ} (hn : 4 * n ^ classNumber K < (discr K).natAbs)
    (hcop : n.Coprime (discr K).natAbs) :
    fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) n =
      ArithmeticFunction.liouville n := by
  set χ := fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := abs_discr_gt_two (K := K) (by omega)
    rw [Nat.coprime_zero_left] at hcop
    rw [← Int.natCast_natAbs, hcop] at this
    norm_num at this
  rw [χ.apply_eq_toArithmeticFunction_apply hn0]
  refine (χ.isCompletelyMultiplicative_toArithmeticFunction.apply_eq_liouville
    fun q hq hqn ↦ ?_).trans Int.cast_id
  have : Fact q.Prime := ⟨hq⟩
  rw [← χ.apply_eq_toArithmeticFunction_apply hq.ne_zero]
  rcases fundamentalDiscriminantChar_isQuadratic (isFundamentalDiscr_discr hK) q with
    h0 | h1 | hm1
  · -- `q` divides both `n` and `d`.
    have hqD := (mem_ramifiedPrimes_iff_dvd_discr hq).mp
      ((fundamentalDiscriminantChar_discr_eq_zero_iff hK q).mp h0)
    exact absurd (Nat.Coprime.coprime_dvd_left hqn hcop)
      (Nat.not_coprime_of_dvd_of_dvd hq.one_lt dvd_rfl (Int.natCast_dvd.mp hqD))
  · -- `q ≤ n` is too small to split.
    have hsplit :=
      natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one hK hD q
        h1
    have hqn' := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn) (classNumber K)
    omega
  · exact hm1

end TauCeti.Multiquadratic
