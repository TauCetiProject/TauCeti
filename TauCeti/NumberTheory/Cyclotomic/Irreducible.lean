/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.FieldTheory.Kummer.Capelli
import TauCeti.FieldTheory.Minpoly.Lifts
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.CompatibleRoots
import TauCeti.RingTheory.RootsOfUnity.Eighth
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Irreducibility of the cyclotomic polynomial from the degree of a cyclotomic extension

Mathlib proves `[L : K] = φ n` for an `n`-th cyclotomic extension `L / K` once `Φ_n` is known to be
irreducible over `K` (`IsCyclotomicExtension.finrank`). This file records the converse: the degree
of `L / K` is always at most `φ n`, and as soon as it is at least `φ n` the polynomial `Φ_n` is
irreducible over `K`. That converse and Mathlib's forward direction give the equivalence
`IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient`.

## Main results

* `IsPrimitiveRoot.finrank_eq_natDegree_minpoly`: `[L : K]` is the degree of the minimal
  polynomial of any primitive `n`-th root of unity of `L`.
* `IsCyclotomicExtension.finrank_le_totient`: `[L : K] ≤ φ n`.
* `IsCyclotomicExtension.irreducible_cyclotomic_of_totient_le_finrank`: if `φ n ≤ [L : K]` then
  `Φ_n` is irreducible over `K`.
* `IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient`: `Φ_n` is irreducible over
  `K` if and only if `[L : K] = φ n`.
* `IsCyclotomicExtension.le_of_forall_not_isPrimitiveRoot`: if a `p ^ k`-th cyclotomic extension
  has no primitive `p ^ (a + 1)`-th root of unity, then `k ≤ a`.
* `IsCyclotomicExtension.isSquare_neg_one`: `-1` is a square in a fourth cyclotomic extension.
* `IsCyclotomicExtension.exists_isPrimitiveRoot_eight`: if `2` or `-2` is a square in `A`, a fourth
  cyclotomic extension of `A` that is a field contains a primitive eighth root of unity.
* `IsPrimitiveRoot.totient_le_finrank_mul_totient`: if `Φ_n` is irreducible over `K` and `F(μ_m)`
  contains a primitive `n`-th root of unity, then `φ(n) ≤ [F : K] * φ(m)`;
  `IsCyclotomicExtension.not_isPrimitiveRoot_of_finrank_mul_totient_lt` is the contrapositive.
* `IsCyclotomicExtension.finrank_eq_one_iff_exists_isPrimitiveRoot`: an `n`-th cyclotomic
  extension of `F` has degree `1` if and only if `F` contains a primitive `n`-th root of unity.
* `IsCyclotomicExtension.finrank_prime_pow_eq_pow_sub`: a `p ^ ν`-th cyclotomic extension of a
  field whose `p`-power roots of unity have maximal order `p ^ a` has degree `p ^ (ν - a)`, where
  `a ≥ 1`, and `a ≥ 2` if `p = 2`.
* `IsCyclotomicExtension.finrank_prime_pow_eq_finrank_mul_pow_sub`: for `ν ≥ k ≥ 1`, and `k ≥ 2` if
  `p = 2`, a `p ^ ν`-th cyclotomic extension of `F` has degree `[E : F] * p ^ (ν - a)`, where
  `E = F(μ_{p ^ k})` and `p ^ a` is the maximal order of its `p`-power roots of unity; here `ν - a`
  is read as `0` for `ν ≤ a`.
* `IsCyclotomicExtension.finrank_four_eq_one_iff`, `IsCyclotomicExtension.finrank_four_eq_two`: a
  fourth cyclotomic extension of `F` has degree `1` if `-1` is a square in `F`, and `2` otherwise.
* `TauCeti.not_isSquare_neg_one_of_irreducible_cyclotomic_eight_of_isSquare_two_or_neg_two`: if
  `Φ₈` is irreducible over `K` and `2` or `-2` is a square in an extension of `K` of degree less
  than `4`, then `-1` is not a square there.
* `irreducible_cyclotomic_of_coprime_finrank`: irreducibility is preserved by a base change
  whose `finrank` is coprime to `φ n`.
* `irreducible_cyclotomic_of_fieldRange_inf_adjoin_eq_bot`: irreducibility over `F` is preserved
  by an extension `K / F` with `K ∩ F(ζ_n) = F`.
* `Polynomial.irreducible_cyclotomic_prime_pow_of_prime`: every `p`-power cyclotomic polynomial
  is irreducible over the fraction field of an integrally closed domain in which `p` is prime.
* `irreducible_cyclotomic_prime_pow_ratPadic`: every `p`-power cyclotomic polynomial is
  irreducible over `ℚ_p`.

## References

This is the degree bookkeeping of Milne, *Algebraic Number Theory*, proof of Proposition 6.2, and
of Sharifi, *Algebraic Number Theory*, proof of Lemma 3.1.13, where the base field is `ℚ`.
For local cyclotomic irreducibility, see Serre, *Local Fields*, Chapter IV, §4; the proof uses
the Eisenstein irreducibility of `Φ_{p^n}(X + 1)` over `ℤ_p`,
`Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one`.
-/

public section

open Polynomial

/-- **The degree of a cyclotomic extension is that of a primitive root.** For an `n`-th cyclotomic
extension `L / K` and any primitive `n`-th root of unity `ζ ∈ L`, `[L : K]` is the degree of the
minimal polynomial of `ζ` over `K`: `L = K(ζ)` has the power basis `1, ζ, …`.

Source: Mathlib, proof of `IsCyclotomicExtension.finrank`. -/
theorem IsPrimitiveRoot.finrank_eq_natDegree_minpoly {n : ℕ} [NeZero n] {K L : Type*} [Field K]
    [CommRing L] [IsDomain L] [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) : Module.finrank K L = (minpoly K ζ).natDegree := by
  rw [(hζ.powerBasis K).finrank, IsPrimitiveRoot.powerBasis_dim]

namespace IsCyclotomicExtension

variable {n : ℕ} [NeZero n] (K : Type*) [Field K] (L : Type*) [CommRing L] [IsDomain L]
  [Algebra K L] [IsCyclotomicExtension {n} K L]

private theorem minpoly_zeta_dvd_cyclotomic : minpoly K (zeta n K L) ∣ cyclotomic n K :=
  -- A primitive `n`-th root of unity is a root of `Φ_n`.
  -- Mathlib's `IsPrimitiveRoot.minpoly_dvd_cyclotomic` does not apply here: it is stated over
  -- `ℤ`, needs the root to lie in `K` itself, and assumes `[CharZero K]`.
  have : NeZero (n : L) := IsCyclotomicExtension.neZero n K L
  minpoly.dvd K _ (aeval_zeta n K L)

/-- **The degree of a cyclotomic extension is at most `φ n`.**

The bound is unconditional: nothing is assumed about `cyclotomic n K`. That is what separates it
from Mathlib's `IsCyclotomicExtension.finrank`, which gives the sharper `[L : K] = φ n` but only
under `Irreducible (cyclotomic n K)`. Reach for this one when that irreducibility is unknown, or
is itself what is being proved.

Source: Milne, *Algebraic Number Theory*, proof of Prop. 6.2 ("we know `[ℚ[ζ] : ℚ] ≤ φ(p^r)`");
Sharifi, *Algebraic Number Theory*, proof of Lemma 3.1.13 ("`[ℚ(µ_{p^r}) : ℚ] ≤ deg Φ_{p^r}`"). -/
theorem finrank_le_totient : Module.finrank K L ≤ n.totient :=
  calc
    Module.finrank K L = (minpoly K (zeta n K L)).natDegree :=
      (zeta_spec n K L).finrank_eq_natDegree_minpoly
    _ ≤ (cyclotomic n K).natDegree :=
      natDegree_le_of_dvd (minpoly_zeta_dvd_cyclotomic K L) (cyclotomic_ne_zero n K)
    _ = n.totient := natDegree_cyclotomic n K

/-- **A cyclotomic extension of full degree has irreducible cyclotomic polynomial.** This is the
converse of Mathlib's `IsCyclotomicExtension.finrank`, and with it gives the equivalence
`irreducible_cyclotomic_iff_finrank_eq_totient`.

Source: Milne, *Algebraic Number Theory*, proof of Prop. 6.2 ("(3.34) implies
`[ℚ[ζ] : ℚ] ≥ φ(p^r)`. This proves (a)"); Sharifi, proof of Lemma 3.1.13 ("which forces
`[ℚ(µ_{p^r}) : ℚ] = p^{r−1}(p − 1)`"). -/
theorem irreducible_cyclotomic_of_totient_le_finrank (h : n.totient ≤ Module.finrank K L) :
    Irreducible (cyclotomic n K) := by
  have hint : IsIntegral K (zeta n K L) := (integral {n} K L).isIntegral _
  have hdeg : (cyclotomic n K).natDegree ≤ (minpoly K (zeta n K L)).natDegree := by
    rwa [natDegree_cyclotomic, ← (zeta_spec n K L).finrank_eq_natDegree_minpoly]
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (cyclotomic.monic n K)
    (minpoly_zeta_dvd_cyclotomic K L) hdeg]
  exact minpoly.irreducible hint

/-- **`Φ_n` is irreducible over `K` exactly when the cyclotomic extension has degree `φ n`.** The
forward direction is Mathlib's `IsCyclotomicExtension.finrank`; the converse is
`irreducible_cyclotomic_of_totient_le_finrank`.

Source: as for the two lemmas it combines. -/
theorem irreducible_cyclotomic_iff_finrank_eq_totient :
    Irreducible (cyclotomic n K) ↔ Module.finrank K L = n.totient :=
  ⟨IsCyclotomicExtension.finrank L, fun h ↦ irreducible_cyclotomic_of_totient_le_finrank K L h.ge⟩

/-- A `p ^ k`-th cyclotomic extension `B` of `A` contains a primitive `p ^ k`-th root of unity, so
if it has no primitive `p ^ (a + 1)`-th root of unity, then `k ≤ a`. -/
theorem le_of_forall_not_isPrimitiveRoot {p k : ℕ} (A : Type*) {B : Type*} [CommRing A]
    [CommRing B] [Nontrivial B] [Algebra A B] [IsCyclotomicExtension {p ^ k} A B] {a : ℕ}
    (hmax : ∀ ξ : B, ¬ IsPrimitiveRoot ξ (p ^ (a + 1))) : k ≤ a := by
  by_contra! hak
  rcases eq_or_ne p 0 with rfl | hp
  · exact hmax 0 (by simpa using IsPrimitiveRoot.zero)
  · obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot A B (Set.mem_singleton (p ^ k)) (pow_ne_zero k hp)
    exact hmax _ (hξ.pow (pow_pos (Nat.pos_of_ne_zero hp) k) (pow_sub_mul_pow p hak).symm)

/-- A `p`-th cyclotomic extension `B` of `A` contains a primitive `p`-th root of unity, so if it has
no primitive `p ^ (a + 1)`-th root of unity, then `a ≠ 0`. This is the hypothesis `a ≠ 0` of
`finrank_prime_pow_eq_pow_sub` for the base field `B`. -/
theorem ne_zero_of_forall_not_isPrimitiveRoot {p : ℕ} (A : Type*) {B : Type*} [CommRing A]
    [CommRing B] [Nontrivial B] [Algebra A B] [IsCyclotomicExtension {p} A B] {a : ℕ}
    (hmax : ∀ ξ : B, ¬ IsPrimitiveRoot ξ (p ^ (a + 1))) : a ≠ 0 :=
  have : IsCyclotomicExtension {p ^ 1} A B := by rwa [pow_one]
  Nat.one_le_iff_ne_zero.1 (le_of_forall_not_isPrimitiveRoot A hmax)

/-- A fourth cyclotomic extension `B` of `A` contains a primitive fourth root of unity, so if it has
no primitive `2 ^ (a + 1)`-th root of unity, then `2 ≤ a`. -/
theorem two_le_of_forall_not_isPrimitiveRoot (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsCyclotomicExtension {4} A B] {a : ℕ}
    (hmax : ∀ ξ : B, ¬ IsPrimitiveRoot ξ (2 ^ (a + 1))) : 2 ≤ a := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot A B (Set.mem_singleton 4) four_ne_zero
  have : Nontrivial B := nontrivial_of_ne ζ 1 (hζ.ne_one (by norm_num))
  have : IsCyclotomicExtension {2 ^ 2} A B := by rwa [show 2 ^ 2 = 4 by norm_num]
  exact le_of_forall_not_isPrimitiveRoot A hmax

/-- An `n`-th cyclotomic extension of `F` has degree `1` exactly when `F` contains a primitive
`n`-th root of unity. For `n = 0` both statements hold, as `0` is a primitive `0`-th root of
unity. -/
theorem finrank_eq_one_iff_exists_isPrimitiveRoot {n : ℕ} (F E : Type*) [Field F]
    [Field E] [Algebra F E] [IsCyclotomicExtension {n} F E] :
    Module.finrank F E = 1 ↔ ∃ ζ : F, IsPrimitiveRoot ζ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact iff_of_true (Algebra.finrank_eq_one_iff_bijective_algebraMap.2
      ⟨(algebraMap F E).injective, isCyclotomicExtension_zero_iff.1 ‹_›⟩) ⟨0, .zero⟩
  have : NeZero n := ⟨hn⟩
  have hζ := zeta_spec n F E
  refine ⟨fun h ↦ ?_, fun ⟨ξ, hξ⟩ ↦ ?_⟩
  · obtain ⟨ξ, hξ⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h).2 (zeta n F E)
    exact ⟨ξ, IsPrimitiveRoot.of_map_of_injective (hξ ▸ hζ) (algebraMap F E).injective⟩
  · rw [(hξ.map_of_injective (algebraMap F E).injective).finrank_eq_natDegree_minpoly,
      minpoly.eq_X_sub_C, natDegree_X_sub_C]

/-- **Degrees in the `p`-power cyclotomic tower.** Let `p` be a prime and `K` a field with a
primitive `p ^ a`-th but no primitive `p ^ (a + 1)`-th root of unity, where `a ≥ 1`, and `a ≥ 2` if
`p = 2`. Then a `p ^ ν`-th cyclotomic extension of `K` has degree `p ^ (ν - a)`, which is `1` for
`ν ≤ a`. For `p = 2` and `a = 1` this fails when `-2` is a square in `K`: the eighth roots of unity
then have degree `2` over `K`. -/
theorem finrank_prime_pow_eq_pow_sub {p : ℕ} (hp : p.Prime) {a ν : ℕ} {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ a)) (ha : a ≠ 0) (ha2 : p = 2 → a ≠ 1)
    (hmax : ∀ ξ : K, ¬ IsPrimitiveRoot ξ (p ^ (a + 1)))
    (L : Type*) [Field L] [Algebra K L] [IsCyclotomicExtension {p ^ ν} K L] :
    Module.finrank K L = p ^ (ν - a) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj := (algebraMap K L).injective
  -- A `p`-th root of `ζ` would be a primitive `p ^ (a + 1)`-th root of unity.
  have hroot (b : K) : b ^ p ≠ ζ := fun hb ↦ hmax b (.of_pow ha (hb ▸ hζ))
  obtain h | ⟨m, rfl⟩ := (le_total ν a).imp_right Nat.exists_eq_add_of_le
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, finrank_eq_one_iff_exists_isPrimitiveRoot (n := p ^ ν)]
    exact ⟨_, hζ.pow (pow_pos hp.pos a) (pow_sub_mul_pow p h).symm⟩
  · -- Some primitive `p ^ (a + m)`-th root of unity `η` of `L` is a `p ^ m`-th root of `ζ`.
    have hζL := hζ.map_of_injective hinj
    have hz := zeta_spec (p ^ (a + m)) K L
    have hzm := hz.pow (NeZero.pos _) (by rw [pow_add, mul_comm] : _ = p ^ m * p ^ a)
    obtain ⟨k, -, hk⟩ := hzm.eq_pow_of_pow_eq_one hζL.pow_eq_one
    have hcop : k.Coprime p := (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero ha) _ _).1 <|
      (hzm.pow_iff_coprime (pow_pos hp.pos a) k).1 (hk ▸ hζL)
    rw [(hz.pow_of_coprime k (hcop.pow_right _)).finrank_eq_natDegree_minpoly,
      ← minpoly.eq_of_irreducible_of_monic
        (hζ.irreducible_X_pow_prime_pow_sub_C hp ha2 hroot m) ?_
        (monic_X_pow_sub_C _ (pow_ne_zero _ hp.ne_zero)), natDegree_X_pow_sub_C,
      Nat.add_sub_cancel_left]
    rw [map_sub, map_pow, aeval_X, aeval_C, ← hk, sub_eq_zero, ← pow_mul, ← pow_mul, mul_comm]

/-- **Degrees in the `p`-power cyclotomic tower over `F(μ_{p ^ k})`.** Let `p` be a prime, `k ≥ 1`,
and `k ≥ 2` if `p = 2`, and let `E` be a `p ^ k`-th cyclotomic extension of a field `F`, with a
primitive `p ^ a`-th but no primitive `p ^ (a + 1)`-th root of unity. For `ν ≥ k`, a `p ^ ν`-th
cyclotomic extension of `F` has degree `[E : F] * p ^ (ν - a)`, which is `[E : F]` for `ν ≤ a`. -/
theorem finrank_prime_pow_eq_finrank_mul_pow_sub {p : ℕ} (hp : p.Prime) {k a ν : ℕ} (hk : k ≠ 0)
    (hk2 : p = 2 → k ≠ 1) (hkν : k ≤ ν) {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]
    [IsCyclotomicExtension {p ^ k} F E] {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ a))
    (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (p ^ (a + 1)))
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {p ^ ν} F L] :
    Module.finrank F L = Module.finrank F E * p ^ (ν - a) := by
  have hka : k ≤ a := le_of_forall_not_isPrimitiveRoot F hmax
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero ((p ^ ν : ℕ) : E) := by
    have h := IsCyclotomicExtension.neZero (p ^ k) F E
    rw [Nat.cast_pow] at h ⊢
    have : NeZero (p : E) := ⟨fun h0 ↦ h.out (by rw [h0, zero_pow hk])⟩
    infer_instance
  -- The field `E(μ_{p ^ ν})` is a `p ^ ν`-th cyclotomic extension of `F`.
  let M := CyclotomicField (p ^ ν) E
  have : IsCyclotomicExtension {p ^ ν} E M := CyclotomicField.isCyclotomicExtension _ _
  have : IsCyclotomicExtension {p ^ ν} F M := by
    have := IsCyclotomicExtension.trans {p ^ k} {p ^ ν} F E M (algebraMap E M).injective
    rwa [Set.union_comm, ← IsCyclotomicExtension.iff_union_of_dvd] at this
    exact ⟨_, rfl, NeZero.ne _, pow_dvd_pow p hkν⟩
  rw [(algEquiv {p ^ ν} F L M).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank F E M,
    finrank_prime_pow_eq_pow_sub (ν := ν) hp hζ (by omega) (by grind) hmax M]

/-- In a fourth cyclotomic extension `B` of `A` without zero divisors, `-1` is the square of a
primitive fourth root of unity. -/
theorem isSquare_neg_one (A B : Type*) [CommRing A] [CommRing B] [NoZeroDivisors B] [Algebra A B]
    [IsCyclotomicExtension {4} A B] : IsSquare (-1 : B) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot A B (Set.mem_singleton 4) four_ne_zero
  exact ⟨ζ, by rw [← sq, hζ.sq_eq_neg_one]⟩

/-- If `2` or `-2` is a square in `A`, a fourth cyclotomic extension `B` of `A` that is a field
contains a primitive eighth root of unity. -/
theorem exists_isPrimitiveRoot_eight {A : Type*} (B : Type*) [CommRing A] [Field B] [Algebra A B]
    [IsCyclotomicExtension {4} A B] (h : IsSquare (2 : A) ∨ IsSquare (-2 : A)) :
    ∃ ζ : B, IsPrimitiveRoot ζ 8 := by
  have h4 := (zeta_spec 4 A B).neZero'
  have : NeZero (2 : B) := ⟨fun h0 ↦ h4.out (by push_cast; linear_combination 2 * h0)⟩
  exact TauCeti.exists_isPrimitiveRoot_eight (isSquare_neg_one A B) <|
    h.imp (fun h ↦ by simpa only [map_ofNat] using h.map (algebraMap A B))
      (fun h ↦ by simpa only [map_neg, map_ofNat] using h.map (algebraMap A B))

/-- Let `F / K` be a finite extension and `Φ_n` irreducible over `K`. If an `m`-th cyclotomic
extension of `F` contains a primitive `n`-th root of unity, then `φ(n) ≤ [F : K] * φ(m)`: such a
root has degree `φ(n)` over `K`. -/
theorem _root_.IsPrimitiveRoot.totient_le_finrank_mul_totient {K F E : Type*} [Field K] [Field F]
    [Field E] [Algebra K F] [FiniteDimensional K F] [Algebra F E] {m n : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} F E] {ξ : E} (hξ : IsPrimitiveRoot ξ n)
    (hirr : Irreducible (cyclotomic n K)) : n.totient ≤ Module.finrank K F * m.totient := by
  let _ : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F E := .of_algebraMap_eq' rfl
  have : FiniteDimensional F E := finiteDimensional {m} F E
  have : FiniteDimensional K E := .trans K F E
  have hle : n.totient ≤ Module.finrank K E := by
    simpa only [Nat.lcm_self] using
      hξ.lcm_totient_le_finrank hξ (by simpa only [Nat.lcm_self] using hirr)
  rw [← Module.finrank_mul_finrank K F E] at hle
  exact hle.trans (Nat.mul_le_mul_left _ (finrank_le_totient F E))

/-- Let `F / K` be a finite extension and `Φ_n` irreducible over `K`. If `[F : K] * φ(m) < φ(n)`, an
`m`-th cyclotomic extension of `F` contains no primitive `n`-th root of unity. -/
theorem not_isPrimitiveRoot_of_finrank_mul_totient_lt {K F : Type*} [Field K] [Field F]
    [Algebra K F] [FiniteDimensional K F] {m n : ℕ} [NeZero m]
    (hirr : Irreducible (cyclotomic n K)) (h : Module.finrank K F * m.totient < n.totient)
    (E : Type*) [Field E] [Algebra F E] [IsCyclotomicExtension {m} F E] (ξ : E) :
    ¬ IsPrimitiveRoot ξ n :=
  fun hξ ↦ (hξ.totient_le_finrank_mul_totient hirr).not_gt h

/-- The fourth roots of unity lie in `F` exactly when `-1` is a square there: a fourth cyclotomic
extension of `F` has degree `1` exactly when `-1` is a square in `F`. -/
theorem finrank_four_eq_one_iff (F E : Type*) [Field F] [Field E] [Algebra F E]
    [IsCyclotomicExtension {4} F E] : Module.finrank F E = 1 ↔ IsSquare (-1 : F) := by
  rw [finrank_eq_one_iff_exists_isPrimitiveRoot (n := 4)]
  refine ⟨fun ⟨ζ, hζ⟩ ↦ ⟨ζ, by rw [← sq, hζ.sq_eq_neg_one]⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  have : NeZero (2 : F) := by
    have := IsCyclotomicExtension.neZero' 4 F E
    exact ⟨fun h ↦ this.out (by push_cast; linear_combination 2 * h)⟩
  exact ⟨s, TauCeti.isPrimitiveRoot_four_of_sq_eq_neg_one (by rw [sq, ← hs])⟩

/-- If `-1` is not a square in `F`, a fourth cyclotomic extension of `F` is quadratic. -/
theorem finrank_four_eq_two {F : Type*} [Field F] (h : ¬ IsSquare (-1 : F)) (E : Type*) [Field E]
    [Algebra F E] [IsCyclotomicExtension {4} F E] : Module.finrank F E = 2 := by
  have : FiniteDimensional F E := finiteDimensional {4} F E
  have hle : Module.finrank F E ≤ 2 :=
    (finrank_le_totient (n := 4) F E).trans_eq (by decide)
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  have hne := mt (finrank_four_eq_one_iff F E).1 h
  omega

end IsCyclotomicExtension

/-- **Prime-power cyclotomic polynomials are irreducible over the fraction field of a ring in
which `p` is prime.** Let `R` be an integrally closed domain with fraction field `K`, in which the
rational prime `p` is a prime element (for instance `ℤ`, `ℤ_p`, or the integers of a finite
unramified extension of `ℚ_p`). Then `Φ_{p ^ n}` is irreducible over `K`.

Source: Serre, *Local Fields*, Chapter IV, §4; `Φ_{p ^ n}(X + 1)` is Eisenstein at `(p)` over `R`
(`Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one`), and Gauss's lemma
(`Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`) passes to `K`. -/
theorem Polynomial.irreducible_cyclotomic_prime_pow_of_prime {p : ℕ} [Fact p.Prime] {R : Type*}
    (K : Type*) [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hpR : Prime (p : R)) (n : ℕ) : Irreducible (cyclotomic (p ^ n) K) := by
  have := (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).2 (Field.toIsField K)
  -- `Φ_{p^n}(X + 1)` is irreducible over `R`, hence over its fraction field `K`; shift back.
  have h := (monic_cyclotomic_comp_X_add_one (R := R) _)
    |>.irreducible_iff_irreducible_map_fraction_map (K := K) |>.mp
      (irreducible_cyclotomic_prime_pow_comp_X_add_one p hpR n)
  rw [map_comp, map_cyclotomic] at h
  simpa [Polynomial.algEquivAevalXAddC, ← comp_eq_aeval, comp_assoc] using
    h.map (Polynomial.algEquivAevalXAddC (-(1 : K)))

namespace TauCeti

/-- The `p^n`-th cyclotomic polynomial is irreducible over `ℚ_p`. In particular, the local
cyclotomic extension generated by a primitive `p^n`-th root has degree `φ(p^n)`. -/
theorem irreducible_cyclotomic_prime_pow_ratPadic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (cyclotomic (p ^ n) ℚ_[p]) :=
  irreducible_cyclotomic_prime_pow_of_prime ℚ_[p] PadicInt.prime_p n

/-- Let `Φ₈` be irreducible over `K`, for instance `K = ℚ` or `K = ℚ_2`, and let `F / K` be an
extension of degree less than `4`. If `2` or `-2` is a square in `F`, then `-1` is not: `F` would
contain a primitive eighth root of unity, of degree `4` over `K`. -/
theorem not_isSquare_neg_one_of_irreducible_cyclotomic_eight_of_isSquare_two_or_neg_two
    {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]
    (hirr : Irreducible (cyclotomic (2 ^ 3) K)) (hF : Module.finrank K F < 4)
    (h : IsSquare (2 : F) ∨ IsSquare (-2 : F)) : ¬ IsSquare (-1 : F) := fun h1 ↦ by
  have h2 : IsUnit ((2 : ℕ) : K) := (separable_cyclotomic_iff (by norm_num)).1
    (separable_cyclotomic_of_irreducible hirr) 2 Nat.prime_two (by norm_num) (.inr (by norm_num))
  have : NeZero (2 : F) := ⟨by
    simpa only [Nat.cast_ofNat, map_ofNat] using (h2.map (algebraMap K F)).ne_zero⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : F, IsPrimitiveRoot ζ (2 ^ 3) := exists_isPrimitiveRoot_eight h1 h
  have hle := hζ.lcm_totient_le_finrank hζ (by simpa only [Nat.lcm_self] using hirr)
  rw [show (Nat.lcm (2 ^ 3) (2 ^ 3)).totient = 4 by decide] at hle
  exact hle.not_gt hF

section BaseChange

variable {n : ℕ} {F : Type*} [Field F]
  {K : Type*} [Field K] [Algebra F K]

/-- Irreducibility of `Φ_n` is preserved by a base change whose `finrank` is coprime to `φ(n)`.
This is useful for transporting cyclotomic irreducibility through extensions whose degrees have no
common factor with the cyclotomic degree. No assumption on the characteristic is needed: the proof
only uses that `Φ_n` is monic of degree `φ(n)`. No finite-dimensionality assumption on
`K / F` is needed. If the extension is infinite-dimensional, its `finrank` is zero, so the
coprimality assumption forces `φ(n) = 1`.

Source: the linear-disjointness theory in Lang, *Algebra*, revised third edition, Chapter VIII,
§3. -/
theorem irreducible_cyclotomic_of_coprime_finrank
    (hirr : Irreducible (cyclotomic n F))
    (hcop : n.totient.Coprime (Module.finrank F K)) :
    Irreducible (cyclotomic n K) := by
  -- Adjoin a root `α` of `Φ_n` to `F` and to `K` inside an algebraic closure of `K`.
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (cyclotomic n F)
    (degree_pos_of_irreducible hirr).ne'
  have hαK : aeval α (cyclotomic n K) = 0 := by
    rwa [← map_cyclotomic n (algebraMap F K), aeval_map_algebraMap]
  have hintF : IsIntegral F α := ⟨_, cyclotomic.monic n F, hα⟩
  have hintK : IsIntegral K α := ⟨_, cyclotomic.monic n K, hαK⟩
  let M := IntermediateField.adjoin F ({α} : Set (AlgebraicClosure K))
  let L := IntermediateField.adjoin K ({α} : Set (AlgebraicClosure K))
  have hMfin : Module.finrank F M = n.totient := by
    rw [IntermediateField.adjoin.finrank hintF,
      ← minpoly.eq_of_irreducible_of_monic hirr hα (cyclotomic.monic n F), natDegree_cyclotomic]
  -- `F(α)` has degree `φ(n)`, coprime to `[K : F]`, so it is linearly disjoint from `K` and
  -- `K(α)` still has degree `φ(n)` over `K`.
  have hdis : M.LinearDisjoint K :=
    IntermediateField.LinearDisjoint.of_finrank_coprime (hMfin ▸ hcop)
  have hMle : M ≤ L.restrictScalars F := by
    dsimp only [M, L]
    rw [IntermediateField.adjoin_le_iff]
    exact fun _ hx ↦ IntermediateField.subset_adjoin K _ hx
  have hadj : IntermediateField.adjoin K (M : Set (AlgebraicClosure K)) = L := by
    dsimp only [L]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      exact fun x hx ↦ hMle hx
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      apply IntermediateField.subset_adjoin K (M : Set (AlgebraicClosure K))
      dsimp only [M]
      exact IntermediateField.subset_adjoin F _ (Set.mem_singleton x)
  have : FiniteDimensional F M := IntermediateField.adjoin.finiteDimensional hintF
  have hrank := hdis.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hintK
  rw [hadj, ← Module.finrank_eq_rank' K L, ← Module.finrank_eq_rank' F M] at hrank
  have hLfin : Module.finrank K L = n.totient := by
    rw [← hMfin]
    exact_mod_cast hrank
  -- Hence the minimal polynomial of `α` over `K` is a monic factor of `Φ_n` of full degree.
  have hdeg : (cyclotomic n K).natDegree ≤ (minpoly K α).natDegree := by
    rw [natDegree_cyclotomic, ← hLfin, IntermediateField.adjoin.finrank hintK]
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintK) (cyclotomic.monic n K)
    (minpoly.dvd K α hαK) hdeg]
  exact minpoly.irreducible hintK

/-- **Irreducibility of `Φ_n` over a field that meets `F(ζ_n)` in `F`.** Let `K / F` be a field
extension, both inside a field `Ω` that contains a primitive `n`-th root of unity `ζ`. If `Φ_n` is
irreducible over `F` and `K ∩ F(ζ) = F`, then `Φ_n` is irreducible over `K`. The extension `K / F`
may be infinite. -/
theorem irreducible_cyclotomic_of_fieldRange_inf_adjoin_eq_bot {Ω : Type*} [Field Ω] [Algebra F Ω]
    [Algebra K Ω] [IsScalarTower F K Ω] (hirr : Irreducible (cyclotomic n F)) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ n)
    (h : (IsScalarTower.toAlgHom F K Ω).fieldRange ⊓ IntermediateField.adjoin F {ζ} = ⊥) :
    Irreducible (cyclotomic n K) := by
  have : NeZero n := ⟨ne_zero_of_irreducible_cyclotomic hirr⟩
  have hΩ : (cyclotomic n Ω).IsRoot ζ := hζ.isRoot_cyclotomic (NeZero.pos n)
  have hF : aeval ζ (cyclotomic n F) = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  have hK : aeval ζ (cyclotomic n K) = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  have hint : IsIntegral K ζ := ⟨_, cyclotomic.monic n K, hK⟩
  -- The coefficients of `minpoly K ζ` lie in `F(ζ)` and in `K`, hence in `F`.
  have hF' : minpoly K ζ ∈ lifts (algebraMap F K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    have hmem : algebraMap K Ω ((minpoly K ζ).coeff i) ∈
        (IsScalarTower.toAlgHom F K Ω).fieldRange ⊓ IntermediateField.adjoin F {ζ} :=
      ⟨⟨_, rfl⟩, (hζ.isOfFinOrder (NeZero.ne n)).algebraMap_coeff_minpoly_mem
        (IntermediateField.mem_adjoin_simple_self F ζ) i⟩
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, (algebraMap K Ω).injective (by rw [← hc, ← IsScalarTower.algebraMap_apply])⟩
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hF'
  have hqζ : aeval ζ q = 0 := by
    rw [← aeval_map_algebraMap K, hq, minpoly.aeval]
  have hle : cyclotomic n K ∣ minpoly K ζ := by -- `Φ_n` is the minimal polynomial over `F`.
    rw [← hq, ← map_cyclotomic n (algebraMap F K),
      minpoly.eq_of_irreducible_of_monic hirr hF (cyclotomic.monic n F)]
    exact Polynomial.map_dvd _ (minpoly.dvd F ζ hqζ)
  rw [← eq_of_monic_of_associated (minpoly.monic hint) (cyclotomic.monic n K)
    (associated_of_dvd_dvd (minpoly.dvd K ζ hK) hle)]
  exact minpoly.irreducible hint

end BaseChange

end TauCeti
