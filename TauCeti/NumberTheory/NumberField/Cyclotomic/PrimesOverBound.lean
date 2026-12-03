/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting

/-!
# Lower bounds on primes above a rational prime from roots of unity

Let `E` be a number field containing a primitive `m`-th root of unity `ζ`, and let `p` be a
rational prime not dividing `m`. In `K = ℚ(ζ) ⊆ E`, the cyclotomic splitting law
(`TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient`) relates the number of primes above
`p` to the multiplicative order of `p` modulo `m`, bounded above by the Carmichael function
`λ(m)`. Since every prime of `𝓞 K` above `p` extends to a prime of `𝓞 E` above `p`, we obtain
`φ(m) ≤ #(primesOver (p ℤ) (𝓞 E)) · λ(m)`.

In particular, if `E` contains primitive `m₁`-th and `m₂`-th roots of unity for coprime `m₁, m₂`
both satisfying `k · λ(mᵢ) < φ(mᵢ)`, then **every** rational prime `p` (ramified or not) has
strictly more than `k` primes of `𝓞 E` lying over it, and therefore avoids any finite set of at
most `k` prime ideals. Taking `m₁ = 80` and `m₂ = 63` shows that in any number field containing a
primitive `5040`-th root of unity, every rational prime has at least five primes lying over it.

## Main results

* `TauCeti.NumberField.totient_le_ncard_primesOver_mul_carmichael`: for `p ∤ m`,
  `φ(m) ≤ #(primesOver (p ℤ) (𝓞 E)) · λ(m)`.
* `TauCeti.NumberField.dvd_of_ncard_primesOver_mul_carmichael_lt_totient`: contrapositive —
  `#(primesOver (p ℤ) (𝓞 E)) · λ(m) < φ(m)` forces `p ∣ m`.
* `TauCeti.NumberField.lt_ncard_primesOver_of_coprime_carmichael_lt_totient`: coprime levels `m₁`,
  `m₂` with `k · λ(mᵢ) < φ(mᵢ)` force `k < #(primesOver (p ℤ) (𝓞 E))` for every prime `p`.
* `TauCeti.NumberField.exists_mem_primesOver_notMem_of_coprime_carmichael_lt_totient`: under the
  same hypotheses, every prime `p` has a prime of `𝓞 E` lying over it outside any finite set of
  size at most `k`.
* `TauCeti.NumberField.four_lt_ncard_primesOver_of_isPrimitiveRoot_5040`: when `E` contains a
  primitive `5040`-th root of unity, every rational prime has strictly more than `4` primes of
  `𝓞 E` lying over it.

## Provenance

Adapted and generalized from `New.GaloisRep.dvd_of_card_mul_carmichael_lt_totient` and
`New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne` in
`src/Lib/GaloisRep/Main/QuadraticStep.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Ideal NumberField
open scoped NumberField

namespace TauCeti.NumberField

variable {E : Type*} [Field E] [NumberField E]

/-- If a number field `E` contains a primitive `m`-th root of unity and `p` is a rational prime not
dividing `m`, then `φ(m) ≤ #(primesOver (p ℤ) (𝓞 E)) · λ(m)`, where `λ` is the Carmichael
function. -/
theorem totient_le_ncard_primesOver_mul_carmichael {m p : ℕ} [Fact p.Prime] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) (hpm : ¬ p ∣ m) :
    m.totient ≤ (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard * ArithmeticFunction.carmichael m := by
  have : NeZero m := ⟨by rintro rfl; exact hpm (dvd_zero p)⟩
  have hp : p.Prime := Fact.out
  let K : IntermediateField ℚ E := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {m} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension _
  obtain ⟨x, hx⟩ := ZMod.isUnit_prime_of_not_dvd hp hpm
  have h_order : orderOf (p : ZMod m) ≤ ArithmeticFunction.carmichael m := by
    rw [← hx, orderOf_units, ArithmeticFunction.carmichael_eq_exponent']
    exact Monoid.orderOf_le_exponent Monoid.ExponentExists.of_finite x
  have h_sum := ncard_primesOver_mul_orderOf_eq_totient (K := K) p hpm
  have h_fin : (primesOver (span {(p : ℤ)}) (𝓞 E)).Finite := Set.toFinite _
  have h_sub : primesOver (span {(p : ℤ)}) (𝓞 K) ⊆
      Ideal.under (𝓞 K) '' primesOver (span {(p : ℤ)}) (𝓞 E) := by
    rintro P ⟨hP_prime, hP_over⟩
    obtain ⟨Q, -, hQ_prime, hQ_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (𝓞 E)) (by simp)
    have : Q.LiesOver P := ⟨hQ_under.symm⟩
    have : Q.LiesOver (span {(p : ℤ)}) := Ideal.LiesOver.trans Q P (span {(p : ℤ)})
    exact ⟨Q, ⟨hQ_prime, inferInstance⟩, hQ_under⟩
  have h_ncard : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard ≤
      (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard :=
    (Set.ncard_le_ncard h_sub (h_fin.image _)).trans (Set.ncard_image_le h_fin)
  rw [← h_sum]
  exact Nat.mul_le_mul h_ncard h_order

/-- If a number field `E` contains a primitive `m`-th root of unity and a rational prime `p` has
`#(primesOver (p ℤ) (𝓞 E)) · λ(m) < φ(m)`, then `p ∣ m`. -/
theorem dvd_of_ncard_primesOver_mul_carmichael_lt_totient {m p : ℕ} [Fact p.Prime] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m)
    (hlt : (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard * ArithmeticFunction.carmichael m <
      m.totient) :
    p ∣ m := by
  by_contra hpm
  exact not_le_of_gt hlt (totient_le_ncard_primesOver_mul_carmichael hζ hpm)

/-- If a number field `E` contains primitive `m₁`-th and `m₂`-th roots of unity for coprime
`m₁, m₂` with `k · λ(mᵢ) < φ(mᵢ)` for `i = 1, 2`, then every rational prime `p` has strictly more
than `k` primes of `𝓞 E` lying over it. -/
theorem lt_ncard_primesOver_of_coprime_carmichael_lt_totient {m₁ m₂ k p : ℕ} [Fact p.Prime]
    {ζ₁ ζ₂ : E} (hζ₁ : IsPrimitiveRoot ζ₁ m₁) (hζ₂ : IsPrimitiveRoot ζ₂ m₂)
    (hcop : m₁.Coprime m₂)
    (hk₁ : k * ArithmeticFunction.carmichael m₁ < m₁.totient)
    (hk₂ : k * ArithmeticFunction.carmichael m₂ < m₂.totient) :
    k < (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard := by
  by_contra hle
  push Not at hle
  have h₁ : p ∣ m₁ := dvd_of_ncard_primesOver_mul_carmichael_lt_totient hζ₁
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hk₁)
  have h₂ : p ∣ m₂ := dvd_of_ncard_primesOver_mul_carmichael_lt_totient hζ₂
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hk₂)
  exact (Fact.out : p.Prime).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂)

/-- Under the coprime Carmichael–totient hypothesis of
`lt_ncard_primesOver_of_coprime_carmichael_lt_totient`, every rational prime `p` has a prime ideal
of `𝓞 E` lying over it that avoids any given finite set `S` of ideals whose cardinality satisfies
`S.card · λ(mᵢ) < φ(mᵢ)`. -/
theorem exists_mem_primesOver_notMem_of_coprime_carmichael_lt_totient {m₁ m₂ p : ℕ} [Fact p.Prime]
    {ζ₁ ζ₂ : E} (hζ₁ : IsPrimitiveRoot ζ₁ m₁) (hζ₂ : IsPrimitiveRoot ζ₂ m₂)
    (hcop : m₁.Coprime m₂) (S : Finset (Ideal (𝓞 E)))
    (hS₁ : S.card * ArithmeticFunction.carmichael m₁ < m₁.totient)
    (hS₂ : S.card * ArithmeticFunction.carmichael m₂ < m₂.totient) :
    ∃ P ∈ primesOver (span {(p : ℤ)}) (𝓞 E), P ∉ S := by
  by_contra h
  push Not at h
  have h_le : (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard ≤ S.card := by
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard h S.finite_toSet
  exact not_lt_of_ge h_le
    (lt_ncard_primesOver_of_coprime_carmichael_lt_totient hζ₁ hζ₂ hcop hS₁ hS₂)

/-- If a number field `E` contains a primitive `5040`-th root of unity, then every rational prime
`p` has strictly more than `4` primes of `𝓞 E` lying over it. -/
theorem four_lt_ncard_primesOver_of_isPrimitiveRoot_5040 {p : ℕ} [Fact p.Prime] {ζ : E}
    (hζ : IsPrimitiveRoot ζ 5040) :
    4 < (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard := by
  have h80_eq : (80 : ℕ) = 2 ^ 4 * 5 := by decide
  have h80 : 4 * ArithmeticFunction.carmichael 80 < Nat.totient 80 := by
    rw [h80_eq, ArithmeticFunction.carmichael_mul (by decide),
      ArithmeticFunction.carmichael_two_pow_of_ne_two (by decide),
      ArithmeticFunction.carmichael_of_prime (by decide : Nat.Prime 5)]
    decide
  have h63_eq : (63 : ℕ) = 3 ^ 2 * 7 := by decide
  have h63 : 4 * ArithmeticFunction.carmichael 63 < Nat.totient 63 := by
    rw [h63_eq, ArithmeticFunction.carmichael_mul (by decide),
      ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 (by decide : Nat.Prime 3) (by decide),
      ArithmeticFunction.carmichael_of_prime (by decide : Nat.Prime 7)]
    decide
  have h5040_80 : (5040 : ℕ) = 63 * 80 := rfl
  have h5040_63 : (5040 : ℕ) = 80 * 63 := rfl
  exact lt_ncard_primesOver_of_coprime_carmichael_lt_totient
    (hζ.pow (by decide) h5040_80) (hζ.pow (by decide) h5040_63) (by decide) h80 h63

end TauCeti.NumberField
