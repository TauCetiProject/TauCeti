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
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.RingTheory.Ideal.CountingOver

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

* `IsPrimitiveRoot.totient_le_ncard_primesOver_mul_carmichael`: for `p ∤ m`,
  `φ(m) ≤ #(primesOver (p ℤ) (𝓞 E)) · λ(m)`.
* `IsPrimitiveRoot.dvd_of_ncard_primesOver_mul_carmichael_lt_totient`: contrapositive —
  `#(primesOver (p ℤ) (𝓞 E)) · λ(m) < φ(m)` forces `p ∣ m`.
* `IsPrimitiveRoot.lt_ncard_primesOver_of_coprime_carmichael_lt_totient`: coprime levels `m₁`,
  `m₂` with `k · λ(mᵢ) < φ(mᵢ)` force `k < #(primesOver (p ℤ) (𝓞 E))` for every prime `p`.
* `IsPrimitiveRoot.exists_mem_primesOver_notMem_of_coprime_carmichael_lt_totient`: under the
  same hypotheses, every prime `p` has a prime of `𝓞 E` lying over it outside any finite set of
  size at most `k`.
* `IsPrimitiveRoot.four_lt_ncard_primesOver_of_5040`: when `E` contains a primitive `5040`-th root
  of unity, every rational prime has strictly more than `4` primes of `𝓞 E` lying over it.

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

namespace IsPrimitiveRoot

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
  have h_sum := TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient (K := K) p hpm
  have h_ncard : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard ≤
      (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard :=
    Ideal.ncard_primesOver_le_ncard_primesOver_of_tower (S := 𝓞 K) (T := 𝓞 E)
      (span {(p : ℤ)}) (Set.toFinite _)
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
  exact not_le_of_gt hlt (hζ.totient_le_ncard_primesOver_mul_carmichael hpm)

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
  have h₁ : p ∣ m₁ := hζ₁.dvd_of_ncard_primesOver_mul_carmichael_lt_totient
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hk₁)
  have h₂ : p ∣ m₂ := hζ₂.dvd_of_ncard_primesOver_mul_carmichael_lt_totient
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hk₂)
  exact (Fact.out : p.Prime).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂)

/-- Under the coprime Carmichael–totient hypothesis of
`IsPrimitiveRoot.lt_ncard_primesOver_of_coprime_carmichael_lt_totient`, every rational prime `p` has
a prime ideal of `𝓞 E` lying over it that avoids any given finite set `S` of ideals whose
cardinality satisfies `S.card · λ(mᵢ) < φ(mᵢ)`. -/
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
    (hζ₁.lt_ncard_primesOver_of_coprime_carmichael_lt_totient hζ₂ hcop hS₁ hS₂)

/-- If a number field `E` contains a primitive `5040`-th root of unity, then every rational prime
`p` has strictly more than `4` primes of `𝓞 E` lying over it. -/
theorem four_lt_ncard_primesOver_of_5040 {p : ℕ} [Fact p.Prime] {ζ : E}
    (hζ : IsPrimitiveRoot ζ 5040) :
    4 < (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard := by
  have hcarm {n d : ℕ} [NeZero n] (hx : ∀ a : ZMod n, a.val.Coprime n → a ^ d = 1) (hd : 0 < d) :
      ArithmeticFunction.carmichael n ≤ d := by
    rw [ArithmeticFunction.carmichael_eq_exponent']
    refine Nat.le_of_dvd hd (Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Units.ext ?_)
    simpa using hx x (ZMod.val_coe_unit_coprime x)
  have h80 : 4 * ArithmeticFunction.carmichael 80 < Nat.totient 80 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 (hcarm (n := 80) (d := 4) (by decide) (by decide)))
      (by decide)
  have h63 : 4 * ArithmeticFunction.carmichael 63 < Nat.totient 63 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 (hcarm (n := 63) (d := 6) (by decide) (by decide)))
      (by decide)
  exact (hζ.pow (by decide) (by decide : 5040 = 63 * 80))
    |>.lt_ncard_primesOver_of_coprime_carmichael_lt_totient
      (hζ.pow (by decide) (by decide : 5040 = 80 * 63)) (by decide) h80 h63

end IsPrimitiveRoot
