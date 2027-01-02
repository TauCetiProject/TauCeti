/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.RingTheory.Patching.ExactSquare
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Patching.ArithmeticSquare

/-!
# The arithmetic square of the integers

The square

```
ℤ ⟶ ∏ ℤ_p
↓      ↓
ℚ ⟶ (∏ ℤ_p) ⊗ ℚ
```

is exact: an integer is a rational number together with a `p`-adic integer for every prime `p` which
agree in the ring `(∏ ℤ_p) ⊗ ℚ` of finite adeles, and every finite adele is the sum of a rational
number and an element of `∏ ℤ_p`. This is the case `R = ℤ`, `R_p = ℤ_p` of
`TauCeti.exactSquare_pi_primes`.

## Main results

* `TauCeti.exactSquare_int`: the arithmetic square of `ℤ` is exact.
* `TauCeti.algebraMap_pi_padicInt_not_surjective`: `ℤ → ∏ ℤ_p` is not surjective.
-/

public section

namespace TauCeti

variable (L : Type*) [CommRing L] [Algebra (∀ p : Nat.Primes, ℤ_[p]) L] [Algebra ℚ L]
  [IsLocalization (Algebra.algebraMapSubmonoid (∀ p : Nat.Primes, ℤ_[p]) (nonZeroDivisors ℤ)) L]

/-- The arithmetic square of `ℤ` is exact: `ℤ` is the pullback of `∏ ℤ_p` and `ℚ` over the ring
`L = (∏ ℤ_p) ⊗ ℚ` of finite adeles. -/
theorem exactSquare_int : ExactSquare ℤ (∀ p : Nat.Primes, ℤ_[p]) ℚ L := by
  have : IsLocalization (Algebra.algebraMapSubmonoid ℤ (nonZeroDivisors ℤ)) ℚ := by
    rw [Algebra.algebraMapSubmonoid_self]
    infer_instance
  refine exactSquare_pi_primes ℤ _ ℚ L (fun p ℓ h ↦ ?_) (fun p y ↦ ?_) (fun p x hx ↦ ?_)
  · rw [PadicInt.isUnit_natCast_iff, Nat.prime_dvd_prime_iff_eq p.prop ℓ.prop]
    exact fun h' ↦ h (Subtype.ext h'.symm)
  · obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range y
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
    obtain ⟨z, hz⟩ := hn
    exact ⟨n, z, by simp [← hz]⟩
  · simpa using (PadicInt.pow_p_dvd_int_iff 1 x).1 (by simpa using hx)

/-- The product of the `ℤ_p` alone is not `ℤ`: the rational corner is needed. -/
theorem algebraMap_pi_padicInt_not_surjective :
    ¬ Function.Surjective (algebraMap ℤ (∀ p : Nat.Primes, ℤ_[p])) := fun h ↦
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  PadicInt.intCast_not_surjective (p := p) fun y ↦
    (((Function.surjective_eval p).comp h) y).imp fun n hn ↦ by simpa using hn

end TauCeti
