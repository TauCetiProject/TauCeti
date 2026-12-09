/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
public import TauCeti.NumberTheory.NumberField.Ideal.SpecialInert
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne

/-!
# Special inert primes of `ℚ` in `ℚ(i)`

Let `K = ℚ(i)`, here any `4`-th cyclotomic extension of `ℚ`. A rational prime `q` is special
inert in `K` (`Ideal.IsSpecialInert`) exactly when `q ≡ 3 (mod 4)`
(`TauCeti.NumberField.isSpecialInert_span_natCast_iff_of_four`): such a prime is odd, unramified
in `K` since only `2` ramifies, and stays prime in `𝓞 K = ℤ[i]`
(`TauCeti.prime_natCast_of_mod_four_eq_three`). A prime `q ≡ 1 (mod 4)` has residue degree
`orderOf (q mod 4) = 1` in `K`, while a special inert prime would have residue degree
`[K : ℚ] = 2` (`Ideal.IsSpecialInert.inertiaDeg_int_map`), so it is not special inert; neither is
the even prime `2`.
-/

public section

open Ideal NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- The prime `q` of `ℚ` is special inert in `ℚ(i)` exactly when `q ≡ 3 (mod 4)`. -/
theorem isSpecialInert_span_natCast_iff_of_four {q : ℕ} :
    (span {(q : 𝓞 ℚ)}).IsSpecialInert K ↔ q.Prime ∧ q % 4 = 3 := by
  have hN : absNorm (span {(q : 𝓞 ℚ)}) = q :=
    RingOfIntegers.absNorm_span_natCast_of_finrank_eq_one (Module.finrank_self ℚ) q
  have hmap : (span {(q : 𝓞 ℚ)}).map (algebraMap (𝓞 ℚ) (𝓞 K)) = span {(q : 𝓞 K)} := by
    rw [map_span, Set.image_singleton, map_natCast]
  have h4 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : ¬q ∣ 4 := fun h ↦
    h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow (n := 2) h))
  constructor
  · intro h
    have hq : q.Prime := hN ▸ h.prime_absNorm
    have h2 : q ≠ 2 := hN ▸ h.absNorm_ne_two
    have := Fact.mk hq
    refine ⟨hq, ?_⟩
    by_contra h3
    have h1 : q % 4 = 1 := by
      have := hq.eq_one_or_self_of_dvd 2
      omega
    have := h.isPrime_map
    have : (span {(q : 𝓞 ℚ)}).LiesOver (span {(q : ℤ)}) := by simpa [hN] using h.liesOver
    have := h.liesOver_map
    have : ((span {(q : 𝓞 ℚ)}).map (algebraMap (𝓞 ℚ) (𝓞 K))).LiesOver (span {(q : ℤ)}) :=
      LiesOver.trans _ (span {(q : 𝓞 ℚ)}) _
    have hf := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd q K
      ((span {(q : 𝓞 ℚ)}).map (algebraMap (𝓞 ℚ) (𝓞 K))) (h4 hq h2)
    rw [h.inertiaDeg_int_map, finrank_eq_two_of_isCyclotomicExtension_four, ← ZMod.natCast_mod,
      h1, Nat.cast_one, orderOf_one] at hf
    omega
  · rintro ⟨hq, h3⟩
    have := Fact.mk hq
    refine ⟨hN.symm ▸ hq, by omega, ?_, ?_⟩
    · rw [hN, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
      intro P _ _
      exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd q K P (h4 hq (by omega))
    · rw [hmap]
      exact (span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr
        (prime_natCast_of_mod_four_eq_three hq h3)

end TauCeti.NumberField
