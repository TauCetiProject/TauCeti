/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BadPrime
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Number
import Mathlib.FieldTheory.Finite.Basic

/-!
# Very good characteristic from the fundamental degrees

Let `t` be a valid Dynkin type with fundamental degrees `d₁, …, dᵣ`
(`TauCeti.DynkinType.degrees`), and let `q` and `n` be natural numbers with `q` coprime to `ℓ`. If
`ℓ` divides none of the numbers `q ^ (n dᵢ) - 1`, then `ℓ` is a very good characteristic for `t`
(`TauCeti.DynkinType.isVeryGoodPrime_of_forall_not_modEq_one`). The same holds over an integral
domain `R`, where `ℓ` is the characteristic of `R` and the condition reads `q ^ (n dᵢ) ≠ 1` in `R`
(`TauCeti.DynkinType.isVeryGoodPrime_ringChar_of_forall_pow_ne_one`); this form covers
characteristic zero as well.

In the application, `q` is the residue cardinality of a nonarchimedean local field, `ℓ` is a prime
different from its residue characteristic, `t` is the type of a simple factor of a dual group, and
`n` is the residue degree of a finite extension through which the Weil group acts on the dual
group. The condition that `q ^ (n d) - 1` is prime to `ℓ` for every degree `d` of a homogeneous
generator of the adjoint invariants (degrees `1` for a central torus, the fundamental degrees for
the simple factors) is the hypothesis of Fargues–Scholze, Proposition VIII.2.11, on the nilpotence
of the singularities of the stack of L-parameters. The result here shows that this hypothesis
already implies that `ℓ` is very good for every simple factor; the degree-one factors of a central
torus impose no condition of this kind.

The statement is only an implication: for `q = 2`, `ℓ = 3` is very good for `A₁` although `3`
divides `q ^ 2 - 1`. The hypothesis that `q` is coprime to `ℓ` cannot be dropped: for `q = ℓ = 2`
every `q ^ (n d) - 1` with `n ≥ 1` is odd, while `2` is not very good for `B₂`.

## Main results

* `TauCeti.DynkinType.exists_mem_degrees_totient_dvd_of_not_isVeryGoodPrime`: if `ℓ` is not very
  good for a valid type `t`, then some fundamental degree of `t` is a multiple of `φ ℓ`.
* `TauCeti.DynkinType.isVeryGoodPrime_of_forall_not_modEq_one`: if `q` is coprime to `ℓ` and
  `q ^ (n d) ≢ 1 [MOD ℓ]` for every fundamental degree `d`, then `ℓ` is very good.
* `TauCeti.DynkinType.isVeryGoodPrime_ringChar_of_forall_pow_ne_one`: the same over an integral
  domain, for its characteristic.

## Proof

Euler's theorem gives `q ^ φ(ℓ) ≡ 1 [MOD ℓ]`, so it suffices that some degree is a multiple of
`φ(ℓ)` whenever `ℓ` is not very good. For `ℓ ∈ {2, 3}` the degree `2` of the invariant quadratic
form works. For `ℓ ≥ 4` that is not very good, either `t = Aₘ` with `ℓ ∣ m + 1`, and then
`2 ≤ φ(ℓ) < ℓ ≤ m + 1` is itself a degree, or `t = E₈` with `ℓ = 5`, and then `φ(5) = 4` divides
the degree `8`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.11 and Remarks VIII.2.12–VIII.2.13.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6.2, for the degrees.
-/

public section

namespace TauCeti.DynkinType

open Nat

/-- If `ℓ` is not a very good characteristic for a valid Dynkin type `t`, then some fundamental
degree of `t` is a multiple of Euler's totient `φ ℓ`. -/
theorem exists_mem_degrees_totient_dvd_of_not_isVeryGoodPrime {t : DynkinType} (ht : t.Valid)
    {ℓ : ℕ} (h : ¬ t.IsVeryGoodPrime ℓ) : ∃ d ∈ t.degrees, φ ℓ ∣ d := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ0
  · exact absurd (isVeryGoodPrime_zero t) h
  by_cases hℓ3 : ℓ ≤ 3
  · -- For `ℓ ∈ {1, 2, 3}`, the totient divides `2`, which is always a degree.
    refine ⟨2, two_mem_degrees ht, ?_⟩
    interval_cases ℓ <;>
      simp only [Nat.totient_one, Nat.totient_two, Nat.totient_prime Nat.prime_three] <;> norm_num
  rw [not_le] at hℓ3
  cases t with
  | A m =>
    -- `ℓ ∣ m + 1`, and `φ ℓ` is a degree of `Aₘ`, whose degrees are `2, …, m + 1`.
    rw [isVeryGoodPrime_A_iff, not_not] at h
    have hle := Nat.le_of_dvd (Nat.succ_pos m) h
    have hlt := Nat.totient_lt ℓ (by omega)
    have heven := Nat.totient_even (n := ℓ) (by omega)
    have hpos := Nat.totient_pos.mpr hℓ0
    obtain ⟨k, hk⟩ := heven
    refine ⟨φ ℓ, mem_degrees_iff.mpr ⟨φ ℓ - 1, ?_, by omega⟩, dvd_rfl⟩
    rw [exponents_A, Coxeter.mem_aExponents]
    omega
  | B m | C m | D m =>
    simp only [isVeryGoodPrime_B_iff, isVeryGoodPrime_C_iff, isVeryGoodPrime_D_iff, not_not] at h
    omega
  | E6 | E7 | F4 | G2 =>
    simp only [isVeryGoodPrime_E6_iff, isVeryGoodPrime_E7_iff, isVeryGoodPrime_F4_iff,
      isVeryGoodPrime_G2_iff, not_and_or, not_not] at h
    omega
  | E8 =>
    -- The only bad prime of `E₈` above `3` is `5`, and `φ 5 = 4` divides the degree `8`.
    obtain rfl : ℓ = 5 := by
      simp only [isVeryGoodPrime_E8_iff, not_and_or, not_not] at h
      omega
    exact ⟨8, mem_degrees_iff.mpr ⟨7, by rw [exponents_E8]; decide, rfl⟩,
      by rw [Nat.totient_prime Nat.prime_five]; norm_num⟩

/-- **The fundamental-degree criterion for very good characteristic.** Let `t` be a valid Dynkin
type and let `q` be coprime to `ℓ`. If `ℓ` divides none of the numbers `q ^ (n d) - 1`, for `d`
running over the fundamental degrees of `t`, then `ℓ` is very good for `t`. -/
theorem isVeryGoodPrime_of_forall_not_modEq_one {t : DynkinType} (ht : t.Valid) {ℓ q : ℕ}
    (hq : q.Coprime ℓ) (n : ℕ) (h : ∀ d ∈ t.degrees, ¬ q ^ (n * d) ≡ 1 [MOD ℓ]) :
    t.IsVeryGoodPrime ℓ := by
  by_contra hℓ
  obtain ⟨d, hd, k, rfl⟩ := exists_mem_degrees_totient_dvd_of_not_isVeryGoodPrime ht hℓ
  refine h _ hd ?_
  have := (Nat.ModEq.pow_totient hq).pow (n * k)
  rwa [one_pow, ← pow_mul, mul_left_comm] at this

/-- **The fundamental-degree criterion over an integral domain.** Let `t` be a valid Dynkin type
and let `q` be a natural number that is nonzero in an integral domain `R`. If `q ^ (n d) ≠ 1` in
`R` for every fundamental degree `d` of `t`, then the characteristic of `R` is very good for
`t`. -/
theorem isVeryGoodPrime_ringChar_of_forall_pow_ne_one {R : Type*} [Ring R] [IsDomain R]
    {t : DynkinType} (ht : t.Valid) {q : ℕ} (hq : (q : R) ≠ 0) (n : ℕ)
    (h : ∀ d ∈ t.degrees, (q : R) ^ (n * d) ≠ 1) : t.IsVeryGoodPrime (ringChar R) := by
  rcases CharP.char_is_prime_or_zero R (ringChar R) with hp | h0
  · refine isVeryGoodPrime_of_forall_not_modEq_one ht (q := q) ?_ n fun d hd hmod ↦ h d hd ?_
    · exact Nat.coprime_comm.mp <| (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdvd ↦
        hq ((CharP.cast_eq_zero_iff R _ q).mpr hdvd)
    · exact_mod_cast (CharP.natCast_eq_natCast R (ringChar R)).mpr hmod
  · rw [h0]
    exact isVeryGoodPrime_zero t

end TauCeti.DynkinType
