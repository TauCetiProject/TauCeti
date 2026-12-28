/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# The cyclotomic characters at Frobenius elements

Let `F` be a field, `O` the integral closure of `𝓞 F` in `F^alg` and `Q` an ideal of `O` not
containing `N`. An arithmetic Frobenius `σ ∈ G_F` at `Q` acts on the `N`-th roots of unity, which
are integral, as `ζ ↦ ζ ^ q` with `q = #(𝓞 F ⧸ Q ∩ 𝓞 F)` (Mathlib's
`AlgHom.IsArithFrobAt.apply_of_pow_eq_one`); for a number field `q` is the norm of `Q ∩ 𝓞 F`.
Hence the cyclotomic character mod `N` takes the value `q mod N` at `σ`. Over `ℚ` this says
`χ_N(Frob_p) = p mod N`. In the same way, in characteristic zero, for a prime `ℓ` outside a prime
`Q`, the `ℓ`-adic cyclotomic character takes the value `q` at `σ`.

## Main results

* `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.apply_eq_pow_natCard_of_pow_eq_one` and
  `TauCeti.GaloisRep.coe_localCyclotomicCharacter_eq_natCard`: over any field, `σ ζ = ζ ^ q`, and
  in characteristic zero `χ_ℓ(σ) = q`, with `q = #(𝓞 F ⧸ Q ∩ 𝓞 F)`.
* `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.apply_eq_pow_absNorm_of_pow_eq_one`: `σ ζ = ζ ^ q`
  for an arithmetic Frobenius `σ` at `Q` and an `n`-th root of unity `ζ` with `n ∉ Q`.
* `TauCeti.GaloisRep.exists_natCard_eq_one_add_mul_of_apply_eq_self`: `N w ≡ 1 (mod q)` when a
  Frobenius element above `w` fixes a primitive `q`-th root of unity, with `q ∉ w`.
* `TauCeti.GaloisRep.localModularCyclotomicCharacter_eq_absNorm`: `χ_N(σ) = N(Q ∩ 𝓞 F) mod N`
  for an arithmetic Frobenius `σ` at `Q` with `N ∉ Q`.
* `TauCeti.GaloisRep.localModularCyclotomicCharacter_eq_absNorm_of_under_eq`: over `ℚ`,
  `χ_N(σ) = p mod N` for an arithmetic Frobenius `σ` at a prime above `p` with `p ∤ N`.
* `TauCeti.GaloisRep.coe_localCyclotomicCharacter_eq_absNorm`: `χ_ℓ(σ) = N(Q ∩ 𝓞 F)` in `ℤ_ℓ`
  for an arithmetic Frobenius `σ` at a prime `Q` with `ℓ ∉ Q`.
-/

public section

open NumberField

namespace TauCeti.GaloisRep

section Field

variable {F : Type*} [Field F] {σ : Field.absoluteGaloisGroup F}
  {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}

/-- An arithmetic Frobenius `σ ∈ G_F` at an ideal `Q` of `O` raises every `n`-th root of unity of
`F^alg` with `n ∉ Q` to the power `#(𝓞 F ⧸ Q ∩ 𝓞 F)`: the root is integral over `𝓞 F`, on which
`σ` acts as the Frobenius of `Q` (Mathlib's `AlgHom.IsArithFrobAt.apply_of_pow_eq_one`). -/
theorem IsArithFrobAtIntegralPrime.apply_eq_pow_natCard_of_pow_eq_one
    (hσ : IsArithFrobAtIntegralPrime σ Q) {n : ℕ}
    (hn : (n : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) {t : AlgebraicClosure F}
    (ht : t ^ n = 1) :
    DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ t =
      t ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) := by
  have hn₀ : 0 < n := Nat.pos_of_ne_zero <| by rintro rfl; exact hn (by simp)
  let x : integralClosure (𝓞 F) (AlgebraicClosure F) :=
    ⟨t, IsIntegral.of_pow hn₀ (ht ▸ isIntegral_one)⟩
  have hx : x ^ n = 1 := Subtype.ext (by simpa using ht)
  have hσx := congrArg Subtype.val
    ((isArithFrobAtIntegralPrime_iff.mp hσ).apply_of_pow_eq_one hx hn)
  rwa [AlgEquiv.toAlgHom_apply, coe_toIntegralClosure_apply, SubmonoidClass.coe_pow] at hσx

/-- **The `ℓ`-adic cyclotomic character at a Frobenius element.** If `F` has characteristic zero and
`σ ∈ G_F` is an arithmetic Frobenius at a prime `Q` of `O` with `ℓ ∉ Q`, then
`χ_ℓ(σ) = #(𝓞 F ⧸ Q ∩ 𝓞 F)`. -/
theorem coe_localCyclotomicCharacter_eq_natCard [CharZero F] (ℓ : ℕ) [Fact ℓ.Prime] [Q.IsPrime]
    (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hℓ : (ℓ : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) :
    (localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]) = Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) := by
  rw [localCyclotomicCharacter_apply]
  refine coe_cyclotomicCharacter_eq_natCast ℓ fun n t ht ↦
    hσ.apply_eq_pow_natCard_of_pow_eq_one ?_ ht
  rw [Nat.cast_pow]
  exact fun h ↦ hℓ (‹Q.IsPrime›.mem_of_pow_mem n h)

end Field

variable {F : Type*} [Field F] [NumberField F] (N : ℕ) [NeZero N]
  {σ : Field.absoluteGaloisGroup F} {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}

/-- An arithmetic Frobenius `σ ∈ G_F` at an ideal `Q` of `O` raises every `n`-th root of unity of
`F^alg` with `n ∉ Q` to the power `N(Q ∩ 𝓞 F)`: the root is an algebraic integer, on which `σ`
acts as the Frobenius of `Q` (Mathlib's `AlgHom.IsArithFrobAt.apply_of_pow_eq_one`). -/
theorem IsArithFrobAtIntegralPrime.apply_eq_pow_absNorm_of_pow_eq_one
    (hσ : IsArithFrobAtIntegralPrime σ Q) {n : ℕ}
    (hn : (n : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) {t : AlgebraicClosure F}
    (ht : t ^ n = 1) :
    DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ t =
      t ^ Ideal.absNorm (Q.under (𝓞 F)) := by
  have : Infinite (𝓞 F) := .of_injective _ Nat.cast_injective
  rw [Ideal.absNorm_eq_natCard]
  exact hσ.apply_eq_pow_natCard_of_pow_eq_one hn ht

/-- **The norm at a Frobenius element fixing roots of unity.** If an arithmetic Frobenius element
at a prime `Q` above the place `w` fixes a primitive `q`-th root of unity, where `q ∉ w`, then
`N w = 1 + q * k` for some `k`. -/
theorem exists_natCard_eq_one_add_mul_of_apply_eq_self
    {w : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hQw : Q.under (𝓞 F) = w.asIdeal)
    (hσ : IsArithFrobAtIntegralPrime σ Q) {q : ℕ}
    (hq : (q : 𝓞 F) ∉ w.asIdeal) {ζ : AlgebraicClosure F} (hζ : IsPrimitiveRoot ζ q)
    (hσζ : DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ ζ = ζ) :
    ∃ k : ℕ, Nat.card (𝓞 F ⧸ w.asIdeal) = 1 + q * k := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq (by simp)
  have hqQ : (q : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q := by
    intro h
    exact hq (by rw [← hQw]; simpa [Ideal.mem_comap] using h)
  have hpow := hσ.apply_eq_pow_absNorm_of_pow_eq_one hqQ hζ.pow_eq_one
  rw [hQw] at hpow
  have : Infinite (𝓞 F) := .of_injective _ Nat.cast_injective
  have hcard1 : 1 ≤ Ideal.absNorm w.asIdeal :=
    Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  -- `ζ ^ 1 = σ ζ = ζ ^ N w`, and `ζ` has order `q`
  have hmod : 1 ≡ Ideal.absNorm w.asIdeal [MOD q] := by
    rw [hζ.eq_orderOf, ← (hζ.isOfFinOrder hq0).pow_eq_pow_iff_modEq, pow_one, ← hpow]
    exact hσζ.symm
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add hcard1).mp hmod
  exact ⟨k, by rw [← Ideal.absNorm_eq_natCard, hk]⟩

/-- **The cyclotomic character mod `N` at a Frobenius element.** If `σ ∈ G_F` is an arithmetic
Frobenius at an ideal `Q` of `O` with `N ∉ Q`, then `χ_N(σ)` is the norm of `Q ∩ 𝓞 F` mod `N`. -/
theorem localModularCyclotomicCharacter_eq_absNorm (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hN : (N : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) :
    (localModularCyclotomicCharacter F N σ : ZMod N) = Ideal.absNorm (Q.under (𝓞 F)) := by
  refine (localModularCyclotomicCharacter_unique F N σ fun ζ hζ ↦ ?_).symm
  have hζN : (ζ : AlgebraicClosure F) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity N ζ).mp hζ, Units.val_one]
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hζN]
  exact hσ.apply_eq_pow_absNorm_of_pow_eq_one hN hζN

/-- **`χ_N(Frob_p) = p mod N`.** At an ideal `Q` of `O` above a place `v` of `ℚ` whose rational
prime `p = N(v)` does not divide `N`, every arithmetic Frobenius `σ` has `χ_N(σ) = p mod N`. -/
theorem localModularCyclotomicCharacter_eq_absNorm_of_under_eq
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hv : ¬Ideal.absNorm v.asIdeal ∣ N) {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    (localModularCyclotomicCharacter ℚ N σ : ZMod N) = Ideal.absNorm v.asIdeal := by
  rw [localModularCyclotomicCharacter_eq_absNorm N hσ
    (Rat.HeightOneSpectrum.natCast_notMem_of_under_eq hQv hv), hQv]

omit [NeZero N] in
/-- **The `ℓ`-adic cyclotomic character at a Frobenius element.** If `σ ∈ G_F` is an arithmetic
Frobenius at a prime `Q` of `O` with `ℓ ∉ Q`, then `χ_ℓ(σ)` is the norm of `Q ∩ 𝓞 F`. -/
theorem coe_localCyclotomicCharacter_eq_absNorm (ℓ : ℕ) [Fact ℓ.Prime] [Q.IsPrime]
    (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hℓ : (ℓ : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) :
    (localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]) = Ideal.absNorm (Q.under (𝓞 F)) := by
  have : Infinite (𝓞 F) := .of_injective _ Nat.cast_injective
  rw [Ideal.absNorm_eq_natCard]
  exact coe_localCyclotomicCharacter_eq_natCard ℓ hσ hℓ

end TauCeti.GaloisRep
