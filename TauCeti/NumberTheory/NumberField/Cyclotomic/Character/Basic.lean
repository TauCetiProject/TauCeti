/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Duality
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Characters with values in a cyclotomic field

Let `K = ℚ(ζ_n)` with `n ≠ 0`. If the exponent of the unit group of a monoid `M` divides `n`, the
field `K` contains the values of the multiplicative characters of `M`; if `m ∣ n`, it contains the
`m`-th roots of unity, the values of the additive characters of `ZMod m`. So along any ring
homomorphism `σ : K → Ω` into a domain, these characters with values in `Ω` come from characters
with values in `K`. This is how statements about characters with values in `K` pass to larger
fields. For a prime `p` and `M = ZMod p`, the exponent is `p - 1`.

## Main results

* `RingHom.bijective_ringHomCompHom_of_isCyclotomicExtension`: if the exponent of `Mˣ` divides
  `n`, then `σ` identifies the multiplicative characters of `M` with values in `K` with those with
  values in `Ω`.
* `RingHom.exists_ne_one_compAddChar_eq_of_isCyclotomicExtension`: if `m ∣ n`, every nontrivial
  additive character of `ZMod m` with values in `Ω` comes from a nontrivial one with values in `K`.
-/

public section

open NumberField

namespace RingHom

variable {n : ℕ} [NeZero n] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {n} ℚ K]
  {Ω : Type*} [CommRing Ω] [IsDomain Ω] (σ : K →+* Ω)

/-- Let `K = ℚ(ζ_n)`, and let `M` be a commutative monoid whose unit group has exponent dividing
`n`. A ring homomorphism from `K` to a domain `Ω` identifies the multiplicative characters of `M`
with values in `K` with those with values in `Ω`. -/
theorem bijective_ringHomCompHom_of_isCyclotomicExtension {M : Type*} [CommMonoid M]
    (hn : Monoid.exponent Mˣ ∣ n) :
    Function.Bijective (MulChar.ringHomCompHom (R := M) σ) := by
  have : NeZero (Monoid.exponent Mˣ) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hn⟩
  have : HasEnoughRootsOfUnity (𝓞 K) (Monoid.exponent Mˣ) := .of_dvd (𝓞 K) hn
  have : HasEnoughRootsOfUnity K (Monoid.exponent Mˣ) :=
    .of_injective (RingOfIntegers.coe_injective (K := K))
  exact MulChar.bijective_ringHomCompHom σ.injective

/-- Let `K = ℚ(ζ_n)` with `m ∣ n`. Along a ring homomorphism `σ` from `K` to a domain `Ω`,
every nontrivial additive character of `ZMod m` with values in `Ω` comes from a nontrivial one with
values in `K`. -/
theorem exists_ne_one_compAddChar_eq_of_isCyclotomicExtension {m : ℕ} (hn : m ∣ n)
    {ψ : AddChar (ZMod m) Ω} (hψ : ψ ≠ 1) :
    ∃ ψ₀ : AddChar (ZMod m) K, ψ₀ ≠ 1 ∧ σ.toMonoidHom.compAddChar ψ₀ = ψ :=
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hn⟩
  AddChar.exists_ne_one_compAddChar_eq σ.injective
    (((IsCyclotomicExtension.zeta_spec n ℚ K).pow (NeZero.pos n)
      (Nat.div_mul_cancel hn).symm).map_of_injective σ.injective) hψ

end RingHom
