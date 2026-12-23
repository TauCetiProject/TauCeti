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
# Characters of `𝔽_p` with values in a cyclotomic field

Let `p` be a prime and `K = ℚ(ζ_{p k})` with `k ≠ 0`. The field `K` contains the `p`-th roots of
unity and, if `p - 1 ∣ k`, the `(p - 1)`-th roots of unity. So along any ring homomorphism
`σ : K → Ω` into a domain, the characters of `𝔽_p` with values in `Ω`, additive and (if
`p - 1 ∣ k`) multiplicative, come from characters with values in `K`. This is how statements about
characters with values in `K` pass to larger fields.

## Main results

* `TauCeti.bijective_ringHomCompHom_of_isCyclotomicExtension`: if `p - 1 ∣ k`, then `σ` identifies
  the multiplicative characters of `𝔽_p` with values in `K` with those with values in `Ω`.
* `TauCeti.exists_ne_one_compAddChar_eq_of_isCyclotomicExtension`: every nontrivial additive
  character of `𝔽_p` with values in `Ω` comes from a nontrivial one with values in `K`.
-/

public section

open NumberField

namespace TauCeti

variable {p k : ℕ} [Fact p.Prime] [NeZero k] {K : Type*} [Field K] [CharZero K]
  [IsCyclotomicExtension {p * k} ℚ K] {Ω : Type*} [CommRing Ω] [IsDomain Ω] (σ : K →+* Ω)

/-- Let `K = ℚ(ζ_{p k})` with `p - 1 ∣ k`. A ring homomorphism from `K` to a domain `Ω` identifies
the multiplicative characters of `𝔽_p` with values in `K` with those with values in `Ω`. -/
theorem bijective_ringHomCompHom_of_isCyclotomicExtension (hk : p - 1 ∣ k) :
    Function.Bijective (MulChar.ringHomCompHom (R := ZMod p) σ) := by
  have hexp : Monoid.exponent (ZMod p)ˣ = p - 1 := by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units]
  have : HasEnoughRootsOfUnity (𝓞 K) (Monoid.exponent (ZMod p)ˣ) :=
    .of_dvd (𝓞 K) (hexp ▸ dvd_mul_of_dvd_right hk p)
  have : HasEnoughRootsOfUnity K (Monoid.exponent (ZMod p)ˣ) :=
    .of_injective (RingOfIntegers.coe_injective (K := K))
  exact MulChar.bijective_ringHomCompHom σ.injective

variable (k) in
include k in
/-- Let `K = ℚ(ζ_{p k})`. Along a ring homomorphism `σ` from `K` to a domain `Ω`, every nontrivial
additive character of `𝔽_p` with values in `Ω` comes from a nontrivial one with values in `K`. -/
theorem exists_ne_one_compAddChar_eq_of_isCyclotomicExtension {ψ : AddChar (ZMod p) Ω}
    (hψ : ψ ≠ 1) :
    ∃ ψ₀ : AddChar (ZMod p) K, ψ₀ ≠ 1 ∧ σ.toMonoidHom.compAddChar ψ₀ = ψ := by
  obtain ⟨ζ₀, hζ₀, -, rfl⟩ := AddChar.exists_compAddChar_zmodChar_eq σ.injective
    (((IsCyclotomicExtension.zeta_spec (p * k) ℚ K).pow (NeZero.pos _)
      (mul_comm p k)).map_of_injective σ.injective) ψ
  exact ⟨_, fun h ↦ hψ (by rw [h]; ext; simp), rfl⟩

end TauCeti
