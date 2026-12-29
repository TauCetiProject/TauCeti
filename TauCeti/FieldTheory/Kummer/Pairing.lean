/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Degree

import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom

/-!
# The Galois group of a Kummer extension and the Kummer pairing

Let `K` be a field containing the `n`-th roots of unity (`HasEnoughRootsOfUnity K n`, `n ≠ 0`),
let `Δ` be a subgroup of `Kˣ` and let `E` be an extension of `K` in which every element of `Δ` has
an `n`-th root. The **Kummer pairing** `TauCeti.kummerPairing` of the Kummer field
`L = K(Δ^{1/n})`, defined in `TauCeti.FieldTheory.Kummer.Degree`, is

`⟨τ, a⟩ = τ β / β`, for `τ ∈ Gal(L/K)`, `a ∈ Δ` and `β ∈ L` with `βⁿ = a`.

It is an `n`-th root of unity of `K`, independent of the choice of `β`, trivial when `a` is an
`n`-th power in `K`, and multiplicative in both arguments. So `τ ↦ ⟨τ, ·⟩` is a homomorphism from
the Galois group to the characters of `Δ ⧸ (Δ ∩ (Kˣ)ⁿ)` with values in `μₙ(K)`, and it is
injective because the `n`-th roots of the elements of `Δ` generate `L`. When `Δ ∩ (Kˣ)ⁿ` has finite
index in `Δ`, both groups have `[Δ : Δ ∩ (Kˣ)ⁿ]` elements, by the degree formula
`TauCeti.finrank_kummerField` and Dedekind's bound on the number of characters, so the pairing
identifies the Galois group with `Hom(Δ ⧸ (Δ ∩ (Kˣ)ⁿ), μₙ(K))`.

When `Δ` contains the `n`-th powers, `Δ ⧸ (Δ ∩ (Kˣ)ⁿ)` is `Δ ⧸ (Kˣ)ⁿ`, and this is the main theorem
of Kummer theory in the form `Gal(K(Δ^{1/n})/K) ≅ Hom(Δ/(Kˣ)ⁿ, μₙ)`. Over an algebraically closed
`E` every element of `Kˣ` has `n`-th roots, so the root hypothesis holds for every `Δ`.

## Main results

* `TauCeti.kummerPairing_bijective`: the pairing is perfect when `Δ ∩ (Kˣ)ⁿ` has finite index in
  `Δ`.
* `TauCeti.kummerPairingEquiv`: the resulting isomorphism from the Galois group to the character
  group, with inverse characterized by `TauCeti.kummerPairing_kummerPairingEquiv_symm_apply`.
* `TauCeti.exists_algEquiv_kummerField_mulEquiv`: **the Galois group of a Kummer extension** is
  isomorphic to `Hom(Δ ⧸ (Δ ∩ (Kˣ)ⁿ), μₙ(K))`, through an isomorphism `e` with `τ β = e(τ)(a) β`
  whenever `βⁿ = a`.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer (2002), Chapter VI, §8,
  Theorem 8.1, which states the dual form `Δ/(Kˣ)ⁿ ≅ Hom(Gal(K(Δ^{1/n})/K), μₙ)`.
* J. S. Milne, *Fields and Galois Theory*, v5.10, proof of Theorem 5.30 and Remark 5.32.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K E] {n : ℕ} [NeZero n]
  [HasEnoughRootsOfUnity K n]

variable {Δ : Subgroup Kˣ}

/-- **The Kummer pairing is perfect.** If `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`, every character of
`Δ ⧸ (Δ ∩ (Kˣ)ⁿ)` with values in the `n`-th roots of unity of `K` is the Kummer character of a
unique automorphism of `K(Δ^{1/n})/K`. -/
theorem kummerPairing_bijective [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Bijective (kummerPairing hroots) := by
  set Q := Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ
  have : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero⟩
  -- `μₙ(K)` embeds in `K`, so by Dedekind's bound there are at most `#Q` characters with values in
  -- `μₙ(K)`.
  let ι : rootsOfUnity n K →* K := (Units.coeHom K).comp (rootsOfUnity n K).subtype
  have hι : Function.Injective ι := Units.val_injective.comp Subtype.val_injective
  have : Finite (Q →* rootsOfUnity n K) := finite_monoidHom_of_injective hι
  refine (kummerPairing_injective hroots).bijective_of_nat_card_le ?_
  rw [IsGalois.card_aut_eq_finrank, finrank_kummerField hroots]
  exact natCard_monoidHom_le_of_injective hι

/-- **The Galois group of a Kummer extension.** When `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`, the
Kummer pairing is an isomorphism from `Gal(K(Δ^{1/n})/K)` onto the characters of
`Δ / (Δ ∩ (Kˣ)ⁿ)` with values in the `n`-th roots of unity of `K`. -/
noncomputable def kummerPairingEquiv [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    (kummerField E n Δ ≃ₐ[K] kummerField E n Δ) ≃*
      (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) :=
  MulEquiv.ofBijective (kummerPairing hroots) (kummerPairing_bijective hroots)

/-- The isomorphism `TauCeti.kummerPairingEquiv` is the Kummer pairing. -/
@[simp]
theorem kummerPairingEquiv_apply [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) :
    kummerPairingEquiv hroots τ = kummerPairing hroots τ :=
  MulEquiv.ofBijective_apply _ _ _

/-- The inverse Kummer isomorphism sends a character to the automorphism realizing it. -/
@[simp]
theorem kummerPairing_kummerPairingEquiv_symm_apply
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (χ : Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) :
    kummerPairing hroots ((kummerPairingEquiv hroots).symm χ) = χ :=
  MulEquiv.ofBijective_apply_symm_apply _ _

/-- The inverse Kummer isomorphism recovers an automorphism from its Kummer character. -/
@[simp]
theorem kummerPairingEquiv_symm_kummerPairing
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) :
    (kummerPairingEquiv hroots).symm (kummerPairing hroots τ) = τ := by
  rw [← kummerPairingEquiv_apply, MulEquiv.symm_apply_apply]

/-- **The Galois group of a Kummer extension** (Lang, *Algebra*, Chapter VI, Theorem 8.1). Let `K`
contain the `n`-th roots of unity, let every element of `Δ` have an `n`-th root in `E`, and let
`Δ ∩ (Kˣ)ⁿ` have finite index in `Δ`. Then the Galois group of `K(Δ^{1/n})/K` is isomorphic to
`Hom(Δ ⧸ (Δ ∩ (Kˣ)ⁿ), μₙ(K))`, through an isomorphism `e` with `τ β = e(τ)(a) β` for every `τ`,
every `a ∈ Δ` and every `n`-th root `β` of `a`. The isomorphism is the Kummer pairing
`TauCeti.kummerPairing`. -/
theorem exists_algEquiv_kummerField_mulEquiv
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    ∃ e : (kummerField E n Δ ≃ₐ[K] kummerField E n Δ) ≃*
        (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K),
      ∀ (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) (a : Δ) (β : kummerField E n Δ),
        β ^ n = algebraMap K _ ((a : Kˣ) : K) →
          τ β = algebraMap K _ ((e τ (QuotientGroup.mk a) : Kˣ) : K) * β :=
  ⟨kummerPairingEquiv hroots,
    fun τ a _ hβ ↦ by
      rw [kummerPairingEquiv_apply, apply_eq_algebraMap_kummerPairing_mul hroots τ a hβ]⟩

end TauCeti
