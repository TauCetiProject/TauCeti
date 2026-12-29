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

Let `K` be a field containing the `n`-th roots of unity (`HasEnoughRootsOfUnity K n`), let `Δ` be a
subgroup of `Kˣ`, and let `E` be an extension of `K` in which every element of `Δ` has an `n`-th
root. The **Kummer pairing** sends an automorphism `τ` of the Kummer field `K(Δ^{1/n})`
(`TauCeti.kummerField E n Δ`) and an element `b ∈ Δ` to `τ β / β`, for any `β` with `βⁿ = b`. Its
value is an `n`-th root of unity of `K`, independent of the choice of `β`, and trivial when `b` is
an `n`-th power in `K`; so `τ` gives a character of `Δ / (Δ ∩ (Kˣ)ⁿ)` with values in `μₙ(K)`.

When `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`, the map `τ ↦ ⟨τ, ·⟩` is an isomorphism
`Gal(K(Δ^{1/n})/K) ≃* Hom(Δ / (Δ ∩ (Kˣ)ⁿ), μₙ(K))`: it is injective because the `n`-th roots of the
elements of `Δ` generate `K(Δ^{1/n})`, and both groups have `[Δ : Δ ∩ (Kˣ)ⁿ]` elements at most, the
Galois group exactly (`TauCeti.finrank_kummerField`) and the characters by Dedekind's bound
(`TauCeti.natCard_monoidHom_le`).

## Main definitions

* `TauCeti.kummerPairing`: the Kummer pairing, as a homomorphism from the Galois group of
  `K(Δ^{1/n})/K` to the characters of `Δ / (Δ ∩ (Kˣ)ⁿ)` with values in `μₙ(K)`.
* `TauCeti.kummerPairingEquiv`: the same map as an isomorphism, when `Δ ∩ (Kˣ)ⁿ` has finite index
  in `Δ` (`TauCeti.kummerPairingEquiv_apply`).

## Main results

* `TauCeti.algebraMap_kummerPairing_apply`: `⟨τ, b⟩ = τ β / β` for every `β` with `βⁿ = b`, and
  `TauCeti.kummerPairing_apply_mul`: `τ β = ⟨τ, b⟩ β`.
* `TauCeti.kummerPairing_injective`, `TauCeti.kummerPairing_bijective`.
* `TauCeti.exists_algEquiv_kummerField_mulEquiv`: inside an algebraically closed field `Ω`,
  `Gal(K(Δ^{1/n})/K) ≃* Hom(Δ / (Δ ∩ (Kˣ)ⁿ), μₙ(K))` with `τ β = e(τ)(b) β` whenever `βⁿ = b`.

## References

* S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics 211, Springer (2002),
  Chapter VI, §8, Theorem 8.1, pp. 294–295 (which states the dual form
  `Δ / (Kˣ)ⁿ ≃ Hom(Gal, μₙ)`).
* J. S. Milne, *Fields and Galois Theory*, v5.10 (2022), the isomorphism in the proof of
  Theorem 5.30 and the pairing of Remark 5.32, p. 76.

The pairing and its injectivity are adapted from `POLY.kummerPairingHom` and
`POLY.nonempty_algEquiv_kummerField_mulEquiv` in `POLY/Galois/Kummer.lean` of B. Braams,
`lean-POLY` (<https://github.com/bjbraams/lean-POLY>), which gives the isomorphism without the
explicit pairing formula.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K E] {n : ℕ} {Δ : Subgroup Kˣ}
variable [NeZero n] [HasEnoughRootsOfUnity K n]

/-- When `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`, every character of `Δ / (Δ ∩ (Kˣ)ⁿ)` with values in
`μₙ(K)` is the Kummer pairing of a unique automorphism of `K(Δ^{1/n})`. -/
theorem kummerPairing_bijective [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Bijective (kummerPairing hroots) := by
  set Q := Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ
  obtain ⟨e⟩ : Nonempty (Q ≃ (kummerField E n Δ ≃ₐ[K] kummerField E n Δ)) := by
    apply Finite.card_eq.mp
    rw [IsGalois.card_aut_eq_finrank, finrank_kummerField hroots,
      Subgroup.relIndex, Subgroup.index_eq_card]
  exact (e.bijective_comp (kummerPairing hroots)).mp <|
    bijective_of_injective_to_monoidHom
      (ι := (Units.coeHom K).comp (rootsOfUnity n K).subtype) rootsOfUnity.coe_injective
      ((kummerPairing_injective hroots).comp e.injective)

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

/-- **The Galois group of a Kummer extension and the Kummer pairing.** Let `Ω` be an
algebraically closed extension of `K`. If `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`, there is an
isomorphism `e : Gal(K(Δ^{1/n})/K) ≃* Hom(Δ / (Δ ∩ (Kˣ)ⁿ), μₙ(K))` with `τ β = e(τ)(b) β` for
every automorphism `τ`, every `b ∈ Δ` and every `β` with `βⁿ = b`. -/
theorem exists_algEquiv_kummerField_mulEquiv (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ] :
    ∃ e : (kummerField Ω n Δ ≃ₐ[K] kummerField Ω n Δ) ≃*
        (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K),
      ∀ (τ : kummerField Ω n Δ ≃ₐ[K] kummerField Ω n Δ) (b : Δ) (β : kummerField Ω n Δ),
        β ^ n = algebraMap K (kummerField Ω n Δ) ((b : Kˣ) : K) →
          τ β = algebraMap K (kummerField Ω n Δ)
            (((e τ (QuotientGroup.mk b) : rootsOfUnity n K) : Kˣ) : K) * β := by
  have hroots : ∀ a ∈ Δ, ∃ x : Ω, x ^ n = algebraMap K Ω a := fun _ _ ↦
    IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos n)
  exact ⟨kummerPairingEquiv hroots, fun τ b β hβ ↦ by
    rw [kummerPairingEquiv_apply, kummerPairing_apply_mul hroots τ b hβ]⟩

end TauCeti
