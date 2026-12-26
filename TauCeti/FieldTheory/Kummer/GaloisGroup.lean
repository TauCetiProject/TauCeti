/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Degree

import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import TauCeti.RingTheory.RootsOfUnity.Basic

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

open IntermediateField

namespace TauCeti

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K E] {n : ℕ} {Δ : Subgroup Kˣ}

/-- A chosen `n`-th root in `K(Δ^{1/n})` of an element of `Δ`. -/
private noncomputable def kummerRoot (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (b : Δ) : kummerField E n Δ :=
  (exists_pow_eq_kummerField hroots b b.property).choose

private theorem kummerRoot_pow (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (b : Δ) :
    kummerRoot hroots b ^ n = algebraMap K _ ((b : Kˣ) : K) :=
  (exists_pow_eq_kummerField hroots b b.property).choose_spec

variable [NeZero n] [HasEnoughRootsOfUnity K n]

/-- The character `τ ↦ τ β / β` of the Galois group, with values in `μₙ(K)`, for the chosen
`n`-th root `β` of `b ∈ Δ`. -/
private noncomputable def kummerPairingAux (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (b : Δ) : (kummerField E n Δ ≃ₐ[K] kummerField E n Δ) →* rootsOfUnity n K :=
  (rootsOfUnityEquivOfPrimitiveRoots (algebraMap K (kummerField E n Δ)).injective
      (HasEnoughRootsOfUnity.primitiveRoots_nonempty K n)).symm.toMonoidHom.comp
    (kummerCharacterOfPowEq (ne_zero_of_pow_eq_algebraMap (kummerRoot_pow hroots b))
      (kummerRoot_pow hroots b))

private theorem algebraMap_kummerPairingAux
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (b : Δ)
    (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) {β : kummerField E n Δ}
    (hβ : β ^ n = algebraMap K _ ((b : Kˣ) : K)) :
    algebraMap K _ ((kummerPairingAux hroots b τ : Kˣ) : K) = τ β / β := by
  rw [kummerPairingAux, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    rootsOfUnityEquivOfPrimitiveRoots_symm_apply, coe_kummerCharacterOfPowEq_apply]
  exact (τ.apply_div_self_eq_of_pow_eq (hβ.trans (kummerRoot_pow hroots b).symm)).symm

/-- The Kummer pairing is trivial at the `n`-th powers of units of `K`. -/
private theorem kummerPairingAux_eq_one (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    {b : Δ} (hb : b ∈ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) :
    kummerPairingAux hroots b = 1 := by
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hb
  refine MonoidHom.ext fun τ ↦ Subtype.ext <| Units.ext <|
    (algebraMap K (kummerField E n Δ)).injective ?_
  rw [algebraMap_kummerPairingAux hroots b τ (β := algebraMap K (kummerField E n Δ) (c : K))
    (by rw [← map_pow, ← hc, powMonoidHom_apply, Units.val_pow_eq_pow_val]),
    AlgEquiv.commutes, div_self (by simp), one_apply, OneMemClass.coe_one,
    Units.val_one, map_one]

/-- The Kummer pairing is multiplicative in the element of `Δ`. -/
private theorem kummerPairingAux_mul (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (a b : Δ) :
    kummerPairingAux hroots (a * b) = kummerPairingAux hroots a * kummerPairingAux hroots b := by
  refine MonoidHom.ext fun τ ↦ Subtype.ext <| Units.ext <|
    (algebraMap K (kummerField E n Δ)).injective ?_
  rw [algebraMap_kummerPairingAux hroots (a * b) τ (β := kummerRoot hroots a * kummerRoot hroots b)
    (by rw [mul_pow, kummerRoot_pow, kummerRoot_pow, Subgroup.coe_mul, Units.val_mul, map_mul]),
    mul_apply, Subgroup.coe_mul, Units.val_mul, map_mul, map_mul,
    algebraMap_kummerPairingAux hroots a τ (kummerRoot_pow hroots a),
    algebraMap_kummerPairingAux hroots b τ (kummerRoot_pow hroots b), mul_div_mul_comm]

/-- **The Kummer pairing.** For an automorphism `τ` of `K(Δ^{1/n})` over `K`, the character
`b ↦ τ β / β` of `Δ / (Δ ∩ (Kˣ)ⁿ)` with values in the `n`-th roots of unity of `K`, where `β` is
any `n`-th root of `b` (`TauCeti.algebraMap_kummerPairing_apply`). -/
noncomputable def kummerPairing (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    (kummerField E n Δ ≃ₐ[K] kummerField E n Δ) →*
      (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) :=
  MonoidHom.flip <| QuotientGroup.lift _
    { toFun := kummerPairingAux hroots
      map_one' := kummerPairingAux_eq_one hroots (one_mem _)
      map_mul' := kummerPairingAux_mul hroots }
    fun _ hb ↦ kummerPairingAux_eq_one hroots hb

/-- **The Kummer pairing formula.** `⟨τ, b⟩ = τ β / β` for every `n`-th root `β` of `b ∈ Δ` in
`K(Δ^{1/n})`. -/
theorem algebraMap_kummerPairing_apply (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) (b : Δ) {β : kummerField E n Δ}
    (hβ : β ^ n = algebraMap K _ ((b : Kˣ) : K)) :
    algebraMap K _ ((kummerPairing hroots τ (QuotientGroup.mk b) : Kˣ) : K) = τ β / β :=
  algebraMap_kummerPairingAux hroots b τ hβ

/-- An automorphism `τ` of `K(Δ^{1/n})` multiplies every `n`-th root `β` of `b ∈ Δ` by the
Kummer pairing `⟨τ, b⟩`. -/
theorem kummerPairing_apply_mul (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) (b : Δ) {β : kummerField E n Δ}
    (hβ : β ^ n = algebraMap K _ ((b : Kˣ) : K)) :
    τ β = algebraMap K _ ((kummerPairing hroots τ (QuotientGroup.mk b) : Kˣ) : K) * β := by
  rw [algebraMap_kummerPairing_apply hroots τ b hβ,
    div_mul_cancel₀ _ (ne_zero_of_pow_eq_algebraMap hβ)]

/-- An automorphism of `K(Δ^{1/n})` over `K` is determined by its Kummer pairing. -/
theorem kummerPairing_injective (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Injective (kummerPairing hroots) := by
  intro σ τ h
  refine AlgEquiv.coe_toAlgHom_injective <|
    algHom_ext_of_eq_adjoin K kummerField_def fun x ⟨a, ha, hx⟩ ↦ ?_
  have hy : (⟨x, mem_kummerField_of_pow_eq ha hx⟩ : kummerField E n Δ) ^ n =
      algebraMap K _ ((⟨a, ha⟩ : Δ) : Kˣ) := Subtype.ext (by simpa using hx)
  have hστ := kummerPairing_apply_mul hroots σ _ hy
  rwa [h, ← kummerPairing_apply_mul hroots τ _ hy] at hστ

/-- When `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`, every character of `Δ / (Δ ∩ (Kˣ)ⁿ)` with values in
`μₙ(K)` is the Kummer pairing of a unique automorphism of `K(Δ^{1/n})`. -/
theorem kummerPairing_bijective [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Bijective (kummerPairing hroots) := by
  set Q := Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ
  have : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero⟩
  -- Characters with values in `μₙ(K)` are characters with values in `K`.
  have hpost : Function.Injective fun χ : Q →* rootsOfUnity n K ↦
      ((Units.coeHom K).comp (rootsOfUnity n K).subtype).comp χ :=
    fun χ ψ h ↦ MonoidHom.ext fun a ↦ Subtype.ext <| Units.ext <| DFunLike.congr_fun h a
  have : Finite (Q →* rootsOfUnity n K) := .of_injective _ hpost
  refine (kummerPairing_injective hroots).bijective_of_nat_card_le ?_
  rw [IsGalois.card_aut_eq_finrank, finrank_kummerField hroots]
  exact (Nat.card_le_card_of_injective _ hpost).trans (natCard_monoidHom_le Q K)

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
