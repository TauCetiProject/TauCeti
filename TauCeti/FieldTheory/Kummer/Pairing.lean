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
an `n`-th root. The **Kummer pairing** of the Kummer field `L = K(Δ^{1/n})` of
`TauCeti.FieldTheory.Kummer.Degree` is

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

## Main definitions

* `TauCeti.kummerPairing`: the homomorphism `τ ↦ ⟨τ, ·⟩` from `Gal(K(Δ^{1/n})/K)` to the
  characters `Δ ⧸ (Δ ∩ (Kˣ)ⁿ) →* rootsOfUnity n K`.

## Main results

* `TauCeti.algebraMap_kummerPairing_mk`, `TauCeti.apply_eq_algebraMap_kummerPairing_mul`: the
  value `⟨τ, a⟩` is `τ β / β` for every `n`-th root `β` of `a`, so `τ β = ⟨τ, a⟩ β`.
* `TauCeti.kummerPairing_injective`: an automorphism is determined by its Kummer character.
* `TauCeti.kummerPairing_bijective`: the pairing is perfect when `Δ ∩ (Kˣ)ⁿ` has finite index in
  `Δ`.
* `TauCeti.exists_algEquiv_kummerField_mulEquiv`: **the Galois group of a Kummer extension** is
  isomorphic to `Hom(Δ ⧸ (Δ ∩ (Kˣ)ⁿ), μₙ(K))`, through an isomorphism `e` with `τ β = e(τ)(a) β`
  whenever `βⁿ = a`.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer (2002), Chapter VI, §8,
  Theorem 8.1, which states the dual form `Δ/(Kˣ)ⁿ ≅ Hom(Gal(K(Δ^{1/n})/K), μₙ)`.
* J. S. Milne, *Fields and Galois Theory*, v5.10, proof of Theorem 5.30 and Remark 5.32.
-/

public section

open IntermediateField

namespace TauCeti

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K E] {n : ℕ} [NeZero n]
  [HasEnoughRootsOfUnity K n]

section BaseCharacter

variable {L : Type*} [Field L] [Algebra K L]

/-- The Kummer character `σ ↦ σ y / y` of a nonzero `n`-th root `y` of an element of `K`, with
values read in the `n`-th roots of unity of `K`. -/
private noncomputable def baseKummerCharacter {y : L} {a : K} (hy0 : y ≠ 0)
    (hy : y ^ n = algebraMap K L a) : (L ≃ₐ[K] L) →* rootsOfUnity n K :=
  (rootsOfUnityEquivOfPrimitiveRoots (algebraMap K L).injective
    ((HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n).elim fun ζ hζ ↦
      ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).2 hζ⟩)).symm.toMonoidHom.comp
    (kummerCharacterOfPowEq hy0 hy)

private theorem algebraMap_baseKummerCharacter {y : L} {a : K} (hy0 : y ≠ 0)
    (hy : y ^ n = algebraMap K L a) (σ : L ≃ₐ[K] L) :
    algebraMap K L ((baseKummerCharacter hy0 hy σ : Kˣ) : K) = σ y / y := by
  rw [baseKummerCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    rootsOfUnityEquivOfPrimitiveRoots_symm_apply, coe_kummerCharacterOfPowEq_apply]

omit [NeZero n] [HasEnoughRootsOfUnity K n] in
/-- Two `n`-th roots of unity of `K` agree when their images in `L` do. -/
private theorem rootsOfUnity_ext_algebraMap {z w : rootsOfUnity n K}
    (h : algebraMap K L ((z : Kˣ) : K) = algebraMap K L ((w : Kˣ) : K)) : z = w :=
  Subtype.ext (Units.ext ((algebraMap K L).injective h))

end BaseCharacter

variable {Δ : Subgroup Kˣ}

/-- A chosen `n`-th root of `a ∈ Δ` in `K(Δ^{1/n})`. -/
private noncomputable def kummerRoot (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (a : Δ) : kummerField E n Δ :=
  (exists_pow_eq_kummerField hroots a a.property).choose

omit [NeZero n] [HasEnoughRootsOfUnity K n] in
private theorem kummerRoot_pow (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (a : Δ) :
    kummerRoot hroots a ^ n = algebraMap K (kummerField E n Δ) ((a : Kˣ) : K) :=
  (exists_pow_eq_kummerField hroots a a.property).choose_spec

/-- The Kummer characters `τ ↦ τ β / β` of the elements `a ∈ Δ`, for a chosen `n`-th root `β` of
`a`, as a homomorphism in `a`. -/
private noncomputable def kummerCharacterHom
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Δ →* ((kummerField E n Δ ≃ₐ[K] kummerField E n Δ) →* rootsOfUnity n K) where
  toFun a := baseKummerCharacter (ne_zero_of_pow_eq_algebraMap (kummerRoot_pow hroots a))
    (kummerRoot_pow hroots a)
  map_one' := MonoidHom.ext fun σ ↦ rootsOfUnity_ext_algebraMap (L := kummerField E n Δ) <| by
    rw [algebraMap_baseKummerCharacter, σ.apply_div_self_eq_one_of_pow_eq (n := n) (c := 1)
      (by simp [kummerRoot_pow])]
    simp
  map_mul' a b := MonoidHom.ext fun σ ↦ rootsOfUnity_ext_algebraMap (L := kummerField E n Δ) <| by
    simp only [mul_apply, Subgroup.coe_mul, Units.val_mul, map_mul,
      algebraMap_baseKummerCharacter]
    exact σ.apply_div_self_eq_mul_of_pow_eq (n := n) (by simp [mul_pow, kummerRoot_pow])

private theorem algebraMap_kummerCharacterHom_apply
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (a : Δ)
    (σ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) :
    algebraMap K _ ((kummerCharacterHom hroots a σ : Kˣ) : K) =
      σ (kummerRoot hroots a) / kummerRoot hroots a :=
  algebraMap_baseKummerCharacter _ _ σ

/-- The Kummer character of an element of `Δ` that is an `n`-th power in `K` is trivial. -/
private theorem le_ker_kummerCharacterHom
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ ≤ (kummerCharacterHom hroots).ker := by
  intro a ha
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 ha
  refine MonoidHom.mem_ker.2 <| MonoidHom.ext fun σ ↦
    rootsOfUnity_ext_algebraMap (L := kummerField E n Δ) ?_
  rw [algebraMap_kummerCharacterHom_apply, σ.apply_div_self_eq_one_of_pow_eq (n := n) (c := c)
    (by simp [kummerRoot_pow, ← hc])]
  simp

/-- **The Kummer pairing.** Let `K` contain the `n`-th roots of unity and let every element of `Δ`
have an `n`-th root in `E`. For `τ` in the Galois group of `K(Δ^{1/n})/K`, `⟨τ, a⟩ = τ β / β`,
for any `n`-th root `β` of `a ∈ Δ`, is an `n`-th root of unity of `K` which only depends on the
class of `a` modulo `n`-th powers; this is the homomorphism `τ ↦ ⟨τ, ·⟩` into the characters of
`Δ ⧸ (Δ ∩ (Kˣ)ⁿ)`. Its values are characterized by `TauCeti.algebraMap_kummerPairing_mk`. -/
noncomputable def kummerPairing (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    (kummerField E n Δ ≃ₐ[K] kummerField E n Δ) →*
      (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) :=
  (QuotientGroup.lift _ (kummerCharacterHom hroots) (le_ker_kummerCharacterHom hroots)).flip

/-- **The value of the Kummer pairing**, read in `K(Δ^{1/n})`: `⟨τ, a⟩ = τ β / β` for every
`n`-th root `β` of `a ∈ Δ`. -/
theorem algebraMap_kummerPairing_mk (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) (a : Δ) {β : kummerField E n Δ}
    (hβ : β ^ n = algebraMap K _ ((a : Kˣ) : K)) :
    algebraMap K _ ((kummerPairing hroots τ (QuotientGroup.mk a) : Kˣ) : K) = τ β / β := by
  rw [kummerPairing, MonoidHom.flip_apply, QuotientGroup.lift_mk,
    algebraMap_kummerCharacterHom_apply, τ.apply_div_self_eq_of_pow_eq
    (hβ.trans (kummerRoot_pow hroots a).symm)]

/-- **An automorphism moves an `n`-th root by the Kummer pairing**: `τ β = ⟨τ, a⟩ β` for every
`n`-th root `β` of `a ∈ Δ`. -/
theorem apply_eq_algebraMap_kummerPairing_mul
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (τ : kummerField E n Δ ≃ₐ[K] kummerField E n Δ) (a : Δ) {β : kummerField E n Δ}
    (hβ : β ^ n = algebraMap K _ ((a : Kˣ) : K)) :
    τ β = algebraMap K _ ((kummerPairing hroots τ (QuotientGroup.mk a) : Kˣ) : K) * β := by
  rw [algebraMap_kummerPairing_mk hroots τ a hβ,
    div_mul_cancel₀ _ (ne_zero_of_pow_eq_algebraMap hβ)]

/-- **An automorphism of `K(Δ^{1/n})/K` is determined by its Kummer character**, since the `n`-th
roots of the elements of `Δ` generate `K(Δ^{1/n})`. No finiteness is needed. -/
theorem kummerPairing_injective (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Injective (kummerPairing hroots) := by
  intro σ τ h
  refine AlgEquiv.coe_toAlgHom_injective <|
    algHom_ext_of_eq_adjoin K kummerField_def fun x ⟨a, ha, hx⟩ ↦ ?_
  have hy : (⟨x, mem_kummerField_of_pow_eq ha hx⟩ : kummerField E n Δ) ^ n =
      algebraMap K _ (((⟨a, ha⟩ : Δ) : Kˣ) : K) :=
    Subtype.ext (by simpa using hx)
  rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
    apply_eq_algebraMap_kummerPairing_mul hroots σ _ hy,
    apply_eq_algebraMap_kummerPairing_mul hroots τ _ hy, h]

/-- **The Kummer pairing is perfect.** If `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`, every character of
`Δ ⧸ (Δ ∩ (Kˣ)ⁿ)` with values in the `n`-th roots of unity of `K` is the Kummer character of a
unique automorphism of `K(Δ^{1/n})/K`. -/
theorem kummerPairing_bijective [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Bijective (kummerPairing hroots) := by
  set Q := Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ
  have : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero⟩
  -- Characters with values in `μₙ(K)` embed in the characters with values in `K`, of which there
  -- are at most `#Q` by Dedekind's bound.
  let ι : rootsOfUnity n K →* K := (Units.coeHom K).comp (rootsOfUnity n K).subtype
  have hι : Function.Injective fun χ : Q →* rootsOfUnity n K ↦ ι.comp χ := fun χ ψ h ↦
    MonoidHom.ext fun a ↦ Subtype.ext (Units.ext (DFunLike.congr_fun h a))
  have : Finite (Q →* rootsOfUnity n K) := Finite.of_injective _ hι
  refine (kummerPairing_injective hroots).bijective_of_nat_card_le ?_
  rw [IsGalois.card_aut_eq_finrank, finrank_kummerField hroots]
  exact (Nat.card_le_card_of_injective _ hι).trans (natCard_monoidHom_le _ _)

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
  ⟨MulEquiv.ofBijective _ (kummerPairing_bijective hroots),
    fun τ a _ hβ ↦ apply_eq_algebraMap_kummerPairing_mul hroots τ a hβ⟩

end TauCeti
