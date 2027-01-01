/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Degree

import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.FieldTheory.Kummer.Independent
import TauCeti.GroupTheory.Finiteness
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
* `TauCeti.exists_algEquiv_forall_apply_eq_mul_of_forall_pow_eq_prod_zpow`: finitely many Kummer
  radicals can be moved at once by any roots of unity which respect their relations.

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

omit [NeZero n] [HasEnoughRootsOfUnity K n] in
/-- Roots of unity `η i` which respect every relation among the `u i` modulo `n`-th powers are the
values of a character of the group generated by the `u i`, modulo its `n`-th powers. -/
private theorem exists_monoidHom_apply_mk_eq {ι : Type*} [Fintype ι] (u : ι → Kˣ)
    (η : ι → rootsOfUnity n K)
    (hη : ∀ (e : ι → ℤ) (y : Kˣ), y ^ n = ∏ i, u i ^ e i → ∏ i, η i ^ e i = 1) :
    ∃ χ : Subgroup.closure (Set.range u) ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf
        (Subgroup.closure (Set.range u)) →* rootsOfUnity n K,
      ∀ i, χ (QuotientGroup.mk ⟨u i, Subgroup.subset_closure (Set.mem_range_self i)⟩) = η i := by
  classical
  set Δ : Subgroup Kˣ := Subgroup.closure (Set.range u)
  have hu (i : ι) : u i ∈ Δ := Subgroup.subset_closure (Set.mem_range_self i)
  -- The monomials in the `u i`, as a surjection from the exponent vectors onto `Δ`.
  let g : Multiplicative (ι → ℤ) →* Δ :=
    { toFun e := ⟨∏ i, u i ^ e.toAdd i, prod_mem fun i _ ↦ zpow_mem (hu i) _⟩
      map_one' := by ext1; simp
      map_mul' a b := by ext1; simp [zpow_add, Finset.prod_mul_distrib] }
  have hg_apply (e) : (g e : Kˣ) = ∏ i, u i ^ e.toAdd i := rfl
  have hg : Function.Surjective g := fun x ↦ by
    obtain ⟨e, he⟩ := Subgroup.mem_closure_range_iff_of_fintype.mp x.property
    exact ⟨.ofAdd e, Subtype.ext he.symm⟩
  let f : Multiplicative (ι → ℤ) →* rootsOfUnity n K :=
    { toFun e := ∏ i, η i ^ e.toAdd i
      map_one' := by simp
      map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib] }
  have hf_apply (e) : f e = ∏ i, η i ^ e.toAdd i := rfl
  set N := (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ
  have hker : ((QuotientGroup.mk' N).comp g).ker ≤ f.ker := fun e he ↦ by
    obtain ⟨y, hy⟩ := Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp he)
    rw [powMonoidHom_apply, hg_apply] at hy
    rw [MonoidHom.mem_ker, hf_apply]
    exact hη e.toAdd y hy
  let χ : Δ ⧸ N →* rootsOfUnity n K :=
    ((QuotientGroup.mk' N).comp g).liftOfSurjective
      ((QuotientGroup.mk'_surjective N).comp hg) ⟨f, hker⟩
  have hsingle {M : Type _} [CommGroup M] (v : ι → M) (i : ι) :
      ∏ j, v j ^ (Pi.single i (1 : ℤ) : ι → ℤ) j = v i := by
    simp [Pi.single_apply, apply_ite]
  refine ⟨χ, fun i ↦ ?_⟩
  have hx : g (.ofAdd (Pi.single i 1)) = ⟨u i, hu i⟩ := Subtype.ext (hsingle u i)
  have hχ : χ (QuotientGroup.mk (g (.ofAdd (Pi.single i 1)))) = f (.ofAdd (Pi.single i 1)) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  rw [← hx, hχ, hf_apply]
  exact hsingle η i

/-- **Moving Kummer radicals simultaneously.** Let `K` contain the `n`-th roots of unity, let
`α i ^ n = u i` in a normal extension `F` of `K`, and let `η i` be `n`-th roots of unity. Suppose
that every relation `y ^ n = ∏ i, u i ^ e i` in `K` is respected by the `η i`. Then some
automorphism of `F` over `K` sends every `α i` to `η i * α i`. -/
theorem exists_algEquiv_forall_apply_eq_mul_of_forall_pow_eq_prod_zpow {F ι : Type*} [Field F]
    [Algebra K F] [Normal K F] [Fintype ι] (u : ι → Kˣ) {α : ι → F}
    (hα : ∀ i, α i ^ n = algebraMap K F (u i)) (η : ι → rootsOfUnity n K)
    (hη : ∀ (e : ι → ℤ) (y : Kˣ), y ^ n = ∏ i, u i ^ e i → ∏ i, η i ^ e i = 1) :
    ∃ σ : F ≃ₐ[K] F, ∀ i, σ (α i) = algebraMap K F ((η i : Kˣ) : K) * α i := by
  set Δ : Subgroup Kˣ := Subgroup.closure (Set.range u)
  have hu (i : ι) : u i ∈ Δ := Subgroup.subset_closure (Set.mem_range_self i)
  have hroots (a : Kˣ) (ha : a ∈ Δ) : ∃ x : F, x ^ n = algebraMap K F a :=
    (exists_mem_adjoin_range_pow_eq_of_mem_closure hα ha).imp fun _ ↦ And.right
  have : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ :=
    Subgroup.isFiniteRelIndex_range_powMonoidHom_closure (Set.range u)
  obtain ⟨χ, hχ⟩ := exists_monoidHom_apply_mk_eq u η hη
  obtain ⟨τ, hτ⟩ := (kummerPairingEquiv hroots).surjective χ
  refine ⟨τ.liftNormal F, fun i ↦ ?_⟩
  set β : kummerField F n Δ := ⟨α i, mem_kummerField_of_pow_eq (hu i) (hα i)⟩
  have hτβ : τ β = algebraMap K _ ((η i : Kˣ) : K) * β := by
    have hβ : β ^ n = algebraMap K _ ((u i : Kˣ) : K) := Subtype.ext <| by simpa [β] using hα i
    rw [apply_eq_algebraMap_kummerPairing_mul hroots τ ⟨u i, hu i⟩ hβ,
      ← kummerPairingEquiv_apply, hτ, hχ]
  have := τ.liftNormal_commutes F β
  rwa [hτβ, map_mul] at this

end TauCeti
