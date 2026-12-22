/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Module
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Tame
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

import TauCeti.Algebra.CharP.Quotient
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Tame generator families and the removal of ramification

Let `E` be a number field, `E^alg = AlgebraicClosure E` and `G_E = Gal(E^alg/E)`. Let `V` be an
abelian group on which `G_E` acts through a homomorphism `ρ : G_E →* Λ` to a ring acting on `V`,
and let `z : G_E → V` be a locally constant cocycle, `z(gh) = z(g) + ρ(g) z(h)`. At a finite
place `v` of `E` where every inertia group acts trivially on `V`, and with `V` killed by an
integer prime to `v`, the cocycle is unramified at `v`, that is it vanishes on the inertia groups
of all places of `E^alg` above `v`, as soon as it vanishes at one tame generator of inertia at one
place above `v`. For a CM field, a tame generator `γ` at a place `A` above `v` gives the tame
generator `(γ^c)⁻¹` at the conjugate place `c • A` above `conj v`, where `c` is a ring automorphism
of `E^alg` restricting to complex conjugation and `γ^c = c γ c⁻¹`.

A **tame generator family** for a prime `ℓ` and `ν ≥ 0` (`TauCeti.GaloisRep.IsTameGeneratorFamily`)
consists of finite places `w j` of `E` not above `ℓ`, a tame generator `τ j` of inertia at some
place of `E^alg` above `w j`, and elements `φ j` of `G_E` with `cyc(φ j) ≡ 1 mod ℓ^ν`, that is
fixing the roots of unity of order `ℓ^ν`.

## Main definitions

* `TauCeti.GaloisRep.IsTameGeneratorFamily`: a tame generator family.

## Main results

* `TauCeti.GaloisRep.apply_eq_zero_of_mem_map_inertiaSubgroup_smul`: a cocycle vanishing on the
  inertia group of a place vanishes at the elements of the inertia group of a conjugate place that
  act trivially.
* `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt`: a cocycle vanishing
  at a tame generator above `v` vanishes on the inertia above `v`.
* `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_conjPlace_of_isTameGeneratorAt`: a cocycle
  vanishing at `(γ^c)⁻¹`, for a tame generator `γ` above `v`, vanishes on the inertia above
  `conj v`.
* `TauCeti.GaloisRep.IsTameGeneratorFamily.mem_cocycleSelmerModule_of_apply_eq_zero`: **killing
  tame generators removes ramification.** A cocycle unramified outside `S` and the places `w j`
  and `conj (w j)`, vanishing at `τ j` whenever `w j ∉ S` and at `(τ j ^ c)⁻¹` whenever
  `conj (w j) ∉ S`, is unramified outside `S`.
* `TauCeti.GaloisRep.IsTameGeneratorFamily.pow_dvd_cyclotomicCharacter_pow_sub_one`: every power
  of the cyclotomic character is `≡ 1 mod ℓ^ν` at `φ j`.

## Provenance

Adapted from the folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6, file
`src/New/Congruences/FirstOrder/EvenClasses.lean` (`New.Selmer.IsTameGeneratorFamily`,
`New.Selmer.withConjInv`,
`New.Selmer.IsTameGeneratorFamily.cyclotomicInv_withConjInv_eq_one_and_dvd`, of which the
statement at the `φ j` is ported, and
`New.Selmer.IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero`).
The places `w j` are height-one primes of `𝓞 E` here, the tame generators are
`ValuationSubring.IsTameGeneratorAt`, and the family is stated without `withConjInv`, the
conjugate inverses `(τ j ^ c)⁻¹` being written out where they are used. There the vanishing at the
tame generators and at their conjugate inverses is assumed at all indices; here it is assumed only
where the place is outside `S`. The one-place statements are new: they apply the tame detection on
inertia (`TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt`) at one place
and move it to the other places above `v` by conjugation in `G_E`.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField groupCohomology
open scoped Pointwise

namespace TauCeti.GaloisRep

section Conjugation

variable {K L Λ V : Type*} [Field K] [Field L] [Algebra K L] [Monoid Λ] [AddCommGroup V]
  [DistribMulAction Λ V] (ρ : (L ≃ₐ[K] L) →* Λ) {z : (L ≃ₐ[K] L) → V}

/-- **Vanishing on inertia moves to the conjugate places.** Let `Gal(L/K)` act on `V` through
`ρ`, and let `z` be a cocycle, `z(gh) = z(g) + ρ(g) z(h)`, vanishing on the inertia group of a
place `A` of `L`. Then `z` vanishes at every element `g` of the inertia group of a conjugate
place `σ • A` that acts trivially on `V`. -/
theorem apply_eq_zero_of_mem_map_inertiaSubgroup_smul (hz : ∀ g h, z (g * h) = z g + ρ g • z h)
    {A : ValuationSubring L}
    (hA : ∀ i ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype, z i = 0)
    (σ : L ≃ₐ[K] L) {g : L ≃ₐ[K] L}
    (hg : g ∈ ((σ • A).inertiaSubgroup K).map ((σ • A).decompositionSubgroup K).subtype)
    (hgV : ∀ x : V, ρ g • x = x) : z g = 0 := by
  -- `σ` intertwines `h = σ⁻¹ g σ` with `g`, so `h` lies in the inertia group of `A`
  have hsemi : Function.Semiconj ⇑(σ : L ≃+* L) ⇑(σ⁻¹ * g * σ) ⇑g := fun x ↦ by
    simp
  -- both translates are the image of `A` under the ring automorphism `σ`
  have hσA : (σ : L ≃+* L) • A = σ • A := rfl
  have hh : z (σ⁻¹ * g * σ) = 0 :=
    hA _ ((ValuationSubring.mem_map_inertiaSubgroup_smul_iff_of_semiconj hsemi A).mp
      (by rw [hσA]; exact hg))
  have h1 : z 1 = 0 := by simpa using hz 1 1
  -- `z g = z σ + ρ (g σ) z σ⁻¹ = z σ + ρ σ z σ⁻¹ = z (σ σ⁻¹) = 0`
  calc z g = z (σ * (σ⁻¹ * g * σ) * σ⁻¹) := by group
    _ = z σ + ρ (g * σ) • z σ⁻¹ := by
      rw [hz, hz, hh, smul_zero, add_zero, show σ * (σ⁻¹ * g * σ) = g * σ by group]
    _ = z σ + ρ σ • z σ⁻¹ := by rw [map_mul, mul_smul, hgV]
    _ = 0 := by rw [← hz, mul_inv_cancel, h1]

end Conjugation

section OnePlace

variable {E : Type} [Field E] [NumberField E] {Λ V : Type*} [Ring Λ] [AddCommGroup V]
  [Module Λ V] {ρ : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →* Λ}
  {z : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) → V}


/-- **Killing a tame generator removes the ramification at a place.** Let `v` be a finite place of
the number field `E`, `A` a place of `E^alg` above `v` and `γ` a tame generator of inertia at `A`.
Let `G_E` act on `V` through `ρ`, with every element of the inertia above `v` acting trivially, and
let `V` be killed by an integer `N` prime to `v`. A locally constant cocycle `z` with `z γ = 0`
vanishes on the inertia groups of all places of `E^alg` above `v`. -/
theorem apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt {v : HeightOneSpectrum (𝓞 E)}
    {N : ℕ} (hN : (N : 𝓞 E) ∉ v.asIdeal) (hV : ∀ x : V, N • x = 0)
    (hρ : ∀ g ∈ inertiaAbove E (AlgebraicClosure E) {v}, ∀ x : V, ρ g • x = x)
    (hlc : IsLocallyConstant z) (hz : ∀ g h, z (g * h) = z g + ρ g • z h)
    {A : ValuationSubring (AlgebraicClosure E)} (hA : A.IsCenteredAt v.asIdeal)
    {γ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E} (hγ : A.IsTameGeneratorAt v γ)
    (hzγ : z γ = 0) {g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hg : g ∈ inertiaAbove E (AlgebraicClosure E) {v}) : z g = 0 := by
  -- `A` is the localization of the integral closure at its centre `Q`, a prime over `v`
  set Q := A.valuation.centerIdeal (integralClosure (𝓞 E) (AlgebraicClosure E))
    A.valuation_algebraMap_integralClosure_le_one
  have hAQ : A.IsCenteredAt Q := A.isCenteredAt_centerIdeal _
  have : Q.IsPrime := hAQ.isPrime
  have : Q.LiesOver v.asIdeal := ⟨(hAQ.under.unique hA).symm⟩
  have hAeq : A = Q.valuationSubringAtPrime (AlgebraicClosure E) := hAQ.eq_valuationSubringAtPrime
  -- the action through `ρ`, for which `z` is a cocycle
  let : DistribMulAction (Field.absoluteGaloisGroup E) V := DistribMulAction.compHom V ρ
  have hcoc : IsCocycle₁ (G := Field.absoluteGaloisGroup E) z := fun g h ↦
    (hz g h).trans (add_comm _ _)
  have hinA : ∀ i ∈ inertiaGroup E Q, i ∈ inertiaAbove E (AlgebraicClosure E) {v} := by
    intro i hi
    rw [inertiaGroup_eq_map_inertiaSubgroup Q, ← hAeq] at hi
    exact map_inertiaSubgroup_subset_inertiaAbove (Set.mem_singleton v) hA hi
  have hexp : ∀ i ∈ inertiaGroup E Q, ∀ x : V, i ^ 1 • x = x := fun i hi x ↦ by
    rw [pow_one]
    exact hρ i (hinA i hi) x
  have hM : ∀ x : V, ringChar (𝓞 E ⧸ v.asIdeal) • x = 0 → x = 0 := fun x hx ↦
    Ideal.eq_zero_of_pow_smul_eq_zero_of_ringChar_smul_eq_zero (r := 1) hN
      (by rw [pow_one]; exact hV x) hx
  have h1 : ((1 : ℕ) : 𝓞 E) ∉ v.asIdeal := by
    rw [Nat.cast_one]
    exact v.isPrime.one_notMem
  -- `z` vanishes on the inertia group of `A`
  have hzA : ∀ i ∈ (A.inertiaSubgroup E).map (A.decompositionSubgroup E).subtype, z i = 0 := by
    intro i hi
    have hiQ : i ∈ inertiaGroup E Q := by
      rw [inertiaGroup_eq_map_inertiaSubgroup Q, ← hAeq]
      exact hi
    exact apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt hM h1 hexp
      (fun x ↦ Filter.Eventually.of_forall fun i hi ↦ by simpa using hexp i hi x)
      hcoc hlc (by rw [← hAeq]; exact hγ) hzγ hiQ
  -- every place above `v` is a conjugate `σ • A`
  obtain ⟨w, hw, A', hA', hgA'⟩ := mem_inertiaAbove_iff.mp hg
  rw [Set.mem_singleton_iff] at hw
  subst hw
  have hA'Q : A'.IsCenteredAt (A'.valuation.centerIdeal (integralClosure (𝓞 E) (AlgebraicClosure E))
      A'.valuation_algebraMap_integralClosure_le_one) := A'.isCenteredAt_centerIdeal _
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_isCenteredAt hAQ hA'Q
    ((hAQ.under.unique hA).trans (hA'Q.under.unique hA').symm)
  exact apply_eq_zero_of_mem_map_inertiaSubgroup_smul ρ hz hzA σ hgA' (hρ g hg)

end OnePlace

section CM

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Λ V : Type*} [Ring Λ]
  [AddCommGroup V] [Module Λ V] {ρ : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →* Λ}
  {z : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) → V}
  {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
  (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
    algebraMap E (AlgebraicClosure E) (complexConj E x))

/-- **Killing a conjugate tame generator removes the ramification at the conjugate place.** Let
`E` be a CM field, `c` a ring automorphism of `E^alg` restricting to complex conjugation, `A` a
place of `E^alg` above a finite place `v` and `γ` a tame generator of inertia at `A`. Let `G_E`
act on `V` through `ρ`, with every element of the inertia above `conj v` acting trivially, and let
`V` be killed by an integer `N` prime to `v`. A locally constant cocycle `z` with
`z ((γ^c)⁻¹) = 0`, where `γ^c = c γ c⁻¹`, vanishes on the inertia groups of all places of `E^alg`
above `conj v`. -/
theorem apply_eq_zero_of_mem_inertiaAbove_conjPlace_of_isTameGeneratorAt
    {v : HeightOneSpectrum (𝓞 E)} {N : ℕ} (hN : (N : 𝓞 E) ∉ v.asIdeal) (hV : ∀ x : V, N • x = 0)
    (hρ : ∀ g ∈ inertiaAbove E (AlgebraicClosure E) {v.conjPlace}, ∀ x : V, ρ g • x = x)
    (hlc : IsLocallyConstant z) (hz : ∀ g h, z (g * h) = z g + ρ g • z h)
    {A : ValuationSubring (AlgebraicClosure E)} (hA : A.IsCenteredAt v.asIdeal)
    {γ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E} (hγ : A.IsTameGeneratorAt v γ)
    (hzγ : z ((complexConj E).toRingEquiv.algAutCongr c hc γ)⁻¹ = 0)
    {g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hg : g ∈ inertiaAbove E (AlgebraicClosure E) {v.conjPlace}) : z g = 0 := by
  -- `c • A` lies above `conj v`, and `(γ^c)⁻¹` is a tame generator there
  have hcA := hA.ringEquiv_smul_equivOfRingEquiv (τ := (complexConj E).toRingEquiv) hc
  rw [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj] at hcA
  exact apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt
    ((HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff v N).not.mpr hN) hV hρ hlc hz hcA
    (hγ.of_semiconj (τ := (complexConj E).toRingEquiv) hc (fun x ↦ v.valuation_conjPlace x)
      ((complexConj E).toRingEquiv.semiconj_algAutCongr c hc γ)).inv hzγ hg

end CM

section Family

variable {E : Type} [Field E] [NumberField E] {J : Type*}

variable (ℓ : ℕ) [Fact ℓ.Prime] in
/-- A **tame generator family** for the prime `ℓ` and `ν ≥ 0`: finite places `w j` of `E` not above
`ℓ`, a tame generator `τ j` of inertia at some place of `E^alg` above `w j`, and elements `φ j` of
`G_E` whose `ℓ`-adic cyclotomic character is `≡ 1 mod ℓ^ν`, that is which fix the roots of unity
of order `ℓ^ν`. -/
structure IsTameGeneratorFamily (ν : ℕ) (w : J → HeightOneSpectrum (𝓞 E))
    (τ φ : J → AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) : Prop where
  /-- No `w j` lies above `ℓ`. -/
  natCast_notMem (j : J) : (ℓ : 𝓞 E) ∉ (w j).asIdeal
  /-- The cyclotomic character of `φ j` is `≡ 1 mod ℓ^ν`. -/
  pow_dvd_cyclotomicCharacter_sub_one (j : J) :
    (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter (AlgebraicClosure E) ℓ (φ j).toRingEquiv : ℤ_[ℓ]) - 1
  /-- `τ j` is a tame generator of inertia at a place above `w j`. -/
  exists_isTameGeneratorAt (j : J) : ∃ A : ValuationSubring (AlgebraicClosure E),
    A.IsCenteredAt (w j).asIdeal ∧ A.IsTameGeneratorAt (w j) (τ j)

variable {ℓ : ℕ} [Fact ℓ.Prime] {ν : ℕ} {w : J → HeightOneSpectrum (𝓞 E)}
  {τ φ : J → AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}

/-- In a tame generator family, every power of the cyclotomic character is `≡ 1 mod ℓ^ν` at the
elements `φ j`. -/
theorem IsTameGeneratorFamily.pow_dvd_cyclotomicCharacter_pow_sub_one
    (hw : IsTameGeneratorFamily ℓ ν w τ φ) (j : J) (e : ℕ) :
    (ℓ : ℤ_[ℓ]) ^ ν ∣
      ((cyclotomicCharacter (AlgebraicClosure E) ℓ (φ j).toRingEquiv ^ e : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) -
        1 := by
  rw [Units.val_pow_eq_pow_val]
  exact (hw.pow_dvd_cyclotomicCharacter_sub_one j).trans (sub_one_dvd_pow_sub_one _ e)

/-- In a tame generator family, no `w j` contains a power of `ℓ`. -/
theorem IsTameGeneratorFamily.natCast_pow_notMem (hw : IsTameGeneratorFamily ℓ ν w τ φ) (j : J)
    (e : ℕ) : ((ℓ ^ e : ℕ) : 𝓞 E) ∉ (w j).asIdeal := fun h ↦
  hw.natCast_notMem j ((w j).isPrime.mem_of_pow_mem e (by simpa using h))

end Family

section Selmer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {J : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
  {ν : ℕ} {w : J → HeightOneSpectrum (𝓞 E)} {τ φ : J → AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
  {O Λ V : Type*} [CommSemiring O] [Ring Λ] [Algebra O Λ] [AddCommGroup V] [Module Λ V]
  [Module O V] [IsScalarTower O Λ V] {ρ : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →* Λ}
  {z : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) → V}
  {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
  (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
    algebraMap E (AlgebraicClosure E) (complexConj E x))

/-- **Killing tame generators removes ramification.** Let `(w, τ, φ)` be a tame generator family
for `ℓ` over a CM field `E`, `c` a ring automorphism of `E^alg` restricting to complex conjugation,
and `V` killed by a power of `ℓ`, with `G_E` acting through `ρ` and the inertia above each `w j`
and `conj (w j)` outside `S` acting trivially. Let `z` be a member of the Selmer module of
cocycles unramified outside `T ⊆ S ∪ {w j} ∪ {conj (w j)}` with relations `L`. If `z (τ j) = 0`
whenever `w j ∉ S` and `z ((τ j ^ c)⁻¹) = 0` whenever `conj (w j) ∉ S`, then `z` is unramified
outside `S`. -/
theorem IsTameGeneratorFamily.mem_cocycleSelmerModule_of_apply_eq_zero
    (hw : IsTameGeneratorFamily ℓ ν w τ φ) {e : ℕ} (hV : ∀ x : V, ℓ ^ e • x = 0)
    {S T : Set (HeightOneSpectrum (𝓞 E))}
    {L : Set ((AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →₀ Λ)}
    (hT : T ⊆ S ∪ Set.range w ∪ HeightOneSpectrum.conjPlace '' Set.range w)
    (hρ : ∀ j, ∀ g ∈ inertiaAbove E (AlgebraicClosure E) ({w j, (w j).conjPlace} \ S),
      ∀ x : V, ρ g • x = x)
    (hz : z ∈ cocycleSelmerModule O V ρ (inertiaAbove E (AlgebraicClosure E) Tᶜ) L)
    (hτ : ∀ j, w j ∉ S → z (τ j) = 0)
    (hτc : ∀ j, (w j).conjPlace ∉ S →
      z ((complexConj E).toRingEquiv.algAutCongr c hc (τ j))⁻¹ = 0) :
    z ∈ cocycleSelmerModule O V ρ (inertiaAbove E (AlgebraicClosure E) Sᶜ) L := by
  obtain ⟨hlc, hcoc, hX, hL⟩ := mem_cocycleSelmerModule_iff.mp hz
  refine mem_cocycleSelmerModule_iff.mpr ⟨hlc, hcoc, fun g hg ↦ ?_, hL⟩
  obtain ⟨v, hv, A, hA, hgA⟩ := mem_inertiaAbove_iff.mp hg
  have hgv : g ∈ inertiaAbove E (AlgebraicClosure E) {v} :=
    map_inertiaSubgroup_subset_inertiaAbove (Set.mem_singleton v) hA hgA
  by_cases hvT : v ∈ T
  · -- the new places: `v` is some `w j` or some `conj (w j)` outside `S`
    rcases hT hvT with (hvS | ⟨j, rfl⟩) | ⟨_, ⟨j, rfl⟩, rfl⟩
    · exact absurd hvS hv
    · obtain ⟨A₀, hA₀, hγ⟩ := hw.exists_isTameGeneratorAt j
      exact apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt (hw.natCast_pow_notMem j e)
        (by simpa using hV)
        (fun g hg ↦ hρ j g (inertiaAbove_mono (show {w j} ⊆ {w j, (w j).conjPlace} \ S from
          Set.singleton_subset_iff.mpr ⟨Set.mem_insert _ _, hv⟩) hg))
        hlc hcoc hA₀ hγ (hτ j hv) hgv
    · obtain ⟨A₀, hA₀, hγ⟩ := hw.exists_isTameGeneratorAt j
      exact apply_eq_zero_of_mem_inertiaAbove_conjPlace_of_isTameGeneratorAt hc
        (hw.natCast_pow_notMem j e) (by simpa using hV)
        (fun g hg ↦ hρ j g (inertiaAbove_mono (show {(w j).conjPlace} ⊆ {w j, (w j).conjPlace} \ S
          from Set.singleton_subset_iff.mpr ⟨Set.mem_insert_of_mem _ rfl, hv⟩) hg))
        hlc hcoc hA₀ hγ (hτc j hv) hgv
  · -- the old places
    exact hX g (map_inertiaSubgroup_subset_inertiaAbove (T := Tᶜ) hvT hA hgA)

end Selmer

end TauCeti.GaloisRep
