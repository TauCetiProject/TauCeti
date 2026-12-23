/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Group.Pow
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Frobenius
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Cyclotomic characters of inertia at a place of `ℚᵃˡᵍ` above `ℓ`

Let `A` be a place of `ℚᵃˡᵍ = AlgebraicClosure ℚ` above the prime `ℓ`, that is a valuation
subring with `A.valuation ℓ < 1`, and `I_A ≤ Gal(ℚᵃˡᵍ/ℚ)` its inertia group. Every `ℓ`-adic unit
is the `ℓ`-adic cyclotomic character of an element of `I_A`. This is the local statement
`TauCeti.ClassFieldTheory.exists_mem_inertiaSubgroup_localCyclotomicCharacter_eq_padic`
(`ℚ_ℓ(μ_{ℓ^∞})/ℚ_ℓ` is totally ramified) carried to `ℚᵃˡᵍ`: `A` is the pullback of the valuation
ring of `ℚ_ℓᵃˡᵍ` along an embedding `e : ℚᵃˡᵍ →+* ℚ_ℓᵃˡᵍ`, and
`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` identifies the decomposition group of `A` with
`Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`, matching inertia groups and cyclotomic characters.

## Main results

* `ValuationSubring.exists_mem_inertiaSubgroup_cyclotomicCharacter_eq`: every `u ∈ ℤ_ℓˣ` is the
  cyclotomic character of an element of `I_A`.
* `ValuationSubring.exists_mem_inertiaSubgroup_coe_cyclotomicCharacter_eq_intCast`: every integer
  prime to `ℓ` is the cyclotomic character of an element of `I_A`.

## Provenance

Adapted from `New.exists_inertia_cyclotomicChar_eq` in
`grh/src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated with
Mathlib's inertia subgroup and `cyclotomicCharacter`, for any `ℓ`-adic unit.
-/

public section

open IsDedekindDomain NumberField TauCeti
open scoped ValuativeRel

namespace ValuationSubring

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}

/-- An element of the local inertia subgroup of `G_{ℚ_ℓ}` lies in the inertia group of the
valuation ring of `ℚ_ℓᵃˡᵍ`: it fixes the roots of unity of order prime to `ℓ`. -/
private theorem mem_inertiaGroup_of_mem_inertiaSubgroup {σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ}
    (hσ : σ ∈ TauCeti.inertiaSubgroup ℚ_[ℓ]) :
    σ ∈ (PadicAlgCl.integerValuationSubring ℓ).inertiaGroup
      (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) := by
  rw [ValuationSubring.mem_inertiaGroup_iff]
  refine PadicAlgCl.isFrob_of_smul_rootOfUnity one_ne_zero one_ne_zero fun m ζ hm hζ ↦ ?_
  have hpow : ζ ^ Nat.card 𝓀[ℚ_[ℓ]] ^ m = ζ := by
    rw [Padic.natCard_residueField ℓ]
    exact pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero _ hℓ.out.ne_zero) (by rwa [pow_one] at hζ)
  simpa [AlgEquiv.smul_def] using
    (TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hσ) ζ m hm hpow

/-- **Every `ℓ`-adic unit is a cyclotomic character value on inertia above `ℓ`.** For a place `A`
of `ℚᵃˡᵍ` above the prime `ℓ` and `u ∈ ℤ_ℓˣ`, some element of the inertia group of `A` has
`ℓ`-adic cyclotomic character `u`. -/
theorem exists_mem_inertiaSubgroup_cyclotomicCharacter_eq
    (hA : A.valuation (ℓ : AlgebraicClosure ℚ) < 1) (u : ℤ_[ℓ]ˣ) :
    ∃ σ ∈ (A.inertiaSubgroup ℚ).map (A.decompositionSubgroup ℚ).subtype,
      cyclotomicCharacter (AlgebraicClosure ℚ) ℓ σ.toRingEquiv = u := by
  -- `A` lies over the prime `v` of `ℚ` containing `ℓ`, and is pulled back along some `e`
  obtain ⟨v, hv⟩ := A.exists_liesOver (K := ℚ)
    ⟨(ℓ : ℚ), Nat.cast_ne_zero.2 hℓ.out.ne_zero, by rwa [map_natCast]⟩
  have hℓv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal :=
    (A.liesOver_iff.1 hv _).1 (by rw [map_natCast]; exact A.mem_nonunits_iff.2 hA)
  obtain ⟨e, rfl⟩ := hv.exists_comap_integerValuationSubring_eq ℓ hℓv
  -- the local statement
  obtain ⟨σ₀, hσ₀, hσ₀u⟩ : ∃ σ₀ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ,
      σ₀ ∈ TauCeti.inertiaSubgroup ℚ_[ℓ] ∧ localCyclotomicCharacter ℓ ℚ_[ℓ] σ₀ = u :=
    ClassFieldTheory.exists_mem_inertiaSubgroup_localCyclotomicCharacter_eq_padic ℓ u
  -- `σ₀` fixes the image of `ℚ`, so it lies in the image of the decomposition group
  have hfix : σ₀ ∈ (IntermediateField.adjoin ℚ_[ℓ]
      (Set.range (e ∘ algebraMap ℚ (AlgebraicClosure ℚ)))).fixingSubgroup := by
    have hle : IntermediateField.adjoin ℚ_[ℓ]
        (Set.range (e ∘ algebraMap ℚ (AlgebraicClosure ℚ))) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, rfl⟩
      exact IntermediateField.mem_bot.2 ⟨r, by simp⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (hle hx)
    exact AlgEquiv.commutes _ y
  set g := (PadicAlgCl.decompositionSubgroupEquiv ℚ e).symm ⟨σ₀, hfix⟩
  have hg : g ∈ ((PadicAlgCl.integerValuationSubring ℓ).comap e).inertiaSubgroup ℚ := by
    rw [← PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaGroup_iff ℚ e g]
    simpa [g] using mem_inertiaGroup_of_mem_inertiaSubgroup hσ₀
  refine ⟨g, ⟨g, hg, rfl⟩, ?_⟩
  -- `decompositionSubgroupEquiv` preserves the cyclotomic character
  let L : GaloisRep.PadicPlaceEmbedding ℓ ((PadicAlgCl.integerValuationSubring ℓ).comap e) :=
    ⟨e, rfl⟩
  have h := GaloisRep.PadicPlaceEmbedding.cyclotomicCharacter_toGal ℚ L g
  rw [GaloisRep.PadicPlaceEmbedding.toGal_apply] at h
  change cyclotomicCharacter _ ℓ ((PadicAlgCl.decompositionSubgroupEquiv ℚ e g :
    PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)).toRingEquiv = _ at h
  rw [show PadicAlgCl.decompositionSubgroupEquiv ℚ e g = ⟨σ₀, hfix⟩ from
    ContinuousMulEquiv.apply_symm_apply _ _] at h
  exact h.symm.trans ((localCyclotomicCharacter_apply ℓ ℚ_[ℓ] σ₀).symm.trans hσ₀u)

/-- **Every integer prime to `ℓ` is a cyclotomic character value on inertia above `ℓ`.** -/
theorem exists_mem_inertiaSubgroup_coe_cyclotomicCharacter_eq_intCast
    (hA : A.valuation (ℓ : AlgebraicClosure ℚ) < 1) {a : ℤ} (ha : ¬(ℓ : ℤ) ∣ a) :
    ∃ σ ∈ (A.inertiaSubgroup ℚ).map (A.decompositionSubgroup ℚ).subtype,
      (cyclotomicCharacter (AlgebraicClosure ℚ) ℓ σ.toRingEquiv : ℤ_[ℓ]) = a := by
  obtain ⟨σ, hσ, h⟩ := exists_mem_inertiaSubgroup_cyclotomicCharacter_eq hA
    (PadicInt.isUnit_intCast_iff.2 ha).unit
  exact ⟨σ, hσ, by rw [h, IsUnit.unit_spec]⟩

end ValuationSubring
