/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Quotient
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic

import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.RootsOfUnity.TateModule

/-!
# Existence of tame generators at the places of an algebraic closure

Let `K` be a number field, `Ω` a normal algebraically closed extension of `K`,
`e : Ω →+* ℚ_pᵃˡᵍ` an embedding, `v` the place of `K` induced by `e` and `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})`
the place of `Ω` above `v`. Tame inertia of `K_v` is procyclic: some `τ` in the inertia subgroup
of `G_{K_v}` has a tame character that topologically generates `ℤ̂^{(p')}(1)`
(`TauCeti.exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top`). Its image in the
decomposition group `D_A` under `TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup`
is a tame generator at `A` (`ValuationSubring.IsTameGeneratorAt`): at level `n` prime to `p`, the
level-`n` component of the tame character is `τ(α) / α` for an `n`-th root `α` of a uniformiser,
and it is a primitive `n`-th root of unity because the character generates. This is the converse
of
`exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top_of_isTameGeneratorAt`.

The place of every prime `Q` of the integral closure of `𝓞 K` in `Kᵃˡᵍ` is of this form
(`ValuationSubring.exists_padicEmbedding_of_liesOver`), so tame generators exist at every such
`Q`.

## Main results

* `TauCeti.PadicAlgCl.exists_isTameGeneratorAt`: a tame generator at `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` in
  the decomposition group `D_A`.
* `TauCeti.GaloisRep.exists_isTameGeneratorAt`: a tame generator in `G_K` at the place
  `Q.valuationSubringAtPrime (AlgebraicClosure K)` of a prime `Q` of the integral closure of
  `𝓞 K` above `v`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/Lib/ClassField/Local/ArtinMap.lean`:
`New.IsPlaceOver.exists_tameGenerator`. The proof there meets the conditions for finitely many
levels at once and concludes by compactness of inertia; here a topological generator of tame
inertia of `K_v` is transported to `Ω`, which treats all levels together.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, Section 2.
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl ValuationSubring
open scoped ValuativeRel

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- **Tame generators exist.** The decomposition group `D_A` at `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` contains a
tame generator at `A` above the place `v` of `K` induced by `e`: the image of an element of the
inertia subgroup of `G_{K_v}` whose tame character topologically generates `ℤ̂^{(p')}(1)`. -/
theorem exists_isTameGeneratorAt :
    ∃ γ : ((integerValuationSubring p).comap e).decompositionSubgroup K,
      ((integerValuationSubring p).comap e).IsTameGeneratorAt
        ((e.comp (algebraMap K Ω)).padicPrime p) (γ : Ω ≃ₐ[K] Ω) := by
  set v := (e.comp (algebraMap K Ω)).padicPrime p
  obtain ⟨⟨τ, hτ⟩, htop⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top Kᵥ
  refine ⟨absoluteGaloisGroupEquivDecompositionSubgroup K e τ, ⟨?_, fun m hm ↦ ?_⟩⟩
  · exact ⟨_, (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e
      τ).mp hτ, rfl⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have hmc : m.Coprime (ringChar 𝓀[Kᵥ]) :=
    ((CharP.prime_ringChar 𝓀[Kᵥ]).coprime_iff_not_dvd.mpr fun h ↦
      hm ((v.ringChar_residueField_adicCompletion_dvd_iff (K := K)).mp h)).symm
  let m' : {m : ℕ // m ≠ 0 ∧ m.Coprime (ringChar 𝓀[Kᵥ])} := ⟨m, hm0, hmc⟩
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω π) (Nat.pos_of_ne_zero hm0)
  refine ⟨π, hπ, y, hy, ?_⟩
  -- as in the converse, `τ(α) / α` for an `m`-th root `α` of the uniformiser `π` of `K_v`
  obtain ⟨πu, hπu_eq, hπu⟩ := v.exists_isUniformizer_coe_eq_algebraMap hπ
  let ι : AlgebraicClosure Kᵥ ≃ₐ[ℚ_[p]] PadicAlgCl p := algebraicClosureEquiv K e
  have hproj : ((PrimeToPTateModule.proj m' (inertiaTameCharacter Kᵥ ⟨τ, hτ⟩) :
      (AlgebraicClosure Kᵥ)ˣ) : AlgebraicClosure Kᵥ) = ι.symm (e (
        (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) y / y)) := by
    rw [inertiaTameCharacter_eq_tameKummerCharacter hπu, proj_tameKummerCharacter_apply,
      ← algebraicClosureEquiv_coe_inertiaKummerCharacter_apply K e hmc hπu_eq hy hτ,
      AlgEquiv.symm_apply_apply]
  have hR (n : {n : ℕ // n ≠ 0 ∧ n.Coprime (ringChar 𝓀[Kᵥ])}) :
      ∃ ζ : AlgebraicClosure Kᵥ, IsPrimitiveRoot ζ n :=
    have : NeZero (n : ℕ) := ⟨n.property.1⟩
    HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _
  have hprim := IsPrimitiveRoot.coe_units_iff.mpr
    (PrimeToPTateModule.isPrimitiveRoot_proj_of_topologicalClosure_zpowers_eq_top hR htop m')
  rw [hproj] at hprim
  exact (IsPrimitiveRoot.map_iff_of_injective e.injective).mp
    ((IsPrimitiveRoot.map_iff_of_injective ι.symm.injective).mp hprim)

end TauCeti.PadicAlgCl

namespace TauCeti.GaloisRep

variable {K : Type} [Field K] [NumberField K]

/-- **Tame generators at a prime of `O`.** For a prime `Q` of the integral closure of `𝓞 K` in
`Kᵃˡᵍ` above the finite place `v` of `K`, some `γ ∈ G_K` is a tame generator at the place
`Q.valuationSubringAtPrime (AlgebraicClosure K)` above `v`. -/
theorem exists_isTameGeneratorAt {v : HeightOneSpectrum (𝓞 K)}
    (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ γ : Field.absoluteGaloisGroup K,
      (Q.valuationSubringAtPrime (AlgebraicClosure K)).IsTameGeneratorAt v γ := by
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  obtain ⟨e, he, hv⟩ := ValuationSubring.exists_padicEmbedding_of_liesOver v Q
  obtain ⟨γ, hγ⟩ := PadicAlgCl.exists_isTameGeneratorAt K e
  rw [hv] at hγ
  rw [← he]
  exact ⟨(γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), hγ⟩

end TauCeti.GaloisRep
