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

Every place of `Kᵃˡᵍ` above `v` is of this form
(`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`), so tame generators exist at
every prime `Q` of the integral closure of `𝓞 K` in `Kᵃˡᵍ`.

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
  -- as in the converse, `τ(α) / α` for the root `α = ι⁻¹ (e y)` of `π` in `K_vᵃˡᵍ`
  have hπ_val : Valued.v (algebraMap K Kᵥ π) = WithZero.exp (-1) :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π).trans hπ
  have hπ0 : (algebraMap K Kᵥ π) ≠ 0 := fun h0 ↦
    WithZero.exp_ne_zero (hπ_val.symm.trans (by rw [h0, map_zero]))
  let πu : (Kᵥ)ˣ := Units.mk0 (algebraMap K Kᵥ π) hπ0
  have hπu : TauCeti.IsUniformizer Kᵥ πu := by
    rw [v.isUniformizer_iff_valued_eq_exp_neg_one]
    exact hπ_val
  let ι : AlgebraicClosure Kᵥ ≃ₐ[ℚ_[p]] PadicAlgCl p := algebraicClosureEquiv K e
  have hα : (ι.symm (e y)) ^ (m' : ℕ) = algebraMap Kᵥ (AlgebraicClosure Kᵥ) πu := by
    apply ι.injective
    have h1 : ι (ι.symm (e y) ^ (m' : ℕ)) = e (y ^ m) := by
      rw [map_pow, AlgEquiv.apply_symm_apply, map_pow]
    have h2 : ι (algebraMap Kᵥ (AlgebraicClosure Kᵥ) πu) = e (algebraMap K Ω π) := by
      rw [algebraicClosureEquiv_algebraMap]
      exact (e.comp (algebraMap K Ω)).adicCompletionAlgHom_algebraMap p π
    rw [h1, h2, hy]
  let τe : Gal(AlgebraicClosure Kᵥ/Kᵥ) := τ
  have hproj : ((PrimeToPTateModule.proj m' (inertiaTameCharacter Kᵥ ⟨τ, hτ⟩) :
      (AlgebraicClosure Kᵥ)ˣ) : AlgebraicClosure Kᵥ) = ι.symm (e (
        (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) y / y)) := by
    rw [coe_proj_inertiaTameCharacter_apply hτ hπu m' hα, map_div₀, map_div₀]
    congr 1
    apply ι.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τe y).symm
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
  -- the residue characteristic `p` is generalised so that `v` can be replaced by the place
  -- induced by a `p`-adic embedding
  obtain ⟨p, hpv, hp⟩ : ∃ p : ℕ, (p : 𝓞 K) ∈ v.asIdeal ∧ p.Prime :=
    ⟨ringChar (𝓞 K ⧸ v.asIdeal), Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_natCast, ringChar.Nat.cast_ringChar]), CharP.prime_ringChar _⟩
  have : Fact p.Prime := ⟨hp⟩
  have hL : (Q.valuationSubringAtPrime (AlgebraicClosure K)).LiesOver v := by
    rw [ValuationSubring.LiesOver, Ideal.over_def Q v.asIdeal]
    exact Ideal.isCenteredAt_valuationSubringAtPrime.under
  obtain ⟨e, he⟩ := hL.exists_comap_integerValuationSubring_eq p hpv
  have hv : (e.comp (algebraMap K (AlgebraicClosure K))).padicPrime p = v :=
    ValuationSubring.LiesOver.unique _
      (he ▸ ValuationSubring.liesOver_comap_integerValuationSubring _ e rfl) hL
  rw [← he]
  subst hv
  obtain ⟨γ, hγ⟩ := PadicAlgCl.exists_isTameGeneratorAt K e
  exact ⟨(γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), hγ⟩

end TauCeti.GaloisRep
