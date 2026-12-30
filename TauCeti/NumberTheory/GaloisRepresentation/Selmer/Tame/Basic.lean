/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Tame
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Transport

/-!
# CM one-sided conjugation detection in continuous `H¹`

Let `E` be a CM number field, `E^alg = AlgebraicClosure E`, `G_E = Field.absoluteGaloisGroup E`,
`O = integralClosure (𝓞 E) E^alg`, `P` a finite place of `E`, and `Q` a prime ideal of `O` lying
over `P` with associated valuation subring `A_Q = Q.valuationSubringAtPrime E^alg`.

This file establishes the CM one-sided conjugation detection theorem for continuous first
cohomology (`TauCeti.ContCohomology.H1`):

* `exists_evalCoinvariants_eq_zero_iff_explicitRes1_eq_zero_of_eq_or_eq_conjPlace`
  (in `TauCeti.GaloisRep`): for a CM field `E`, a ring automorphism `c` of `E^alg` restricting to
  `complexConj E`, a place `v ∈ {P, P.conjPlace}` above which inertia acts trivially on a discrete
  `p`-torsion-free module `M`, and a prime `Q` over `P` with tame generator `γ`, there exist
  `b : Bool` and a prime `Q'` over `v` such that `γ' = if b then γ else (γ^c)⁻¹` is a tame
  generator at `A_{Q'}` above `v`, `H1.evalCoinvariants γ' x = 0` detects unramifiedness at every
  prime above `v`, and for classes unramified above `v`,
  `H1.evalCoinvariants (if b then φ else (φ^c)⁻¹) x = 0` for an arithmetic Frobenius `φ` at `Q`
  detects vanishing on `D_{Q'}`.

It also gives the conjugate place form of tame detection for cocycles:

* `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_conjPlace_of_isTameGeneratorAt`: for `G_E`
  acting on `V` through a homomorphism `ρ`, with the inertia above `conj P` acting trivially and
  `V` killed by an integer prime to `P`, a locally constant cocycle vanishing at `(γ^c)⁻¹` for a
  tame generator `γ` above `P` vanishes on the inertia above `conj P`. This is the case of complex
  conjugation of
  `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_equivOfRingEquiv_of_isTameGeneratorAt`.
* `TauCeti.GaloisRep.mem_inertiaAbove_of_isTameGeneratorAt`: for any ring automorphism `τ` of a
  number field `E` lifted to `c` on `E^alg`, both a tame generator `γ` above `v` and its conjugated
  inverse `(c γ c⁻¹)⁻¹` lie in the inertia above `T` whenever `v ∈ T` and `τ v ∈ T`.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2 (tame inertia).
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5 and
  Chapter VII, §5.

## Provenance

Adapted from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean`
(`New.Selmer.exists_conj_side_detects`) and
`src/Lib/ClassField/Global/CMSplittingCharacters.lean` (`New.idOrConjInv`). The statement is
adapted to `TauCeti.ContCohomology.H1` with a new proof.
`TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_conjPlace_of_isTameGeneratorAt` is the step at
the conjugate places of `New.Selmer.IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero`, in the
folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6, file
`src/New/Congruences/FirstOrder/EvenClasses.lean` (Apache 2.0, descended from grh-lean), stated
here for cocycles with values in a module on which `G_E` acts through a homomorphism.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField TauCeti TauCeti.ContCohomology
open ValuationSubring
open scoped Pointwise

namespace TauCeti.GaloisRep

section CMConjugation

variable {E : Type} [Field E] [NumberField E]

/-- **One-sided CM conjugation detection in `H¹(G_E, M)`.** Let `E` be a CM field, `c` a ring
automorphism of `E^alg` restricting to `complexConj E`, `P` a finite place of `E`, `Q` a prime over
`P` with tame generator `γ` at `A_Q` above `P`, and `v ∈ {P, P.conjPlace}`. Let `M` be a discrete
`p`-torsion-free `G_E`-module (`p = ringChar (𝓞 E ⧸ P)`) on which every inertia group above `v`
acts trivially.

Then there exist `b : Bool` and a prime `Q'` over `v` such that
`γ' = if b then γ else ((complexConj E).toRingEquiv.algAutCongr c hc γ)⁻¹` is a tame generator at
`A_{Q'}` above `v`, and for every `x ∈ H¹(G_E, M)`:
1. `H1.evalCoinvariants γ' x = 0` if and only if `x` is unramified at every prime `Q''` above `v`;
2. if `x` is unramified above `v`, then for every arithmetic Frobenius `φ` at `Q`,
   `explicitRes1 _ M (decompositionGroup E Q') x = 0` if and only if `H1.evalCoinvariants` vanishes
   at `if b then φ else ((complexConj E).toRingEquiv.algAutCongr c hc φ)⁻¹`.
-/
theorem exists_evalCoinvariants_eq_zero_iff_explicitRes1_eq_zero_of_eq_or_eq_conjPlace
    [IsCMField E] {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DiscreteTopology M] [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    (c : AlgebraicClosure E ≃+* AlgebraicClosure E)
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    {P v : HeightOneSpectrum (𝓞 E)}
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver P.asIdeal]
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (hM : ∀ x : M, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    (hI : ∀ (Q'' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
      [Q''.IsPrime] [Q''.LiesOver v.asIdeal], ∀ g ∈ inertiaGroup E Q'', ∀ x : M, g • x = x)
    (hv : v = P ∨ v = P.conjPlace) :
    ∃ (b : Bool) (Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
      (_ : Q'.IsPrime), Q'.LiesOver v.asIdeal ∧
      (Q'.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt v
        (if b then γ else ((complexConj E).toRingEquiv.algAutCongr c hc γ)⁻¹) ∧
      ∀ x : H1 (Field.absoluteGaloisGroup E) M,
        (H1.evalCoinvariants
            (if b then γ else ((complexConj E).toRingEquiv.algAutCongr c hc γ)⁻¹) x = 0 ↔
          ∀ (Q'' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
            [Q''.IsPrime] [Q''.LiesOver v.asIdeal],
            explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q'') x = 0) ∧
        (H1.evalCoinvariants
            (if b then γ else ((complexConj E).toRingEquiv.algAutCongr c hc γ)⁻¹) x = 0 →
          ∀ φ : Field.absoluteGaloisGroup E, IsArithFrobAtIntegralPrime φ Q →
            (explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q') x = 0 ↔
              H1.evalCoinvariants
                (if b then φ else ((complexConj E).toRingEquiv.algAutCongr c hc φ)⁻¹) x = 0)) := by
  rcases hv with rfl | rfl
  · exact ⟨true, Q, inferInstance, inferInstance, hgen, fun x ↦
      evalCoinvariants_eq_zero_iff_explicitRes1_eq_zero_at_place hM (hI Q) hgen x⟩
  · set Q' := Q.map (c.integralClosureRingEquiv E).toRingHom
    have hQ'prime : Q'.IsPrime := Ideal.map_isPrime_of_equiv _
    have hQ'over : Q'.LiesOver P.conjPlace.asIdeal := by
      have h := RingEquiv.liesOver_map_integralClosureRingEquiv
        (τ := (complexConj E).toRingEquiv) hc Q (v := P)
      rwa [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj] at h
    have hgen' : (Q'.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P.conjPlace
        ((complexConj E).toRingEquiv.algAutCongr c hc γ) := by
      have h := hgen.algAutCongr (τ := (complexConj E).toRingEquiv) hc
      rwa [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj,
        ← RingEquiv.valuationSubringAtPrime_eq_smul c rfl] at h
    have hrc : ringChar (𝓞 E ⧸ P.conjPlace.asIdeal) = ringChar (𝓞 E ⧸ P.asIdeal) := by
      have heq : 𝓞 E ⧸ P.asIdeal ≃+* 𝓞 E ⧸ P.conjPlace.asIdeal :=
        Ideal.quotientEquiv P.asIdeal P.conjPlace.asIdeal
          (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv)
          (by rw [← HeightOneSpectrum.asIdeal_equivOfRingEquiv,
            HeightOneSpectrum.coe_equivOfRingEquiv_complexConj])
      have : CharP (𝓞 E ⧸ P.conjPlace.asIdeal) (ringChar (𝓞 E ⧸ P.asIdeal)) :=
        charP_of_injective_ringHom (f := heq.toRingHom) heq.injective (ringChar (𝓞 E ⧸ P.asIdeal))
      exact ringChar.eq _ _
    have hM' : ∀ x : M, ringChar (𝓞 E ⧸ P.conjPlace.asIdeal) • x = 0 → x = 0 := by
      rwa [hrc]
    refine ⟨false, Q', hQ'prime, hQ'over, hgen'.inv, fun x ↦ ?_⟩
    obtain ⟨h1', h2'⟩ :=
      evalCoinvariants_eq_zero_iff_explicitRes1_eq_zero_at_place hM' (hI Q') hgen' x
    let γc : Field.absoluteGaloisGroup E := (complexConj E).toRingEquiv.algAutCongr c hc γ
    have hγinv : H1.evalCoinvariants γc⁻¹ x = 0 ↔ H1.evalCoinvariants γc x = 0 :=
      H1.evalCoinvariants_inv_eq_zero_iff γc x
    refine ⟨hγinv.trans h1', fun hγ0 φ hφ ↦ ?_⟩
    let φc : Field.absoluteGaloisGroup E := (complexConj E).toRingEquiv.algAutCongr c hc φ
    exact (h2' (hγinv.mp hγ0) φc (hφ.algAutCongr (τ := (complexConj E).toRingEquiv) hc)).trans
      (H1.evalCoinvariants_inv_eq_zero_iff φc x).symm

/-- A tame generator `γ` at a place `v`, and the inverse of its conjugate `(c γ c⁻¹)⁻¹` along a
ring automorphism `c` of `E^alg` restricting to `τ : E ≃+* E`, both lie in the inertia above `T`
whenever `v ∈ T` and `τ(v) ∈ T`. -/
theorem mem_inertiaAbove_of_isTameGeneratorAt
    {τ : E ≃+* E} {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring (AlgebraicClosure E)}
    (hA : A.IsCenteredAt v.asIdeal) {γ : Field.absoluteGaloisGroup E}
    (hγ : A.IsTameGeneratorAt v γ) {T : Set (HeightOneSpectrum (𝓞 E))}
    (hv : v ∈ T)
    (hvτ : HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) v ∈ T) (b : Bool) :
    (if b then γ else (τ.algAutCongr c hc γ)⁻¹) ∈
      inertiaAbove E (AlgebraicClosure E) T := by
  cases b
  · exact map_inertiaSubgroup_subset_inertiaAbove hvτ
      (hA.ringEquiv_smul_equivOfRingEquiv (τ := τ) hc) (hγ.algAutCongr hc).inv.mem_inertia
  · exact map_inertiaSubgroup_subset_inertiaAbove hv hA hγ.mem_inertia

end CMConjugation

section CMTameAbove

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Λ V : Type*} [Monoid Λ]
  [AddCommGroup V] [DistribMulAction Λ V] {ρ : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →* Λ}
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
  -- `conj v` is the image of `v` under the automorphism `complexConj E`
  rw [← HeightOneSpectrum.coe_equivOfRingEquiv_complexConj] at hρ hg
  exact apply_eq_zero_of_mem_inertiaAbove_equivOfRingEquiv_of_isTameGeneratorAt
    (τ := (complexConj E).toRingEquiv) hc hN hV hρ hlc hz hA hγ hzγ hg

end CMTameAbove

end TauCeti.GaloisRep
