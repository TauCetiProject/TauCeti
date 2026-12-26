/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Unit

import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Tame generators as global Artin symbols

Let `E` be a number field, `O` the integral closure of `𝓞 E` in `Eᵃˡᵍ`, `Q` a prime of `O` above
the finite place `P` of `E`, and `γ ∈ G_E` a tame generator at `Q`
(`ValuationSubring.IsTameGeneratorAt`). Through a `p`-adic embedding inducing `Q`
(`ValuationSubring.exists_padicEmbedding_of_liesOver`), `γ` is the geometric Artin symbol of a
unit of `E_P` whose residue generates
(`TauCeti.PadicAlgCl.exists_zpowers_residue_eq_top_and_geometricArtinMapAt_eq`), and the global
Artin map agrees with the local one on ideles concentrated at `P`
(`TauCeti.PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq`).
So the class of `γ` in `G_E^ab` is the global Artin symbol of that unit.

## Main results

* `TauCeti.GaloisRep.exists_unit_finiteIdeleArtinMap_eq_of_isTameGeneratorAt`: a tame generator
  at `Q` is the global Artin symbol of a unit at `P` whose residue generates.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/AuxiliaryPrimes.lean`:
the step of `New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots` that writes the tame
generator as an Artin symbol. There the tame generator is the one chosen with the place; here it
is any element satisfying `ValuationSubring.IsTameGeneratorAt`.
-/

public section

open IsDedekindDomain NumberField
open scoped WithZero

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E]

/-- **A tame generator is an Artin symbol.** Let `γ ∈ G_E` be a tame generator at a prime `Q` of
`O` above the place `P` of `E`. Then there is a unit `u` of the valuation ring of `E_P`, whose
residue generates the multiplicative group of the residue field, such that the global Artin
symbol of the finite idele concentrated at `P` with component `u` is the class of `γ` in
`G_E^ab`. -/
theorem exists_unit_finiteIdeleArtinMap_eq_of_isTameGeneratorAt
    {P : HeightOneSpectrum (𝓞 E)} {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))}
    [Q.IsPrime] [Q.LiesOver P.asIdeal] {γ : Field.absoluteGaloisGroup E}
    (hγ : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ) :
    ∃ (u : (P.adicCompletion E)ˣ)
      (hu : u ∈ (Valued.v : Valuation (P.adicCompletion E) ℤᵐ⁰).valuationSubring.unitGroup),
      (∀ z, z ∈ Subgroup.zpowers ((Valued.v : Valuation (P.adicCompletion E)
        ℤᵐ⁰).valuationSubring.unitGroupToResidueFieldUnits ⟨u, hu⟩)) ∧
      ClassFieldTheory.finiteIdeleArtinMap E (FiniteAdeleRing.unitsOfAdicCompletion E P u) =
        (γ : Field.absoluteGaloisGroupAbelianization E) := by
  -- a `p`-adic embedding `e` inducing `Q`, with `p` generalised so that `P` can be replaced by
  -- the place induced by `e`
  obtain ⟨p, _, e, he, hP⟩ : ∃ (p : ℕ) (_ : Fact p.Prime)
      (e : AlgebraicClosure E →+* PadicAlgCl p),
      (PadicAlgCl.integerValuationSubring p).comap e =
        Q.valuationSubringAtPrime (AlgebraicClosure E) ∧
        (e.comp (algebraMap E (AlgebraicClosure E))).padicPrime p = P :=
    ⟨_, ⟨CharP.prime_ringChar _⟩, ValuationSubring.exists_padicEmbedding_of_liesOver P Q⟩
  rw [← he] at hγ
  subst hP
  obtain ⟨g, -, rfl⟩ := Subgroup.mem_map.1 hγ.mem_inertia
  obtain ⟨u, hu, hArt⟩ :=
    PadicAlgCl.exists_zpowers_residue_eq_top_and_geometricArtinMapAt_eq E e (γ := g) hγ
  obtain ⟨w, hw, rfl, hgen⟩ := HeightOneSpectrum.exists_mem_unitGroup_of_zpowers_residue_eq_top _ hu
  refine ⟨_, hw, hgen, ?_⟩
  rw [PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq E e
    AlgEquiv.refl hArt, AlgEquiv.autCongr_refl, MulEquiv.refl_apply, Subgroup.coe_subtype]

end TauCeti.GaloisRep
