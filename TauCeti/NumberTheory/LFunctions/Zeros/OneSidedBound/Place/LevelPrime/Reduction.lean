/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Induced
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Reduction at the places `Σ_N`

Let `D` be admissible data, `ι : ℂ → F` an embedding into a normed division ring over `ℚ_N`, and
`Σ_N` the conjugates of the primes above the level prime `N` induced through `ι`
(`TauCeti.OneSidedBound.AdmissibleData.conjInducedLevelPlaces`). Write
`𝒪_N = ∏_{w ∈ Σ_N} 𝒪_w`. Every place of `Σ_N` has residue field `ℤ/N`, so reduction at every
place is a reduction `𝒪_N → (ℤ/N)^{Σ_N}`; it is surjective and reflects units.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeResidueFieldEquiv`: the residue field at a
  place of `Σ_N` is `ℤ/N`.
* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeReduction`: the reduction
  `𝒪_N → (ℤ/N)^{Σ_N}`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeReduction_surjective` and the instance
  `IsLocalHom (levelPrimeReduction D ι)`: the reduction is surjective and reflects units.

## References

This follows `New.IsSplitLevel.reduction` of
`grh/src/New/UpperBound/Objects/LiftLawsModuloN.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain HeightOneSpectrum FiniteAdeleRing NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

variable {F : Type*} [NormedDivisionRing F] [Fact D.N.Prime] [NormedAlgebra ℚ_[D.N] F]
  (ι : ℂ →+* F)

local notation "Σ_N" =>
  ((D.conjInducedLevelPlaces ι : Finset (HeightOneSpectrum (𝓞 E))) : Set (HeightOneSpectrum (𝓞 E)))

/-- At a place `w` of `Σ_N`, the residue field of `𝒪_w` is `ℤ/N`: reduction identifies `ℤ/N`
with `𝒪_E / w`, as `levelPrimeResidueEquiv` does at the places of the level factor, and
`𝒪_E / w` is the residue field of the completion. The places of `Σ_N`, chosen through `ι`, need
not contain the level factor `πN`, so `levelPrimeResidueEquiv` does not apply to them. -/
def levelPrimeResidueFieldEquiv (w : Σ_N) :
    ZMod D.N ≃+* IsLocalRing.ResidueField (w.val.adicCompletionIntegers E) :=
  haveI := liesOver_of_mem_conjInducedLevelPlaces (Finset.mem_coe.mp w.property)
  (w.val.asIdeal.zmodEquivQuotientOfNcardPrimesOverEqFinrank D.ncard_primesOver_levelPrime).trans
    (w.val.residueFieldEquivAdicCompletionIntegers (K := E))

/-- The reduction `∏_{w ∈ Σ_N} 𝒪_w → (ℤ/N)^{Σ_N}`: at each place `w` of `Σ_N`, the residue of
the component at `w`, read in `ℤ/N`. -/
def levelPrimeReduction : piIntegers E Σ_N →+* (Σ_N → ZMod D.N) :=
  (RingEquiv.piCongrRight fun w ↦ (D.levelPrimeResidueFieldEquiv ι w).symm).toRingHom.comp
    (piIntegersResidue E Σ_N)

/-- The reduction at `Σ_N` is the reduction to the residue fields `piIntegersResidue`, read in
`ℤ/N`. -/
theorem levelPrimeReduction_apply (y : piIntegers E Σ_N) (w : Σ_N) :
    D.levelPrimeReduction ι y w =
      (D.levelPrimeResidueFieldEquiv ι w).symm (piIntegersResidue E Σ_N y w) := by
  simp [levelPrimeReduction]

/-- The reduction at `Σ_N` is surjective. -/
theorem levelPrimeReduction_surjective : Function.Surjective (D.levelPrimeReduction ι) :=
  (RingEquiv.piCongrRight fun w ↦ (D.levelPrimeResidueFieldEquiv ι w).symm).surjective.comp
    piIntegersResidue_surjective

/-- The reduction at `Σ_N` reflects units, each `𝒪_w` being local. -/
instance : IsLocalHom (D.levelPrimeReduction ι) :=
  let e := RingEquiv.piCongrRight fun w ↦ (D.levelPrimeResidueFieldEquiv ι w).symm
  have : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
  RingHom.isLocalHom_comp e.toRingHom (piIntegersResidue E Σ_N)

end TauCeti.OneSidedBound.AdmissibleData
