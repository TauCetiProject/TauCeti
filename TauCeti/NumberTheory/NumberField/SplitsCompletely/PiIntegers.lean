/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers

/-!
# Reduction modulo a completely split prime at a set of places

Let `E` be a number field and `N` a natural number that splits completely in `E`, that is,
`(N)` has `[E : ℚ]` primes above it. At a place `w` above `N` the residue field of `𝒪_w` is
`ℤ/N`. So for a set `S` of places above `N`, reduction at every place is a reduction
`∏_{w ∈ S} 𝒪_w → (ℤ/N)^S`; it is surjective and reflects units.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.zmodEquivResidueFieldAdicCompletionIntegers`: the residue
  field of `𝒪_w` is `ℤ/N` at a place `w` above a completely split `N`.
* `IsDedekindDomain.FiniteAdeleRing.piIntegersToZMod`: the reduction `∏_{w ∈ S} 𝒪_w → (ℤ/N)^S`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.piIntegersToZMod_surjective` and the instance
  `IsLocalHom (piIntegersToZMod E S hS hsplit)`: the reduction is surjective and reflects units.

## References

This follows `New.IsSplitLevel.reduction` of
`grh/src/New/UpperBound/Objects/LiftLawsModuloN.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open Ideal Module NumberField

namespace IsDedekindDomain

variable {E : Type*} [Field E] [NumberField E] {N : ℕ}

/-- At a place `w` above a completely split `N`, the residue field of `𝒪_w` is `ℤ/N`: reduction
identifies `ℤ/N` with `𝒪_E / w`, which is the residue field of the completion. -/
def HeightOneSpectrum.zmodEquivResidueFieldAdicCompletionIntegers (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver (span {(N : ℤ)})]
    (hsplit : (primesOver (span {(N : ℤ)}) (𝓞 E)).ncard = finrank ℚ E) :
    ZMod N ≃+* IsLocalRing.ResidueField (w.adicCompletionIntegers E) :=
  (w.asIdeal.zmodEquivQuotientOfNcardPrimesOverEqFinrank hsplit).trans
    (w.residueFieldEquivAdicCompletionIntegers (K := E))

namespace FiniteAdeleRing

variable (E) (S : Set (HeightOneSpectrum (𝓞 E)))
  (hS : ∀ w ∈ S, w.asIdeal.LiesOver (span {(N : ℤ)}))
  (hsplit : (primesOver (span {(N : ℤ)}) (𝓞 E)).ncard = finrank ℚ E)

/-- The reduction `∏_{w ∈ S} 𝒪_w → (ℤ/N)^S` for a set `S` of places above a completely split
`N`: at each place `w` of `S`, the residue of the component at `w`, read in `ℤ/N`. -/
def piIntegersToZMod : piIntegers E S →+* (S → ZMod N) :=
  (RingEquiv.piCongrRight fun w : S ↦
    haveI := hS w w.property
    (w.val.zmodEquivResidueFieldAdicCompletionIntegers hsplit).symm).toRingHom.comp
    (piIntegersResidue E S)

variable {E S}

/-- The reduction to `(ℤ/N)^S` is the reduction to the residue fields `piIntegersResidue`, read in
`ℤ/N`. -/
@[simp]
theorem piIntegersToZMod_apply (y : piIntegers E S) (w : S) :
    piIntegersToZMod E S hS hsplit y w =
      haveI := hS w w.property
      (w.val.zmodEquivResidueFieldAdicCompletionIntegers hsplit).symm
        (piIntegersResidue E S y w) :=
  (rfl)

/-- The reduction to `(ℤ/N)^S` is surjective. -/
theorem piIntegersToZMod_surjective : Function.Surjective (piIntegersToZMod E S hS hsplit) :=
  (RingEquiv.piCongrRight fun w : S ↦
    haveI := hS w w.property
    (w.val.zmodEquivResidueFieldAdicCompletionIntegers hsplit).symm).surjective.comp
    piIntegersResidue_surjective

/-- The reduction to `(ℤ/N)^S` reflects units, each `𝒪_w` being local. -/
instance : IsLocalHom (piIntegersToZMod E S hS hsplit) :=
  let e := RingEquiv.piCongrRight fun w : S ↦
    haveI := hS w w.property
    (w.val.zmodEquivResidueFieldAdicCompletionIntegers hsplit).symm
  have : IsLocalHom e.toRingHom := isLocalHom_toRingHom e
  RingHom.isLocalHom_comp e.toRingHom (piIntegersResidue E S)

end FiniteAdeleRing

end IsDedekindDomain
