/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.ArtinMap

/-!
# Frobenius data and the Artin map on finite ideles

Let `K` be a number field and `(w, Q, s)` a Frobenius datum over `K`
(`TauCeti.GaloisRep.FrobeniusDatum K`): a finite place `w` whose residue field has prime order
`q_w`, a maximal ideal `Q` of the integral closure of `𝓞 K` in `Kᵃˡᵍ` above `w`, and a geometric
Frobenius `s` at `Q`. Then the class of `s` in `G_K^ab` is the image under the Artin map on finite
ideles (`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`) of the finite idele concentrated at `w`
whose component is some uniformizer `π` of `K_w`. Not every uniformizer works: `s` is determined
only up to inertia.

This is the case `σ = s⁻¹` of the theorem on arithmetic Frobenius elements at an arbitrary finite
place (`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.exists_finiteIdeleArtinMap_eq`).

## Main results

* `TauCeti.GaloisRep.FrobeniusDatum.exists_finiteIdeleArtinMap_eq`: the class in `G_K^ab` of the
  Frobenius element of a Frobenius datum at `w` is the Artin symbol of the finite idele
  concentrated at `w` with some uniformizer `π` of `K_w` as component.

## Provenance

This is the global form of `New.IsPlaceOver.exists_localArtin_eq_of_isFrob` in
`src/Lib/ClassField/Local/ArtinMap.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright
2026 Anthropic, PBC), as used in `New.AlgHeckeChar.avatar_frob` in
`src/Lib/PadicHodge/Characters.lean` there. The proof is new, on Tau Ceti's local Artin maps at
places of `Kᵃˡᵍ`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
-/

public section

open IsDedekindDomain NumberField
open scoped WithZero

namespace TauCeti.GaloisRep

variable {K : Type} [Field K] [NumberField K]

/-- **The Frobenius element of a Frobenius datum is an Artin symbol of a uniformizer.** For a
Frobenius datum `(w, Q, s)` over a number field `K`, the class of the geometric Frobenius `s` in
`G_K^ab` is the global Artin symbol of the finite idele concentrated at `w` whose component is
some uniformizer `π` of `K_w`. -/
theorem FrobeniusDatum.exists_finiteIdeleArtinMap_eq (y : FrobeniusDatum K) :
    ∃ π : (y.place.adicCompletion K)ˣ,
      Valued.v (π : y.place.adicCompletion K) = WithZero.exp (-1) ∧
      ClassFieldTheory.finiteIdeleArtinMap K
          (FiniteAdeleRing.unitsOfAdicCompletion K y.place π) =
        (QuotientGroup.mk y.frob : Field.absoluteGaloisGroupAbelianization K) := by
  simpa using y.isArithFrobAtIntegralPrime_inv_frob.exists_finiteIdeleArtinMap_eq y.under_primeAbove

end TauCeti.GaloisRep
