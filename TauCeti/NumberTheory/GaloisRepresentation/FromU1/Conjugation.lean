/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Conjugation
public import TauCeti.NumberTheory.GaloisRepresentation.FromU1

/-!
# Complex conjugation action on characters that come from `U(1)`

Let `E` be a CM field and `c : AlgebraicClosure E ≃+* AlgebraicClosure E` a ring automorphism
extending `complexConj E`, acting on `G_E = Field.absoluteGaloisGroup E` by conjugation
`g ↦ g^c = c ∘ g ∘ c⁻¹` (`RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc`).

For any character `χ : G_E →* C` that comes from `U(1)` (`TauCeti.GaloisRep.IsFromU1 S I χ`),
every `g ∈ G_E` represents `Art_E(x)` for some finite idele `x`
(`TauCeti.ClassFieldTheory.surjective_finiteIdeleArtinMap`), and `g^c` then represents
`Art_E(star x)` (`TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star_of_mk_eq`). Consequently:

* `TauCeti.GaloisRep.IsFromU1.apply_mul_apply_algAutCongr_eq_one`: `χ(g) * χ(g^c) = 1` for every
  `g ∈ G_E` (valid for any commutative monoid `C`);
* `TauCeti.GaloisRep.IsFromU1.apply_algAutCongr`: `χ(g^c) = (χ(g))⁻¹` for every `g ∈ G_E` (for
  any division commutative monoid `C`);
* `TauCeti.GaloisRep.IsFromU1.apply_algAutCongr_inv`: `χ((g^c)⁻¹) = χ(g)` for every `g ∈ G_E`
  (valid for any commutative monoid `C`), showing that `χ` is invariant under `g ↦ (g^c)⁻¹`.

## Provenance

The conjugation identity `χ((g^c)⁻¹) = χ(g)` follows `New.IsFromU1.apply_idOrConjInv` in
`grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). The proofs here use Tau Ceti's
`surjective_finiteIdeleArtinMap`, `finiteIdeleArtinMap_star_of_mk_eq`, and
`IsFromU1.apply_mul_apply_eq_one_of_star`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField TauCeti.ClassFieldTheory

namespace TauCeti.GaloisRep.IsFromU1

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- **Conjugation product identity for a character coming from `U(1)`.** For any ring automorphism
`c` of `AlgebraicClosure E` restricting to `complexConj E` and every `g ∈ G_E`,
`χ(g) * χ(g^c) = 1`. -/
theorem apply_mul_apply_algAutCongr_eq_one {C : Type*} [CommMonoid C]
    {S I : Set (HeightOneSpectrum (𝓞 E))} {χ : Field.absoluteGaloisGroup E →* C}
    (h : IsFromU1 S I χ)
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    (g : Field.absoluteGaloisGroup E) :
    χ g * χ (RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g) = 1 := by
  obtain ⟨x, hx⟩ := surjective_finiteIdeleArtinMap E (g : Field.absoluteGaloisGroupAbelianization E)
  exact h.apply_mul_apply_eq_one_of_star hx.symm (finiteIdeleArtinMap_star_of_mk_eq hc hx.symm)

/-- **Conjugation inversion law for a character coming from `U(1)`.** For any division commutative
monoid `C`, any ring automorphism `c` of `AlgebraicClosure E` restricting to `complexConj E`, and
every `g ∈ G_E`, `χ(g^c) = (χ(g))⁻¹`. -/
theorem apply_algAutCongr {C : Type*} [DivisionCommMonoid C]
    {S I : Set (HeightOneSpectrum (𝓞 E))} {χ : Field.absoluteGaloisGroup E →* C}
    (h : IsFromU1 S I χ)
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    (g : Field.absoluteGaloisGroup E) :
    χ (RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g) = (χ g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (h.apply_mul_apply_algAutCongr_eq_one hc g)

/-- **Conjugate-inverse invariance for a character coming from `U(1)`.** For any commutative monoid
`C`, any ring automorphism `c` of `AlgebraicClosure E` restricting to `complexConj E`, and every
`g ∈ G_E`, `χ((g^c)⁻¹) = χ(g)`. -/
theorem apply_algAutCongr_inv {C : Type*} [CommMonoid C]
    {S I : Set (HeightOneSpectrum (𝓞 E))} {χ : Field.absoluteGaloisGroup E →* C}
    (h : IsFromU1 S I χ)
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    (g : Field.absoluteGaloisGroup E) :
    χ ((RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g)⁻¹) = χ g := by
  let g' : Field.absoluteGaloisGroup E := RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g
  exact (left_inv_eq_right_inv (h.apply_mul_apply_algAutCongr_eq_one hc g)
    (by rw [← map_mul χ g' g'⁻¹, mul_inv_cancel, map_one])).symm

end TauCeti.GaloisRep.IsFromU1
