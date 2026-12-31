/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Frobenius data and the Artin map on finite ideles

Let `K` be a number field and `(w, Q, s)` a Frobenius datum over `K`
(`TauCeti.GaloisRep.FrobeniusDatum K`): a finite place `w` whose residue field has prime order
`q_w`, a maximal ideal `Q` of the integral closure of `𝓞 K` in `Kᵃˡᵍ` above `w`, and a geometric
Frobenius `s` at `Q`. Then the class of `s` in `G_K^ab` is the image under the Artin map on finite
ideles (`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`) of the finite idele concentrated at `w`
whose component is some uniformizer `π` of `K_w`. Not every uniformizer works: `s` is determined
only up to inertia.

The proof realizes `Q` by a `p`-adic embedding `e : Kᵃˡᵍ → ℚ_pᵃˡᵍ`
(`ValuationSubring.exists_padicEmbedding_of_liesOver`), reads `s⁻¹` as an element of the
decomposition group of the place of `e` acting on its residue field as `y ↦ y ^ q_w`
(`TauCeti.GaloisRep.isArithFrobAtIntegralPrime_iff_residue`), so that the class of `s` is the
local Artin symbol of a uniformizer
(`TauCeti.PadicAlgCl.exists_isUniformizer_and_geometricArtinMapAt_eq`), and reads that symbol in
`G_K^ab`
(`TauCeti.PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq`).

The same holds for a finite place `v` whose residue field is any finite field: the class in `G_K^ab`
of an arithmetic Frobenius `σ` at a maximal ideal above `v` is the inverse of such an image.

## Main results

* `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.exists_finiteIdeleArtinMap_eq`: the class in
  `G_K^ab` of the inverse of an arithmetic Frobenius element at `v` is the Artin symbol of the
  finite idele concentrated at `v` with some uniformizer of `K_v` as component.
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

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type} [Field K] [NumberField K]

/-- **Every arithmetic Frobenius element is an Artin symbol of a uniformizer.** Let `σ ∈ G_K` be an
arithmetic Frobenius at an ideal `Q` above the finite place `v`. Then the class of `σ⁻¹` in
`G_K^ab` is the global Artin symbol of the finite idele concentrated at `v` whose component is some
uniformizer `π` of `K_v`. The place may ramify in extensions of `K`, and `π` depends on `σ`. -/
theorem IsArithFrobAtIntegralPrime.exists_finiteIdeleArtinMap_eq {v : HeightOneSpectrum (𝓞 K)}
    {Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))}
    (hQ : Q.under (𝓞 K) = v.asIdeal) {σ : Field.absoluteGaloisGroup K}
    (hfrob : IsArithFrobAtIntegralPrime σ Q) :
    ∃ π : (v.adicCompletion K)ˣ, Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) ∧
      ClassFieldTheory.finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K v π) =
        (QuotientGroup.mk σ⁻¹ : Field.absoluteGaloisGroupAbelianization K) := by
  -- Enlarge `Q` to a maximal ideal `Q'`, which also lies above `v` and has `σ` as a Frobenius.
  have hQ1 : Q ≠ ⊤ := by
    rintro rfl
    exact v.isPrime.ne_top (hQ.symm.trans Ideal.comap_top)
  obtain ⟨Q', _, hQQ'⟩ := Q.exists_le_maximal hQ1
  have hQ' : Q'.under (𝓞 K) = v.asIdeal := (v.isMaximal.eq_of_le
    (Ideal.comap_ne_top _ Ideal.IsPrime.ne_top') (hQ ▸ Ideal.comap_mono hQQ')).symm
  replace hfrob : IsArithFrobAtIntegralPrime σ Q' := hfrob.of_le hQQ' (hQ'.trans hQ.symm)
  have : Q'.LiesOver v.asIdeal := ⟨hQ'.symm⟩
  -- A `p`-adic embedding `e` of `Kᵃˡᵍ` whose place is the valuation subring of `Q'`.
  obtain ⟨e, he, hv⟩ := ValuationSubring.exists_padicEmbedding_of_liesOver v Q'
  rw [isArithFrobAtIntegralPrime_iff_residue, ← he, hQ'] at hfrob
  obtain ⟨hσ, hres⟩ := hfrob
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  -- `σ` acts on the residue field of the place of `e` as `y ↦ y ^ N(v)`, so the class of `σ⁻¹` is
  -- the local Artin symbol of a uniformizer `π`.
  obtain ⟨π, hπ, hπg⟩ := PadicAlgCl.exists_isUniformizer_and_geometricArtinMapAt_eq K e
    (g := (⟨σ, hσ⟩ :
      ((PadicAlgCl.integerValuationSubring _).comap e).decompositionSubgroup K)⁻¹)
    fun z ↦ by
      rw [inv_inv, HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, hv,
        Ideal.absNorm_apply, Submodule.cardQuot_apply, IsLocalRing.ResidueField.residue_smul]
      exact hres _
  have h := PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq K e
    AlgEquiv.refl hπg
  rw [HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one] at hπ
  -- Move from the place of `e` to `v`, which is the same place.
  clear hπg
  revert π
  rw [hv]
  refine fun π hπ h ↦ ⟨π, hπ, h.trans ?_⟩
  simp only [AlgEquiv.autCongr_refl, MulEquiv.refl_apply, Subgroup.coe_inv]
  -- `G_K` is by definition `Gal(Kᵃˡᵍ/K)`, so both sides are the class of the same inverse.
  rfl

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
